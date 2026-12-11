"""One-time comparison of the two fixed checkouts and their genuine bundled executables."""
import json, os, re, subprocess, sys, tempfile
from pathlib import Path
from hashlib import sha256

root = Path.cwd()
previous = root / "previous"
def run(cwd, args, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True)
    return p.returncode, p.stdout, p.stderr

def same(args, env=None, transform=lambda x:x):
    old = transform(run(previous, args, env))
    new = transform(run(root, args, env))
    assert old == new, (args,old,new)

cli = [sys.executable,"-B",".chrono-harness/native-check.py"]
for args in [[],["--help"],["--he"],["--bad"],["invalid"],["-1"],["0"],["5"],["+123"],["1_2"],["--","3"],["foo","bar"],["--development","extra"],["--pack-cargo-roots","records"]]:
    same(cli + args)

def suite(data):
    status, stdout, stderr = data
    stdout=re.sub(rb"removed .*/target/native-checks/check-", b"removed ROOT/target/native-checks/check-", stdout)
    stderr=re.sub(rb"Ran (\d+) tests? in [0-9.]+s",rb"Ran \1 tests in TIME",stderr)
    return status,stdout,stderr
tests=[sys.executable,"-B",".chrono-harness/test-native-check.py"]
for args in [[],["-v"],["-q"],["DevelopmentCheckTest"],["NativeDirectoryTest.test_pack_replays_one_stream_in_plan_order"],["-k","first_parent"],["--help"]]:
    same(tests+args,transform=suite)

env=os.environ.copy()
env.pop("CHRONO_NATIVE_SCRATCH",None)
same(["bash",".chrono-harness/native-check.sh"],env)
with tempfile.TemporaryDirectory() as tmp:
    stage=Path(tmp).resolve()
    empty=stage/"no-programs"; empty.mkdir()
    env={**os.environ,"PATH":str(empty)}
    same(cli+["--development"],env)
    stream=b"compiler original\n"; (stage/"stdout").write_bytes(stream)
    orig={"process":{"cwd":str(stage),"stdout":{"path":"stdout","size":len(stream),"sha256":sha256(stream).hexdigest()}}}
    original=json.dumps(orig).encode();receipt=stage/"receipt";receipt.write_bytes(original)
    binding={"path":str(receipt),"length":len(original),"sha256":sha256(original).hexdigest()}
    records=stage/"roots";records.write_text("".join(json.dumps({"receipt":binding,"target":{"source":str(stage/path)}})+"\n" for path in ("main.rs","tests.rs")))
    same(cli+["--pack-cargo-roots",str(records),"tests.rs","main.rs"])
    (stage/"stdout").write_bytes(stream[::-1])
    old=run(previous,cli+["--pack-cargo-roots",str(records),"tests.rs","main.rs"])
    new=run(root,cli+["--pack-cargo-roots",str(records),"tests.rs","main.rs"])
    assert old[:2]==new[:2]==(1,b""), (old,new)
    assert b"Cargo compiler stdout changed after collection" in old[2] and b"Cargo compiler stdout changed after collection" in new[2]
print("Compared 24 original invocations, including CLI help, archive bytes, development failure, missing lease, and whole and selected tests.")
