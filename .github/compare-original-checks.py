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
    def compare_error(roots, wanted):
        args=cli+["--pack-cargo-roots",str(records),*roots]
        old=run(previous,args);new=run(root,args)
        assert old[0]==new[0]==1 and old[1]==new[1]==b""
        assert wanted.encode() in new[2]
        assert old[2].replace(str(previous/".chrono-harness/native-check.py").encode(),b"SCRIPT")==new[2].replace(str(root/".chrono-harness/native-check.py").encode(),b"SCRIPT"),(wanted,old,new)
    compare_error(["main.rs"],"selection differs")
    (stage/"stdout").write_bytes(stream[::-1])
    compare_error(["tests.rs","main.rs"],"stdout changed")
    original_records=records.read_text()
    records.write_text(original_records.splitlines(True)[0]*2)
    compare_error(["main.rs"],"duplicate collected")
    rows=original_records.splitlines(True)
    changed=json.loads(rows[1]);changed["receipt"]=dict(binding,sha256="a"*64)
    records.write_text(rows[0]+json.dumps(changed)+"\n")
    compare_error(["tests.rs","main.rs"],"different builds")
    aliased = stage/"alias"
    aliased.symlink_to(stage)
    alias_content = json.dumps({"process":dict(orig["process"],cwd=str(aliased))}).encode()
    receipt.write_bytes(alias_content)
    alias_binding=dict(binding,length=len(alias_content),sha256=sha256(alias_content).hexdigest())
    records.write_text(json.dumps({"receipt":alias_binding,"target":{"source":str(stage/"main.rs")}})+"\n")
    compare_error(["main.rs"],"subpath")
    receipt.write_bytes(b"{}");records.write_text(original_records)
    compare_error(["tests.rs","main.rs"],"receipt changed")
print("Compared legacy CLI help and arguments, developer failure, both archive streams, all five domain failure traces, missing lease, and whole and selected tests.")
