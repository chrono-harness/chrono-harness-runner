"""Collect native-check Cargo originals and maintain previously allocated check directories."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import traceback

here = Path(__file__).resolve().parent
kernel, _, _, _, machine = os.uname()
platform = {"Darwin": "macos", "Linux": "linux"}[kernel]
arch = {"arm64": "aarch64"}.get(machine, machine)
command = here / "native-commands" / "bin" / f"{platform}-{arch}"
checker = here / "runner-check" / "bin" / f"{platform}-{arch}"

if __name__ == "__main__":
    mode = subprocess.check_output([checker, "--legacy-mode", *sys.argv[1:]]).strip()
    if mode == b"development":
        os.execv(command, [str(command), "development", str(here.parent)])
    if mode == b"archive":
        archive = subprocess.run([checker, "--legacy-cargo", *sys.argv[2:]], stderr=subprocess.PIPE)
        if archive.returncode == 65:
            record = json.loads(archive.stderr)
            frames = []
            for line, name, source, start, end in record["frames"]:
                position = {}
                if sys.version_info >= (3, 11) and not sys._xoptions.get("no_debug_ranges") and not os.environ.get("PYTHONNODEBUGRANGES"):
                    position = dict(colno=start, end_colno=end, end_lineno=line)
                frames.append(traceback.FrameSummary(str(Path(__file__).absolute()), line, name, line=source + "\n", **position))
            if record["relative_to"]:
                path, root = map(Path, record["relative_to"])
                try:
                    path.relative_to(root)
                except ValueError as error:
                    frames.extend(traceback.extract_tb(error.__traceback__)[1:])
                    record["message"] = str(error)
            print("Traceback (most recent call last):", file=sys.stderr)
            traceback.print_list(frames, file=sys.stderr)
            print("ValueError: " + record["message"], file=sys.stderr)
            raise SystemExit(1)
        sys.stderr.buffer.write(archive.stderr)
        raise SystemExit(archive.returncode)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seconds", type=int)
    seconds = parser.parse_args().seconds
    os.execv(command, [str(command), "maintain", str(here.parent), str(seconds)])
