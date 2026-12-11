"""Collect native-check Cargo originals and maintain previously allocated check directories."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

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
        os.execv(checker, [str(checker), "--legacy-cargo", *sys.argv[2:]])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seconds", type=int)
    seconds = parser.parse_args().seconds
    os.execv(command, [str(command), "maintain", str(here.parent), str(seconds)])
