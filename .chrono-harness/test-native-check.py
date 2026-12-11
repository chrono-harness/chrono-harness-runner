"""Expose the Rust native-check cases through their original unittest command."""
from pathlib import Path
import runpy
import subprocess
import unittest

launch = runpy.run_path(str(Path(__file__).with_name("native-check.py")))

def case(program, name):
    def run(self):
        subprocess.run([program, "--legacy-case", name], check=True)
    return run

for key in ("command", "checker"):
    program = launch[key]
    for line in subprocess.check_output([program, "--legacy-list"], text=True).splitlines():
        group, name = line.split(".")
        if group not in globals():
            globals()[group] = type(group, (unittest.TestCase,), {})
        setattr(globals()[group], name, case(program, name))

if __name__ == "__main__":
    unittest.main()
