"""Build the pinned Lean project from clean project outputs and check the audit."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, default=Path(".lake/last-build.txt"),
                        help="log path relative to the Lean project")
    args = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    run(sys.executable, "scripts/check_release.py")
    imports = set()
    for source in (ROOT / "ZagrebLean").glob("*.lean"):
        imports.update(re.findall(r"(?m)^(?:public )?import (Mathlib\.[\w.]+)$",
                                  source.read_text(encoding="utf-8")))
    run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "clean", "zagreb")
    log = ROOT / args.log
    with log.open("wb") as saved, subprocess.Popen(
        ["lake", "build"], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    ) as build:
        for line in build.stdout:
            saved.write(line)
            sys.stdout.write(line.decode("utf-8"))
        if build.wait() != 0:
            raise SystemExit(build.returncode)
    run(sys.executable, "scripts/check_release.py", "--log", log)


if __name__ == "__main__":
    main()
