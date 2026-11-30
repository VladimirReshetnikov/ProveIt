"""Rebuild signed-index modules and check their recorded axiom dependencies."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = shutil.which(os.environ.get("LEAN", "lean"))
AUDIT = {
    "SignDescent": {
        "SignDescent.splitBox": ("propext", "Quot.sound"),
        "SignDescent.descendCorrect": ("propext", "Quot.sound"),
        "SignDescent.unitSquare": ("propext", "Quot.sound"),
        "SignDescent.hasBothSigns": (),
    },
    "ObjectCut": {
        "DiskCut.cellVariation": ("propext", "Quot.sound"),
        "DiskCut.cutGlue": ("propext", "Quot.sound"),
        "DiskCut.cutSelect": ("propext", "Quot.sound"),
    },
}


def main():
    if LEAN is None:
        raise SystemExit("Set LEAN to the Lean 4.32.0 executable.")
    print(subprocess.check_output([LEAN, "--version"], text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="disk-sign-") as tmp:
        build = Path(tmp)
        modules = [HERE.parent / "native/kernel/ClosedAdapter.lean",
                   HERE / "SignDescent.lean", HERE / "ObjectCut.lean"]
        for src in modules:
            shutil.copyfile(src, build / src.name)
            log = subprocess.run([LEAN, "-o", src.stem + ".olean", src.name],
                                 env={**os.environ, "LEAN_PATH": tmp}, cwd=tmp,
                                 text=True, capture_output=True)
            if log.returncode:
                raise SystemExit(log.stdout + log.stderr)
            if src.stem in AUDIT:
                actual = {}
                for line in log.stdout.splitlines():
                    found = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
                    if found:
                        actual[found[1]] = tuple(found[2].split(", "))
                    found = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
                    if found:
                        actual[found[1]] = ()
                if actual != AUDIT[src.stem]:
                    raise SystemExit("Unexpected audit\n" + log.stdout)
                print(log.stdout, end="", flush=True)
    subprocess.run([sys.executable, str(HERE / "disk_descent.py")], check=True)


if __name__ == "__main__":
    main()
