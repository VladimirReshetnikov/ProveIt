"""Replay all finite components shipped with the reconstruction plan."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    for relative in ("proof/verify_exponents.py", "code/projector_cost.py",
                     "code/disk/attachment_evaluator.py", "code/disk/disk_certificate.py"):
        script = HERE / relative
        print(f"\n{relative}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], cwd=script.parent, check=True)


if __name__ == "__main__":
    main()
