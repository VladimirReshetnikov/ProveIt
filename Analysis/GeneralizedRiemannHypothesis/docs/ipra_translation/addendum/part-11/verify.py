"""Recompute every finite check and compare its complete output with the published transcript."""
import difflib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = (
    ("spectrum/orbits.py", "spectrum/orbits.txt"),
    ("spectrum/orbit_rows.py", "spectrum/orbit_rows.txt"),
    ("spectrum/product_prefix.py", "spectrum/product_prefix.txt"),
    ("kernel/marked_example.py", "kernel/finite-replay.txt"),
    ("bridge/height_polygon.py", "bridge/height_polygon.txt"),
    ("bridge/value_rows.py", "bridge/value_rows.txt"),
    ("obligations/sturm_boxes.py", "obligations/replay.txt"),
)


def verify(script_name, transcript_name):
    script = ROOT / script_name
    expected = (ROOT / transcript_name).read_text(encoding="utf-8")
    result = subprocess.run(
        [sys.executable, "-E", "-B", "-X", "utf8", str(script)],
        cwd=script.parent,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    if result.returncode != 0:
        raise RuntimeError(
            f"{script_name} returned exit status {result.returncode}\n"
            + result.stdout + result.stderr
        )
    if result.stderr:
        raise RuntimeError(f"{script_name} produced unexpected stderr\n{result.stderr}")
    if result.stdout != expected:
        differences = difflib.unified_diff(
            expected.splitlines(keepends=True), result.stdout.splitlines(keepends=True),
            fromfile=transcript_name, tofile=script_name + " (replay)",
        )
        raise RuntimeError(f"Transcript mismatch for {script_name}\n" + "".join(differences))
    print(f"PASS {script_name} ({len(result.stdout.splitlines())} lines matched)", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled. Run python3 -B verify.py without -O or -OO.")
    for script_name, transcript_name in CHECKS:
        verify(script_name, transcript_name)
    print(f"PASS: all {len(CHECKS)} finite replays matched their complete transcripts.")


if __name__ == "__main__":
    main()
