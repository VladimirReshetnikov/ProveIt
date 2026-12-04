"""Require the exact reviewed Git revision and a clean source checkout.

Ignored generated files may remain. Scripts must enumerate tracked input files
when ignored or untracked additions could otherwise affect their inventories.
"""
from pathlib import Path
import subprocess

PIN = "f18492723ad4064be3ec2853533585539d543dbe"


def _git(repository: Path, *arguments: str) -> str:
    try:
        return subprocess.check_output(
            ["git", "-C", str(repository), *arguments],
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
        ).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        detail = getattr(exc, "stderr", "") or str(exc)
        raise SystemExit("Cannot inspect the source checkout: " + detail.strip()) from exc


def require_snapshot(repository: Path) -> Path:
    """Return the checkout root after validating its revision and cleanliness.

    Tracked edits, staged changes and untracked files anywhere in the checkout
    cause rejection. Git-ignored generated files are permitted. Keep generated
    review output outside the checkout so later reproductions remain clean.
    """
    root = Path(_git(Path(repository).resolve(), "rev-parse", "--show-toplevel")).resolve()
    head = _git(root, "rev-parse", "HEAD")
    if head != PIN:
        raise SystemExit(f"Expected reviewed revision {PIN}; got {head}")
    dirty = _git(
        root, "status", "--porcelain=v1", "--untracked-files=all", "--ignore-submodules=none"
    )
    if dirty:
        lines = dirty.splitlines()
        preview = "\n".join(lines[:10])
        if len(lines) > 10:
            preview += f"\n... and {len(lines) - 10} more entries"
        raise SystemExit(
            "The reviewed source checkout must have no tracked edits, staged changes, "
            "or untracked files. Ignored generated files may remain.\n" + preview
        )
    return root
