#!/usr/bin/env python3
"""Reproduce path-history metadata and dated tree inventories for the review.

No checkout, fetch, build, or repository mutation is performed. The repository
must already contain full commit/tree history for the requested revision.
"""
from __future__ import annotations

import argparse
import collections
import csv
import datetime as dt
import json
import subprocess
from pathlib import Path
from zoneinfo import ZoneInfo

PIN = "f18492723ad4064be3ec2853533585539d543dbe"
PATHS = {
    "derivations": "Logic/PrimitiveRecursiveArithmetic/Derivations",
    "docs": "Logic/PrimitiveRecursiveArithmetic/docs",
    "grh_report_predecessor": "Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation",
}
ZONE = ZoneInfo("America/Los_Angeles")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--revision", default=PIN)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    def git(*parts: str) -> str:
        return subprocess.check_output(
            ["git", *parts], cwd=args.repository, text=True
        ).strip()

    revision = git("rev-parse", f"{args.revision}^{{commit}}")
    if git("rev-parse", "--is-shallow-repository") == "true":
        raise SystemExit("A shallow repository cannot reproduce the complete history.")

    def rows(path: str, full: bool) -> list[dict]:
        flags = ["--full-history"] if full else []
        raw = git(
            "log", *flags, "--reverse",
            "--format=%H%x1f%P%x1f%aI%x1f%cI%x1f%an%x1f%s",
            revision, "--", path,
        )
        result = []
        for line in raw.splitlines():
            sha, parents, author_date, committer_date, author, subject = line.split("\x1f")
            result.append(dict(
                sha=sha, parents=parents, author_date=author_date,
                committer_date=committer_date, author=author, subject=subject,
                is_merge=len(parents.split()) > 1,
                url="https://github.com/VladimirReshetnikov/ProveIt/commit/" + sha,
            ))
        return result

    def save_csv(name: str, values: list[dict]) -> None:
        if not values:
            return
        with (args.output / name).open("w", newline="", encoding="utf-8") as stream:
            writer = csv.DictWriter(stream, fieldnames=values[0])
            writer.writeheader()
            writer.writerows(values)

    def date_of(value: str) -> str:
        return dt.datetime.fromisoformat(value).astimezone(ZONE).date().isoformat()

    def inventory(sha: str, path: str, date: str) -> dict:
        files = git("ls-tree", "-r", "--name-only", sha, "--", path).splitlines()
        return dict(
            date=date, sha=sha, total_files=len(files),
            lean_files=sum(x.endswith(".lean") for x in files),
            markdown_files=sum(x.endswith(".md") for x in files),
            tex_files=sum(x.endswith(".tex") for x in files),
            pdf_files=sum(x.endswith(".pdf") for x in files),
        )

    summary = {"revision": revision, "timezone": "America/Los_Angeles"}
    for stem, path in PATHS.items():
        default = rows(path, False)
        full = rows(path, True)
        save_csv(f"{stem}_commits.csv", default)
        save_csv(f"{stem}_full_history.csv", full)
        daily = {}
        for row in default:
            day = date_of(row["committer_date"])
            if day not in daily or dt.datetime.fromisoformat(row["committer_date"]) > dt.datetime.fromisoformat(daily[day]["committer_date"]):
                daily[day] = row
        samples = []
        first_parent_samples = []
        for day, row in sorted(daily.items()):
            samples.append(inventory(row["sha"], path, day))
            before = dt.datetime.fromisoformat(day + "T23:59:59").replace(tzinfo=ZONE).isoformat()
            sha = git("rev-list", "-1", "--first-parent", "--before=" + before, revision)
            first_parent_samples.append(inventory(sha, path, day))
        save_csv(f"{stem}_daily_inventory.csv", samples)
        save_csv(f"{stem}_first_parent_daily_inventory.csv", first_parent_samples)
        summary[stem] = dict(
            path=path, commits_default_path_history=len(default),
            full_history_count=len(full),
            merge_commits=sum(x["is_merge"] for x in default),
            nonmerge_commits=sum(not x["is_merge"] for x in default),
            first_parent_commits=int(git("rev-list", "--first-parent", "--count", revision, "--", path)),
            different_author_committer_timestamps=sum(x["author_date"] != x["committer_date"] for x in default),
            by_author=dict(collections.Counter(x["author"] for x in default)),
            by_author_day=dict(sorted(collections.Counter(date_of(x["author_date"]) for x in default).items())),
            first=default[0] if default else None,
            last=default[-1] if default else None,
            daily_inventory_method="Latest committer-timestamp path commit of each calendar day; may be a side-branch snapshot.",
            daily_inventory=samples,
            first_parent_inventory_method="git rev-list -1 --first-parent --before=DAYT23:59:59 America/Los_Angeles, limited by pinned revision.",
            first_parent_daily_inventory=first_parent_samples,
        )
    (args.output / "history_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"revision": revision, "output": str(args.output.resolve())}))


if __name__ == "__main__":
    main()
