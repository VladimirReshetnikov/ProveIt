#!/usr/bin/env python3
"""Audit the pinned ProveIt checkout. Requires Python 3.9+ and git, offline."""
import argparse
import csv
import hashlib
import itertools
import json
import re
import subprocess
from pathlib import Path

PIN = "6e1b236f34f7840c014fac93343746acfa69223b"
BASE = Path("Analysis/GeneralizedRiemannHypothesis")
SRC = BASE / "Lean/grh/src"
PROPOSALS = BASE / "docs/proposals"
TARGET = "New.Appendix.DiscreteSeries.StationaryPosition"
FAMILIES = "Lib.Shimura.Uniformisation.HolomorphicFamilies"
RESIDUES = "Lib.General.Algebra.ResidueSums"
DECL = re.compile(r"^(?:(?:private|protected|noncomputable) )*"
                  r"(?:theorem|lemma|def|structure|abbrev|class) ([\w.]+)", re.M)
IMPORT = re.compile(r"^(?:(?:public|meta) )*import ([\w.]+)", re.M)
TOKENS = re.compile(r'/-|--|"(?:[^"\\]|\\.)*"')
BLOCK_TOKENS = re.compile(r'/-|-/')


def no_comments(source):
    """Remove nested block and line comments, keeping line numbers."""
    depth = 0
    clean = []
    for line in source.splitlines():
        pos = 0
        parts = []
        while pos < len(line):
            match = (BLOCK_TOKENS if depth else TOKENS).search(line, pos)
            if not match:
                if depth == 0:
                    parts.append(line[pos:])
                break
            if depth == 0:
                parts.append(line[pos:match.start()])
            token = match[0]
            if token == "/-":
                depth += 1
                parts.append(" ")
            elif token == "-/":
                depth -= 1
            elif token == "--":
                break
            else:
                parts.append(token)
            pos = match.end()
        clean.append("".join(parts))
    return clean


def imports_used(graph, entry, removed):
    seen = set()
    pending = [entry]
    while pending:
        item = pending.pop()
        if item in seen:
            continue
        seen.add(item)
        pending.extend(m for m in graph[item] if (item, m) not in removed)
    return seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="root of a ProveIt checkout")
    root = parser.parse_args().checkout.resolve()
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *map(str, args)])
    def tree(path):
        return git("rev-parse", f"{PIN}:{path}").decode().strip()
    assert tree(PROPOSALS) == "98788a977b98d3bcd80bda0b32d2e641a75a3f88"
    assert tree(SRC.parent) == "8c05cf40dbd9be236c53564ae9f568e223253e4a"
    with Path(__file__).with_name("proposals.tsv").open() as f:
        proposal_rows = dict((row["proposal_directory"], int(row["tex_files"]))
                             for row in csv.DictReader(f, delimiter="\t"))
    tracked_proposals = git("ls-tree", "-r", "--name-only", PIN, PROPOSALS).decode().splitlines()
    proposal_counts = {}
    for filename in tracked_proposals:
        path = Path(filename).relative_to(PROPOSALS)
        proposal_counts.setdefault(path.parts[0], 0)
        proposal_counts[path.parts[0]] += (path.suffix == ".tex")
    assert proposal_counts == proposal_rows

    modules = {}
    paths = {}
    tracked = git("ls-tree", "-r", PIN, SRC).decode().splitlines()
    for item in tracked:
        info, name = item.split("\t", 1)
        path = Path(name)
        if path.suffix != ".lean":
            continue
        data = (root / path).read_bytes()
        header = f"blob {len(data)}\0".encode()
        if hashlib.sha1(header + data).hexdigest() != info.split()[-1]:
            raise ValueError(f"{path} differs from {PIN}")
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        modules[module] = data.decode()
        paths[module] = path.relative_to(SRC)
    graph = {m: set(IMPORT.findall(s)) & modules.keys() for m, s in modules.items()}
    clean = no_comments(modules[TARGET])
    names = [n.split(".")[-1] for n in DECL.findall("\n".join(clean))]
    pattern = re.compile(r"(?<!\w)(?:" + "|".join(map(re.escape, names)) + r")(?!\w)")
    hits = []
    for m, source in modules.items():
        if m == TARGET or not pattern.search(source):
            continue
        for i, line in enumerate(no_comments(source), 1):
            for match in pattern.finditer(line):
                hits.append(dict(path=str(paths[m]), line=i, symbol=match[0]))
    def count(first, last):
        return dict(physical=last-first+1, code=sum(bool(s.strip()) for s in clean[first-1:last]))
    ranges = [(1, len(clean)), (1, 69), (70, 267), (269, 379), (381, 477),
              (478, 608), (609, 640), (641, 690), (691, 751)]
    size = {f"{a}-{b}": count(a,b) for a,b in ranges}
    cuts = {}
    for degree in [1, 2]:
        for cut in itertools.combinations([FAMILIES, RESIDUES], degree):
            removed = {(TARGET, v) for v in cut}
            changes = {}
            for entry in [TARGET, "Main"]:
                full = imports_used(graph, entry, set())
                after = imports_used(graph, entry, removed)
                lost = full - after
                changes[entry] = dict(before=len(full), after=len(after),
                                      lost_modules=len(lost),
                                      lost_physical_lines=sum(len(modules[m].splitlines()) for m in lost))
            cuts[" + ".join(cut)] = changes
    print(json.dumps(dict(
        revision=PIN, lean_tree=tree(SRC.parent), guide_tree=tree(BASE / "docs/guide"),
        proposal_tree=tree(PROPOSALS), proposal_directories=len(proposal_counts),
        proposal_tex_files=sum(proposal_counts.values()), scanned_lean_files=len(modules),
        target_blob=tree(SRC / paths[TARGET]), declared_names_scanned=len(names),
        target_line_ranges=size, external_direct_name_references=hits,
        marginal_import_closures=cuts,
        methodology="Imports are local-module edges only, including the entry itself. "
                    "Omitting an edge models reachability and does not establish elaboration. "
                    "Name matches are textual, with Lean comments removed. "
                    "Code-line counts exclude lines that become blank after comment removal."
    ), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
