#!/usr/bin/env python3
"""Audit the Rallis proposal at the pinned ProveIt revision (Python 3.10+).

Use: python audit_source.py /path/to/ProveIt /path/to/output-directory
Prefix the Git object with the pinned commit; the working tree need not be clean.
Outputs are lexical evidence and import reachability, not Lean constant dependencies.
"""
import argparse
import csv
import re
import subprocess
from collections import defaultdict, deque
from pathlib import Path

PIN = "666230aaf3f280e9ad5ecb6e81fb88de834e47b3"
SRC = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
N = "Lib/SiegelWeil/NeighbourLattices.lean"
V = "Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean"
R = "Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean"
S = "Lib/SiegelWeil/RallisInner/SharpData.lean"
D = "New/Determinant/Norms/AdjointThetaLift.lean"
REGIONS = {
    N: [(1, 696, "neighbour module; candidate for removal from the GRH import closure")],
    V: [(211, 279, "generic walk majorants; may retain as independent lemmas"),
        (377, 405, "retain small-residue-field bound"),
        (407, 660, "replace walk and step weights; reuse arithmetic summability inputs")],
    R: [(75, 126, "adapt finite-exception induction"),
        (130, 140, "retain summability statement and replace its proof"),
        (394, 461, "replace small-weight hypothesis by coefficient tail; retain norm contraction"),
        (474, 503, "retain injectivity statement and disjoint-support gluing; adapt invocation")],
}
PUBLIC = {"summable_norm_vacuumCoeff", "exists_form_eq_rallisSeries",
          "eq_zero_of_rallisSeries_eq_zero", "rallisSeries_union", "vacuumSum_eq_of_hasProd"}
DECL = re.compile(r"^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|structure|def|abbrev)\s+([^\s({\[]+)")
IMPORT = re.compile(r"^(?:(?:public|meta) )*import\s+([\w.]+)")
CODE = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"')
BLOCK = re.compile(r'/-|-/')
SAFE_TOK = re.compile(r"[\w'₀-₉]+", re.UNICODE)


def clean(s):
    pieces, depth, i = [], 0, 0
    while i < len(s):
        m = (BLOCK if depth else CODE).search(s, i)
        end = m.start() if m else len(s)
        pieces.append("\n" * s[i:end].count("\n") if depth else s[i:end])
        if not m:
            break
        token = m.group()
        depth += (token == "/-") - (token == "-/")
        pieces.append(" " + "\n" * token.count("\n"))
        i = m.end()
    if depth:
        raise ValueError("Unterminated comment")
    return "".join(pieces).splitlines()


def read_blobs(repo):
    # Read all paths and contents in one Git batch. The audit never reads another revision.
    paths = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", PIN, SRC],
                                    text=True).splitlines()
    paths = [p[len(SRC):] for p in paths if p.endswith(".lean")]
    req = "".join(f"{PIN}:{SRC}{p}\n" for p in paths).encode()
    raw = subprocess.check_output(["git", "-C", repo, "cat-file", "--batch"], input=req)
    i = 0
    for p in paths:
        eol = raw.index(b"\n", i)
        n = int(raw[i:eol].split()[-1])
        blob = raw[eol + 1:eol + 1 + n].decode()
        yield p, blob
        i = eol + 2 + n


def write_tsv(out, name, headings, rows):
    with (out / name).open("w", encoding="utf-8", newline="") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(headings)
        writer.writerows(rows)


def shortest_path(graph, origin, target):
    todo, visited = deque([(origin, [origin])]), {origin}
    while todo:
        key, path = todo.popleft()
        if key == target:
            return path
        for dep in sorted(graph[key]):
            if dep not in visited:
                visited.add(dep)
                todo.append((dep, path + [dep]))
    raise ValueError(f"No import path from {origin} to {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    graph, code, decls = defaultdict(list), {}, []
    rows = []
    for p, blob in read_blobs(args.repository):
        lines = clean(blob)
        code[p] = lines
        for lno, line in enumerate(lines, 1):
            match = IMPORT.match(line)
            if match:
                graph[p].append(match[1].replace(".", "/") + ".lean")
            decl = DECL.match(line)
            if decl and (any(start <= lno <= end for start, end, _ in REGIONS.get(p, []))
                         or p == R and decl[1] in PUBLIC):
                decls.append((p, lno, decl[1]))
        for start, end, kind in REGIONS.get(p, []):
            assert end <= len(blob.splitlines())
            rows.append((p, start, end, end-start+1, sum(bool(l.strip()) for l in lines[start-1:end]), kind))
    write_tsv(args.output, "regions.tsv", ["module", "start", "end", "physical", "nonblank_code", "scope"], rows)
    # Tokenize once. Include calls in both the region and all other modules, including possible
    # homonyms; exclude the declaration's own line. Very short method-name suffixes are ambiguous.
    names = {name.rsplit(".", 1)[-1] for _, _, name in decls}
    broad = {"line", "smul", "of_smul"}
    metadata = defaultdict(list)
    for p, lines in code.items():
        for lno, line in enumerate(lines, 1):
            words = set(SAFE_TOK.findall(line)) & names
            for w in sorted(words):
                if w in broad and ("IsNeighbourVector." + w not in line and "MapsNeighbour." + w not in line):
                    continue
                metadata[w].append((p, lno))
    refs = []
    for p, lno, name in decls:
        tail = name.rsplit(".", 1)[-1]
        hits = [(f,n) for f,n in metadata[tail] if (f,n) != (p,lno)]
        same = [str(n) for f,n in hits if f == p]
        local = [f"{f}:{n}" for f,n in hits if f != p and f in {N,V,R}]
        ext = [f"{f}:{n}" for f,n in hits if f not in {N,V,R}]
        caveat = "qualified suffix only; short dot notation unresolved" if tail in broad else "token matches; verify namespace"
        if tail == "IsNeighbourVector":
            caveat = "Seesaw matches use independent structure declared in New/UpperBound/Seesaw/NeighbourLattice.lean:111"
        refs.append((p, lno, name, ",".join(same), ", ".join(local), ", ".join(ext), caveat))
    write_tsv(args.output, "callers.tsv", ["module", "declaration_line", "declared_name", "same_module_lines",
              "other_files_in_three_module_set", "outside_three_module_set", "resolution"], refs)
    edges = [(p, dest) for p,deps in graph.items() for dest in deps if dest in {N,V,R}]
    write_tsv(args.output, "direct_imports.tsv", ["importer", "imports"], sorted(edges))
    targets = [("Main.lean", S), ("Main.lean", D), (S, R), (D, R), (R,V), (V,N)]
    paths = [(src,dst," -> ".join(shortest_path(graph,src,dst))) for src,dst in targets]
    write_tsv(args.output, "import_paths.tsv", ["from", "to", "one_shortest_import_path"], paths)
    print(f"{len(code)} Lean modules; {len(refs)} declarations tabulated at {PIN}")


if __name__ == "__main__":
    main()
