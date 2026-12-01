"""Check object-proofs in ProveIt's pinned Lean project; rebuild flat imports in a fresh directory."""
import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

REVISION = "c1fcbc2065fd8d0efd922218dfa88ef6eda1459a"
TRANSLATION = Path("Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import ([\w.]+)\s*$", re.M)


def checked(cwd, *args, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def rebuild(repo, lake, additions):
    if checked(repo, "git", "rev-parse", "HEAD") != REVISION:
        raise ValueError("Expected revision " + REVISION)
    checked(repo, "git", "diff", "--exit-code", "HEAD", "--",
            str(TRANSLATION), "Logic/PrimitiveRecursiveArithmetic",
            "lakefile.toml", "lake-manifest.json", "lean-toolchain")
    print("ProveIt", REVISION, flush=True)
    version = checked(repo, lake, "env", "lean", "--version")
    if "version 4.32.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    for dep in json.loads((repo/"lake-manifest.json").read_text())["packages"]:
        clone = repo/".lake/packages"/dep["name"]
        if checked(clone, "git", "rev-parse", "HEAD") != dep["rev"]:
            raise ValueError("Unexpected dependency revision: " + dep["name"])
        checked(clone, "git", "diff", "--exit-code", "HEAD", "--", "*.lean", "lakefile.lean", "lakefile.toml")
        print(dep["name"], dep["rev"], flush=True)
    kit = repo/TRANSLATION
    # Use git-show so sparse checkouts need only the source modules, not the table on disk.
    table = checked(repo, "git", "show", f"{REVISION}:{TRANSLATION}/addendum/part-9/provenance/lean-imports.tsv")
    rows = {r["module"]: r for r in csv.DictReader(io.StringIO(table), delimiter="\t")}
    sources = {k: repo/r["upstream_path"] for k, r in rows.items()}
    for topic in ["arithmetic", "period"]:
        for path in (kit/"addendum/part-9"/topic).glob("*.lean"):
            sources[path.stem] = path
    new = {}
    for file in additions:
        if file.stem in sources or file.stem in new:
            raise ValueError(f"Duplicate module {file.stem}")
        new[file.stem] = file
    sources.update(new)
    adapt = runpy.run_path(str(kit/"artifacts/part-5/integration/packet_replay.py"))["in_project"]
    ordered = {}
    project = set()
    active = set()

    def visit(name):
        if name in ordered:
            return
        if name in active:
            raise ValueError("Import cycle at " + name)
        active.add(name)
        file = sources[name]
        code = file.read_text()
        if name in rows:
            code = adapt(name, code)
            if hashlib.sha256(code.encode()).hexdigest() != rows[name]["compiled_source_sha256"]:
                raise ValueError("Import adapter hash mismatch: " + name)
        for dep in IMPORT.findall(code):
            if dep in sources:
                visit(dep)
            elif dep.startswith(("IPRADerivations.", "ConciseIPRA.")):
                project.add(dep)
            elif dep not in {"Mathlib", "Std", "Lean"} and not dep.startswith("Mathlib."):
                raise ValueError("Unresolved module " + dep)
        ordered[name] = code
        active.remove(name)

    for name in new:
        visit(name)
    result = checked(repo, lake, "build", *(x + ":olean" for x in sorted(project)))
    print(result.splitlines()[-1], flush=True)
    lean = Path(checked(repo, lake, "env", "lean", "--print-prefix"))/"bin/lean"
    search = checked(repo, lake, "env", "printenv", "LEAN_PATH").split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="grh-ipra-proof-") as d:
        work = Path(d)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([d]+[str((repo/p).resolve()) for p in search if p]))
        total = 0
        for name, code in ordered.items():
            (work/(name+".lean")).write_text(code)
            out = checked(work, lean, "-s", "65536", "-o", name+".olean", name+".lean", env=env)
            if "sorryAx" in out or "uses 'sorry'" in out:
                raise ValueError(out)
            print("compiled", name, hashlib.sha256(code.encode()).hexdigest(), flush=True)
            if name in new:
                wanted = set(re.findall(r"^#print axioms ([\w.]+)\s*$",code,re.M))
                seen = set()
                for symbol, raw in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", out):
                    if set(raw.split(", ")) - ALLOWED:
                        raise ValueError(out)
                    seen.add(symbol.rsplit(".",1)[-1])
                for symbol in re.findall(r"'([\w.]+)' does not depend on any axioms", out):
                    seen.add(symbol.rsplit(".",1)[-1])
                if not wanted or seen != {x.rsplit(".",1)[-1] for x in wanted}:
                    raise ValueError("Missing printed declaration(s) for " + name)
                total += len(seen)
                print(out, flush=True)
        print(f"PASS: {len(new)} delivered modules, {len(ordered)-len(new)} supplementary imports, {total} audited declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("modules", type=Path, nargs="*", help="optional further Lean files (the complete distribution is built by default)")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    root = folder.parent
    own = [folder/"CarryBudget.lean", folder/"OuterSurvival.lean",
           root/"spectrum/DegreeSpectrum.lean", root/"spectrum/GroundSlice.lean",
           folder/"NativeEndpoint.lean", root/"bridge/HeightDescent.lean", root/"obligations/SturmSigns.lean"]
    inputs = list(dict.fromkeys(own + [p.resolve() for p in args.modules]))
    rebuild(args.repo.resolve(), args.lake, inputs)
