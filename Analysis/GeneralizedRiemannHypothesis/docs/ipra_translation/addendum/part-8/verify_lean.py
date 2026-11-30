"""Compile the added modules against the pinned ProveIt object calculus."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "e34eaa298ffae084be3878b092d17914a13c464f"
KIT = Path("Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation")
TRUST = {"propext", "Classical.choice", "Quot.sound"}


def run(cwd, argv, env=None):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout.strip()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("--lake", default="lake")
    args = p.parse_args()
    root = args.repo.resolve()
    if run(root, ["git","rev-parse","HEAD"]) != PIN:
        raise ValueError("Use ProveIt revision "+PIN)
    run(root, ["git","diff","--exit-code","HEAD","--",
               "Logic/PrimitiveRecursiveArithmetic", str(KIT), "lakefile.toml",
               "lake-manifest.json", "lean-toolchain"])
    print("ProveIt", PIN, flush=True)
    targets = ["Core.CommonLemmas","Core.BoundedSums","Core.LinearCombination","Core.Integers",
               "Core.Pairing","AnalyticNumberTheory.Fermat","AnalyticNumberTheory.Riemann.Hypotheses",
               "Foundations.NegativeTranslation"]
    build = run(root, [args.lake, "build", *["IPRADerivations."+t+":olean" for t in targets]])
    print(build.splitlines()[-1], flush=True)
    for dep in json.loads((root/"lake-manifest.json").read_text())["packages"]:
        if run(root/".lake/packages"/dep["name"], ["git","rev-parse","HEAD"]) != dep["rev"]:
            raise ValueError("Dependency mismatch: "+dep["name"])
    lean = Path(run(root,[args.lake,"env","lean","--print-prefix"]))/"bin/lean"
    version = run(root,[str(lean),"--version"])
    if "version 4.32.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    paths = run(root,[args.lake,"env","printenv","LEAN_PATH"]).split(os.pathsep)
    kit = root/KIT
    adapter = runpy.run_path(str(kit/"artifacts/part-5/integration/packet_replay.py"))
    listed = json.loads((kit/"addendum/part-8/cert/sources.json").read_text())["git_blobs"]
    sources = {}
    for rel in listed:
        if rel.endswith(".lean") and ("artifacts/part-5/" in rel or "addendum/part-7/" in rel):
            # Part 7 moved into the merged report in this revision.
            src = root/rel.replace("/addendum/part-7/", "/artifacts/part-7/")
            sources[src.stem] = src
    sources["RealReceiver"] = root/adapter["PINS"]["adapter"]
    sources["LogFloor"] = kit/"artifacts/part-6/bit_art/upstream/LogFloor.lean"
    sources["MonicProduct"] = kit/"addendum/part-8/cert/MonicProduct.lean"
    additions = {s.stem: s for sub in ("analytic","endpoint","kernel") for s in (HERE/sub).glob("*.lean")}
    sources.update(additions)
    audited = []
    with tempfile.TemporaryDirectory(prefix="ipra-port-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)]+[str((root/x).resolve()) for x in paths]))
        done = set()

        def compile_module(name):
            if name in done:
                return
            code = sources[name].read_text()
            if name not in additions:
                code = adapter["in_project"](name, code)
            for import_name in re.findall(r"^import (\w+)$", code, re.M):
                if import_name in sources:
                    compile_module(import_name)
            (work/(name+".lean")).write_text(code)
            result = run(work,[str(lean),"-s","65536","-o",name+".olean",name+".lean"],env)
            if "sorryAx" in result or "declaration uses 'sorry'" in result:
                raise ValueError(result)
            if name in additions:
                expected = set(re.findall(r"^#print axioms (\w+)$", code, re.M))
                got = {}
                for ident, axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", result):
                    if set(filter(None, axioms.split(", "))) - TRUST:
                        raise ValueError(result)
                    got[ident.rsplit(".",1)[-1]] = ident
                if not expected or set(got) != expected:
                    raise ValueError("Incomplete axiom audit: "+result)
                audited.extend(got.values())
                print(result, flush=True)
            done.add(name)

        for name in sorted(additions):
            compile_module(name)
        print(f"PASS: {len(audited)} named declarations; {len(done)-len(additions)} supplemental imports compiled from source.")

if __name__ == "__main__":
    main()
