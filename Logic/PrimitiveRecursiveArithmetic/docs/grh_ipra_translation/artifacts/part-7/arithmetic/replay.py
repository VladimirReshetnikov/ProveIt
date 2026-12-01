"""Build the polynomial-mask and canonical-word derivations against ProveIt."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
P5 = Path("Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/addendum/part-5")
EXPECTED = {
    "PolynomialMasks": {"allIntro", "productIntro", "productColumn", "divideElim",
                        "divideIntro", "irreducibleExcludes"},
    "RadixWords": {"wordExt", "joinWord", "splitWord", "reconstruct", "coefficientDigit"},
    "PackRows": {"wordBound", "readCoefficient"},
    "EqualDegree": {"unitConvolution", "sameDegree", "irreducibleDivisor"},
}
AUDIT = re.compile(r"'GRHPort\.(\w+)\.(\w+)' depends on axioms: \[([^\]]*)\]")


def run(cwd, args, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"Failed {args!r}\n{result.stdout}")
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="ProveIt root including part 5")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    root = args.root.resolve()
    # The part-5 bundle now lives beside this one (artifacts/part-5); the old
    # path is kept for checkouts of the pinned revision.
    part5 = root / P5 if (root / P5).is_dir() else HERE.parent.parent / "part-5"
    pins = json.loads((HERE / "inputs.json").read_text())
    for name, digest in pins["root_git_blobs"].items():
        data = (root / name).read_bytes()
        if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\x00" + data).hexdigest() != digest:
            raise ValueError("Unexpected root source " + name)
    for name, digest in pins["part5_sha256"].items():
        if hashlib.sha256((part5 / name).read_bytes()).hexdigest() != digest:
            raise ValueError("Unexpected part-5 file " + name)
    adapter = runpy.run_path(str(part5 / "integration/packet_replay.py"))
    base = adapter["PINS"]
    for package, sha in base["packages"].items():
        if run(root / ".lake/packages" / package, ["git", "rev-parse", "HEAD"]) != sha:
            raise ValueError("Unexpected dependency " + package)
    targets = ["IPRADerivations.AnalyticNumberTheory.Fermat",
               "IPRADerivations.Core.CommonLemmas", "IPRADerivations.Core.BoundedSums",
               "IPRADerivations.Foundations.NegativeTranslation",
               "IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses",
               "IPRADerivations.Core.Pairing"]
    run(root, [args.lake, "build", *(t + ":olean" for t in targets)])
    lean = Path(run(root, [args.lake, "env", "lean", "--print-prefix"])) / "bin/lean"
    version = run(root, [str(lean), "--version"])
    if "version 4.32.0," not in version:
        raise ValueError("Unexpected Lean version " + version)
    print(version, flush=True)
    print("Pinned root inputs and part-5 supplemental inputs matched.", flush=True)
    sources = {Path(p).stem: part5 / p for p in pins["part5_sha256"] if p.endswith(".lean")}
    sources["RealReceiver"] = root / base["adapter"]
    sources.update({name: HERE / (name + ".lean") for name in EXPECTED})
    with tempfile.TemporaryDirectory(prefix="grh-polynomial-words-") as path:
        build = Path(path)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep
                   + run(root, [args.lake, "env", "printenv", "LEAN_PATH"]))
        compiled = set()

        def compile_module(name):
            if name in compiled:
                return
            contents = adapter["in_project"](name, sources[name].read_text())
            for dep in re.findall(r"^import (\w+)$", contents, flags=re.M):
                if dep in sources:
                    compile_module(dep)
            file = build / (name + ".lean")
            file.write_text(contents)
            out = run(build, [str(lean), "-s", "65536", "-o", name + ".olean", file.name], env)
            if "sorryAx" in out or "declaration uses 'sorry'" in out:
                raise ValueError(out)
            if name in EXPECTED:
                audits = AUDIT.findall(out)
                if {(m, decl) for m, decl, _ in audits} != {(name, d) for d in EXPECTED[name]}:
                    raise ValueError("Missing audited declaration: " + out)
                if any(set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                       for _, _, axioms in audits):
                    raise ValueError(out)
                print(out, flush=True)
            compiled.add(name)

        compile_module("EqualDegree")
        compile_module("PackRows")
        print(f"PASS: {len(compiled)} supplemental modules, "
              f"{sum(map(len, EXPECTED.values()))} new declarations audited.")


if __name__ == "__main__":
    main()
