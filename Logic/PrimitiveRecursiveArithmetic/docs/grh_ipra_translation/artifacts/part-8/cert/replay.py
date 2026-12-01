"""Rebuild and audit the object-level monic division module against the pinned repository."""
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
TRANSLATION = Path("Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(root, argv, env=None):
    result = subprocess.run(argv, cwd=root, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    root = args.root.resolve()
    pins = json.loads((HERE / "sources.json").read_text())
    for name, wanted in pins["git_blobs"].items():
        data = (root / name).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if actual != wanted:
            raise ValueError("Wrong repository input: " + name)
    print("All", len(pins["git_blobs"]), "source blobs matched", pins["commit"], flush=True)
    kit = root / TRANSLATION
    part5 = kit / "artifacts/part-5"
    adapter = runpy.run_path(str(part5 / "integration/packet_replay.py"))
    for package, sha in adapter["PINS"]["packages"].items():
        if run(root / ".lake/packages" / package, ["git", "rev-parse", "HEAD"]) != sha:
            raise ValueError("Wrong Lean dependency: " + package)
    roots = ["Core.CommonLemmas", "Core.BoundedSums", "Core.Pairing", "AnalyticNumberTheory.Fermat",
             "AnalyticNumberTheory.Riemann.Hypotheses", "Foundations.NegativeTranslation"]
    run(root, [args.lake, "build", *["IPRADerivations." + target + ":olean" for target in roots]])
    lean = Path(run(root, [args.lake, "env", "lean", "--print-prefix"])) / "bin/lean"
    version = run(root, [str(lean), "--version"])
    if "version 4.32.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    sources = {Path(k).stem: root / k for k in pins["git_blobs"] if k.endswith(".lean")
               and ("artifacts/part-5/" in k or "addendum/part-7/" in k)}
    sources["RealReceiver"] = root / adapter["PINS"]["adapter"]
    sources["MonicProduct"] = HERE / "MonicProduct.lean"
    lakepath = run(root, [args.lake, "env", "printenv", "LEAN_PATH"]).split(os.pathsep)
    with tempfile.TemporaryDirectory(prefix="grh-monic-division-") as temporary:
        build = Path(temporary)
        absolute_paths = [str(build)] + [str((root / p).resolve()) for p in lakepath]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(absolute_paths))
        done = set()

        def compile_one(name):
            if name in done:
                return
            content = adapter["in_project"](name, sources[name].read_text())
            for dep in re.findall(r"^import (\w+)$", content, re.M):
                if dep in sources:
                    compile_one(dep)
            (build / (name + ".lean")).write_text(content)
            output = run(build, [str(lean), "-s", "65536", "-o", name + ".olean", name + ".lean"], env)
            if "sorryAx" in output or "declaration uses 'sorry'" in output:
                raise ValueError(output)
            if name == "MonicProduct":
                reports = re.findall(r"'GRHPort\.MonicProduct\.(\w+)' depends on axioms: \[([^\]]*)\]", output)
                expected = set(re.findall(r"^#print axioms (\w+)$", content, re.M))
                if expected != {entry for entry, _ in reports} or len(expected) != 21 or len(reports) != 21:
                    raise ValueError("Missing declaration audit: " + output)
                for _, ax in reports:
                    if set(ax.split(", ")) - ALLOWED:
                        raise ValueError(output)
                print(output, flush=True)
            done.add(name)

        compile_one("MonicProduct")
        print("PASS:", len(done), "supplemental modules built in a fresh directory.")


if __name__ == "__main__":
    main()
