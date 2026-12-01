"""Build the guarded degree rule and check two literal composite cases on ProveIt."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
ARITH = HERE.parent / "arithmetic_art"
COMMON = runpy.run_path(str(ARITH / "replay.py"))
shell = COMMON["shell"]
ARGS = argparse.ArgumentParser(description=__doc__)
ARGS.add_argument("root", type=Path)
ARGS.add_argument("--part5", type=Path)
ARGS.add_argument("--lake", default="lake")


def main():
    args = ARGS.parse_args()
    root = args.root.resolve()
    data = (args.part5 or root / COMMON["PART5"]).resolve()
    blobs = json.loads((ARITH / "current_git_blobs.json").read_text())
    for path, want in blobs.items():
        value = (root / path).read_bytes()
        header = b"blob " + str(len(value)).encode() + b"\0"
        if hashlib.sha1(header + value).hexdigest() != want:
            raise ValueError("Unexpected frozen file " + path)
    pins = json.loads((ARITH / "source_pins.json").read_text())["part5"]
    for path, want in pins.items():
        if COMMON["sha256"](data / path) != want:
            raise ValueError("Unexpected supplemental file " + path)
    helper = runpy.run_path(str(data / "integration/packet_replay.py"))
    base = helper["PINS"]
    for package, rev in base["packages"].items():
        if shell(root / ".lake/packages" / package, ["git", "rev-parse", "HEAD"]) != rev:
            raise ValueError("Unexpected dependency " + package)
    targets = [*base["targets"], "IPRADerivations.Core.BoundedSums",
               "IPRADerivations.AnalyticNumberTheory.Riemann.ArithmeticReading"]
    shell(root, [args.lake, "build", *(t + ":olean" for t in targets)])
    lean = Path(shell(root, [args.lake, "env", "lean", "--print-prefix"])) / "bin/lean"
    print(shell(root, [str(lean), "--version"]))
    print("ProveIt source blobs verified for d97f9ca4d86369358c8fd71c5f109a245ac1f305")
    paths = {"RealReceiver": root / base["adapter"]}
    paths.update({name: data / "native/kernel" / (name + ".lean")
                  for name in ["ClosedAdapter", "ObjectEndpoint", "FactorScan"]})
    paths.update({name: HERE / (name + ".lean") for name in ["GuardedBudget", "CompositeWitness"]})
    audits = {"GuardedBudget": "factorBoundGuarded", "CompositeWitness": "rawComposite"}
    with tempfile.TemporaryDirectory(prefix="grh-guarded-budget-") as path:
        build = Path(path)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep
                   + shell(root, [args.lake, "env", "printenv", "LEAN_PATH"]))
        for name, source in paths.items():
            path = build / (name + ".lean")
            path.write_text(helper["in_project"](name, source.read_text()))
            out = shell(build, [str(lean), "-o", name + ".olean", str(path)], env)
            if "sorryAx" in out or "declaration uses 'sorry'" in out:
                raise ValueError(out)
            if name in audits:
                wanted = f"'GRHPort.{name}.{audits[name]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                if wanted not in out.splitlines():
                    raise ValueError("Missing clean kernel audit: " + out)
                print(wanted)
    print("PASS: literal composite cases for k=1 and k=3, plus the prime-guarded scan rule.")


if __name__ == "__main__":
    main()
