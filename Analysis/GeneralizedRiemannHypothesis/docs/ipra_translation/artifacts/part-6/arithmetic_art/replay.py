"""Rebuild the three GRH first-layer modules against the ProveIt root calculus."""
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
PART5 = "Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/addendum/part-5"
TRUST = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "RisingMoments": {"nonzero_power_moment", "zeroth_power_moment",
                      "triangular_identity", "mixed_base_identity", "field_mixed"},
    "FieldTrace": {"trace_mod", "root_filter", "root_trace"},
    "PacketRootCount": {"count_agrees", "divisor_count", "packet_gcd", "first_layer_closed"},
}


def shell(cwd, argv, env=None):
    result = subprocess.run(argv, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("Failure in " + str(argv) + "\n" + result.stdout)
    return result.stdout.strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="ProveIt checkout with its root Lake project")
    parser.add_argument("--part5", type=Path, help="optional separate copy of part-5")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    root = args.root.resolve()
    # The part-5 bundle now lives beside this one (artifacts/part-5); the old
    # path is kept for checkouts of the pinned revision.
    data = (args.part5 or (root / PART5 if (root / PART5).is_dir() else HERE.parent.parent / "part-5")).resolve()
    pins = json.loads((HERE / "source_pins.json").read_text())
    for path, want in pins["part5"].items():
        if sha256(data / path) != want:
            raise ValueError("Unexpected part-5 file: " + path)
    current = json.loads((HERE / "current_git_blobs.json").read_text())
    def blob(path):
        data = path.read_bytes()
        return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if all(blob(root / path) == want for path, want in current.items()):
        frozen = "d97f9ca4d86369358c8fd71c5f109a245ac1f305"
    else:
        frozen = "ccf0d9a5882726d5aa249585711ced3ee9b2c26b"
        for path, want in pins["root"].items():
            if sha256(root / path) != want:
                raise ValueError("Unexpected root source: " + path)
    helper = runpy.run_path(str(data / "integration/packet_replay.py"))
    adapt = helper["in_project"]
    rp = helper["PINS"]
    if frozen.startswith("ccf0d9"):
        for path, want in {**rp["git_blobs"], **helper["PACKET_PINS"]["git_blobs"]}.items():
            helper["check_pin"](root / path, want)
    targets = ["IPRADerivations.AnalyticNumberTheory.Fermat",
               "IPRADerivations.Core.SumReflect",
               "IPRADerivations.Foundations.NegativeTranslation",
               "IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses",
               "IPRADerivations.Core.Pairing"]
    shell(root, [args.lake, "build", *(t + ":olean" for t in targets)])
    lean = Path(shell(root, [args.lake, "env", "lean", "--print-prefix"])) / "bin/lean"
    version = shell(root, [str(lean), "--version"])
    if "version 4.32.0," not in version:
        raise ValueError(version)
    for package, rev in rp["packages"].items():
        if shell(root / ".lake/packages" / package, ["git", "rev-parse", "HEAD"]) != rev:
            raise ValueError("Unexpected package revision for " + package)
    print("ProveIt root sources, verified as Git blobs at:", frozen)
    print(version)
    paths = {Path(p).stem: data / p for p in pins["part5"] if p.endswith(".lean")}
    paths.update({name: HERE / (name + ".lean") for name in EXPECTED})
    paths["RealReceiver"] = root / rp["adapter"]
    stack = set()
    built = set()
    with tempfile.TemporaryDirectory(prefix="grh-first-layer-") as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(build) + os.pathsep +
                   shell(root, [args.lake, "env", "printenv", "LEAN_PATH"]))

        def compile_module(name):
            if name in built:
                return
            if name in stack:
                raise ValueError("Import cycle through " + name)
            stack.add(name)
            text = adapt(name, paths[name].read_text())
            for dep in re.findall(r"^import (\w+)$", text, flags=re.M):
                if dep in paths:
                    compile_module(dep)
            (build / (name + ".lean")).write_text(text)
            output = shell(build, [str(lean), "-o", name + ".olean", name + ".lean"], env)
            if "sorryAx" in output or "declaration uses 'sorry'" in output:
                raise ValueError(output)
            if name in EXPECTED:
                audits = re.findall(r"'GRHPort\.\w+\.(\w+)' depends on axioms: \[([^\]]*)\]", output)
                if {short for short, _ in audits} != EXPECTED[name]:
                    raise ValueError("Missing theorem audit: " + output)
                for short, axioms in audits:
                    if not set(axioms.split(", ")) <= TRUST:
                        raise ValueError("Unexpected host axioms for " + short)
                print(output)
            built.add(name)
            stack.remove(name)

        compile_module("PacketRootCount")
    print(f"PASS: {len(built)} supplemental modules compiled from source; "
          f"{sum(map(len, EXPECTED.values()))} new theorem audits.")


if __name__ == "__main__":
    main()
