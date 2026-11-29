"""Index source anchors, proposal directories and a shortest import path at the review revision."""
from pathlib import Path
from collections import deque
import argparse
import re
import subprocess

PIN = "9f4baafefb9e7b63eddc520f55747daf0ed20623"
BASE = "Analysis/GeneralizedRiemannHypothesis"
WEB = f"https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{BASE}/Lean/grh/src"
TARGETS = {
    "Main": ["riemannHypothesis", "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re"],
    "New.Reduction.OneSidedBound": ["grh"],
    "Lib.CM.Sigma.Basic": ["IsAppellHumbert.finrank_thetaSpace_nsmul"],
    "Lib.CM.Sigma.ThetaSections": ["theta_sq", "deriv_translatedX", "deriv_translatedX_sq", "theta_add_mul_theta_sub", "deriv_translatedY_zero", "exists_mul_sigma_sq_eq_translatedX_mul_theta_sq", "sigma_sq_eq_translatedX_mul_theta_sq", "translatedX_mul_translatedX_add_t", "exists_mul_eq_of_mem_sections", "sections_le_span_monomialSection", "taylorAtZero_monomialSection_eq"],
    "Lib.CM.Integrality.Doubling": ["twistedTranslate_t_sigma_zero_pow_four", "theta_two_mul", "sigma_two_mul_eq", "sigma_two_mul_sq", "doublingForms", "norm_doublingForms", "norm_det_eq_one_of_iterate_doublingForms"],
    "Lib.CM.Integrality.TorsionValues": ["squarePair_two_mul", "norm_squarePair"],
    "Lib.CM.Integrality.IntegralSections": ["exists_eq_theta_pow_mul_eval_of_even", "norm_det_squarePair_halvingPoint", "norm_deriv_translatedX_halvingPoint", "mem_span_monomialSection", "exists_polynomial_of_even"],
}
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    args = parser.parse_args()
    revision = subprocess.check_output(["git", "-C", args.repo, "rev-parse", "HEAD"], text=True).strip()
    if revision != PIN:
        raise SystemExit(f"Expected {PIN}, found {revision}")
    root = args.repo / BASE
    src = root / "Lean/grh/src"
    paths = {".".join(p.relative_to(src).with_suffix("").parts): p for p in sorted(src.rglob("*.lean"))}
    project = {m:p.read_text().splitlines() for m,p in paths.items()}
    print("Commit", revision)
    print("Lean modules", len(paths), "physical lines", sum(len(lines) for lines in project.values()))
    import_graph = {m:[x for s in lines for x in re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", s) if x in paths] for m,lines in project.items()}
    queue = deque([("Main",)])
    seen = {"Main"}
    while queue:
        path = queue.popleft()
        if path[-1] == "Lib.CM.Integrality.Doubling":
            print("\nOne chain of source imports, from importer to imported module")
            print("\n".join(path))
            break
        for child in import_graph[path[-1]]:
            if child not in seen:
                seen.add(child)
                queue.append(path + (child,))
    else:
        raise SystemExit("No import path to the target")
    print("\nAnchors in the review revision")
    for module, names in TARGETS.items():
        for name in names:
            regex = re.compile(r"^(?:(?:noncomputable|private|protected)\s+)*(?:lemma|theorem|def)\s+"+re.escape(name)+r"(?=\s|:|\()")
            lines = [i for i,s in enumerate(project[module], 1) if regex.search(s)]
            if len(lines) != 1:
                raise SystemExit(f"Missing or ambiguous anchor: {module} / {name}")
            print(f"{name}\t{WEB}/{paths[module].relative_to(src)}#L{lines[0]}")
    print("\nProposal directories")
    print("\n".join(p.name for p in sorted((root / "docs/proposals").iterdir()) if p.is_dir()))
if __name__ == "__main__":
    main()
