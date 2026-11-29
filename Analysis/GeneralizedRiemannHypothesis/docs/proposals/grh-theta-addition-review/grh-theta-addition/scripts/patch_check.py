"""Apply the candidate patches in a temporary directory and check in-tree name use."""
from pathlib import Path
import argparse
import re
import shutil
import subprocess
import tempfile

PIN = "9f4baafefb9e7b63eddc520f55747daf0ed20623"
PREFIX = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh/src")
FILES = (
    Path("Lib/CM/Sigma/ThetaSections.lean"),
    Path("Lib/CM/Integrality/Doubling.lean"),
    Path("Lib/CM/Integrality/IntegralSections.lean"),
)
RETIRED = ("exists_mul_sigma_sq_eq_translatedX_mul_theta_sq", "translatedX_mul_translatedX_add_t",
           "twistedTranslate_t_sigma_zero_ne_zero", "sigma_add_t", "theta_add_t",
           "twistedTranslate_t_sigma_zero_pow_four", "exists_translatedX_eq",
           "eq_zero_of_even_of_eq_theta_pow_mul_eval")
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    repo = parser.parse_args().repo.resolve()
    base = Path(__file__).resolve().parents[1]
    patches = sorted((base / "patches").glob("*.patch"))
    head = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise SystemExit(f"Expected {PIN}, found {head}")
    print("Base", head)
    pattern = re.compile(r"\b(?:" + "|".join(RETIRED) + r")\b")
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        for name in FILES:
            target = stage / PREFIX / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / PREFIX / name, target)
        for patch in patches:
            subprocess.run(["git", "apply", "--check", patch], cwd=stage, check=True)
            subprocess.run(["git", "apply", patch], cwd=stage, check=True)
            print(patch.name)
            print(subprocess.check_output(["git", "apply", "--numstat", patch], cwd=stage, text=True).strip())
        for name in (repo / PREFIX).rglob("*.lean"):
            staged = stage / PREFIX / name.relative_to(repo / PREFIX)
            body = (staged if staged.exists() else name).read_text()
            if match := pattern.search(body):
                raise SystemExit(f"Retired reference {match[0]} in {name}")
        print("Applied both patches in order. No references to the eight retired names remain in src.")
if __name__ == "__main__":
    main()
