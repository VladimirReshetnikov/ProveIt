"""Apply both existing theta-addition patches and the proposal to an isolated tree."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
archive = Path(__file__).resolve().parents[1]
base = Path("Analysis/GeneralizedRiemannHypothesis")
project = base / "Lean/grh"
published = root / base / "docs/proposals/grh-theta-addition-review/grh-theta-addition/patches"
patches = [published / name for name in ["cm-addition-laws.patch","parity-projection.patch"]]
patches.append(archive / "lean/good-reduction.patch")
with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    for patch in patches:
        for line in patch.read_text().splitlines():
            if not line.startswith("--- a/"):
                continue
            target = tmp / line[6:]
            if not target.exists():
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes((root / line[6:]).read_bytes())
        for flags in (["--check"], []):
            subprocess.run(["git","apply",*flags,str(patch)],cwd=tmp,check=True)
        print("Patch applied:", patch.name)
    assert (tmp/project/"src/Lib/CM/GoodReduction.lean").read_bytes() == (archive/"lean/GoodReduction.lean").read_bytes()
    theta = (tmp/project/"src/Lib/CM/Sigma/ThetaSections.lean").read_text()
    for name in ["sigma_sq_eq_translatedX_mul_theta_sq","theta_sq","deriv_translatedX_sq","deriv_translatedX"]:
        assert "lemma "+name+" " in theta, name
    assert "lemma translatedX_mul_translatedX_add_t " not in theta
    assert "translatedX_mul_translatedX_add_t" not in (archive/"lean/GoodReduction.lean").read_text()
    print("All four required source interfaces survive. The obsolete translate helper is absent.")
    print("The composed CM module equals the supplied candidate byte for byte.")

    direct = archive / "lean/direct/use-direct-valuation.patch"
    for flags in (["--check"], []):
        subprocess.run(["git", "apply", *flags, str(direct)], cwd=tmp, check=True)
    direct_source = (tmp/project/"src/Lib/CM/GoodReduction.lean").read_bytes()
    direct_sha256 = hashlib.sha256(direct_source).hexdigest()
    assert direct_sha256 == "3c2915eabdd4e054b6e2c940112928b10fb70555df5648fc03284d9e680dfa4f"
    print("The direct variant also applies. SHA-256:", direct_sha256)
