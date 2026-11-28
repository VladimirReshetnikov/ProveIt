#!/usr/bin/env python3
"""Read immutable blobs from a local ProveIt Git object database and repeat source accounting."""
import csv
import hashlib
from pathlib import Path
import subprocess
import sys

PIN = "f05a07be3bda29ddd100931fdb4bb28aeeaaa52b"
BASE = "Analysis/GeneralizedRiemannHypothesis"
GREEN = "Lib/LocalGL/Green/"
BANDS = [
    ("Socle support and its previous interval proof", GREEN+"CuspidalFunctions", [(58,88),(106,132)]),
    ("Weighted block average, reality and cuspidality", GREEN+"CuspidalFunctions", [(138,204),(238,251)]),
    ("Primary support and dependency on eigenvalues", GREEN+"CuspidalFunctions", [(291,403)]),
    ("Scalar polynomial and class product", GREEN+"CuspidalFunctions", [(450,608)]),
    ("Multiplication classes and torus-pairing proof", GREEN+"CuspidalFunctions", [(627,734)]),
    ("Identity indicator through degree bounds", GREEN+"TauFunctions", [(673,797)]),
    ("Single-generator level and ramification rank", "New/UpperBound/Size/ShortColumns", [(820,953)]),
    ("Source interpolation and unit arguments", "Lib/CM/Integrality/IntegralSections",
     [(47,68),(304,322),(362,426)]),
]
ROOT = "https://github.com/VladimirReshetnikov/ProveIt/blob/" + PIN + "/"
PROPOSALS = {
    "bessel_dual_completion":"Explicit Bessel dual vectors and bounds for a Gram section",
    "cm_norm_theta_simplification":"CM norm cancellation in a theta product using fewer factors",
    "cyclotomic-interpolation-and-theta-lifts":"Simultaneous cyclotomic torsion selection and moment spanning",
    "grh-arithmetic-simplifications":"Fractional generator of a tight frame and Frobenius null frames",
    "grh-direct-period-groups":"Direct period groups and a rational stationary-position construction",
    "grh-two-precision-descent":"Two-precision coefficient descent, single-peak estimates and quotient sampling",
    "grh_adaptive_far_cutoff":"Choice of a favorable distant prime-sum cutoff",
    "grh_archimedean_simplification":"Gaussian domination, balanced sets and Haar coordinates",
    "grh_finite_grids":"Finite-field depth grids, frequency counts and principal-minor estimates",
    "grh_frobenius_jet_simplification":"Finite elliptic Frobenius jets and integral inversion",
    "grh_frobenius_prefix_review":"Local crystalline Frobenius bounds at the final precision",
    "grh_lattice_count":"Congruence-row counts, sublattice sums and zeta factors",
    "grh_order_tests_2026-11-27":"Relaxing multiplicative-order tests on distinguished finite-field labels",
    "grh_simplification":"Primary characteristic-polynomial eigenfilters and direct Abel summation",
    "grh_simplifications":"Ordinary Frobenius determinant witness and analytic truncation",
    "grh_stationary_position":"Signed rational quadrature and a scalar Selmer witness",
    "newton_torsion_simplification":"Cyclotomic specialization by Newton divided differences",
    "orbital_theta_exchange":"Representatives and finite coinvariants for theta exchange",
    "proof_simplifications":"Fourier selection, Perron shift and affine ramified spanning",
    "rh-simplifications":"Moment rank, torsion interpolation and an auxiliary prime sieve",
    "shorter-theta-lift-proof":"Auxiliary-prime selection, direct ramified spanning and PNT inputs",
    "signed_theta_gain_simplification":"Signed local colength costs in the determinant comparison",
}
repo = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve() if len(sys.argv)>2 else Path.cwd()
out.mkdir(exist_ok=True, parents=True)


def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def blob(path):
    return git("show", PIN+":"+path)


def table(name, header, rows):
    with (out/name).open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


rows = []
for role, mod, intervals in BANDS:
    path = BASE+"/Lean/grh/src/"+mod+".lean"
    raw = blob(path)
    lines = raw.decode().splitlines()
    for lo, hi in intervals:
        assert 1 <= lo <= hi <= len(lines)
        rows.append((role, mod,lo,hi,hi-lo+1,hashlib.sha256(raw).hexdigest(),
                     ROOT+path+f"#L{lo}-L{hi}"))
table("source-blocks.tsv", ["role","module","first","last","physical_lines","file_sha256","source"],rows)
prop_path = BASE+"/docs/proposals"
directories = git("ls-tree","-d","--name-only",PIN+":"+prop_path).decode().splitlines()
assert set(directories) == set(PROPOSALS)
rows = []
for d in directories:
    directory = prop_path+"/"+d
    paths = git("ls-tree","-r","--name-only",PIN,"--",directory).decode().splitlines()
    texts = [p for p in paths if Path(p).suffix.lower()==".tex"]
    rows.append((d,PROPOSALS[d],len(texts),git("rev-parse",PIN+":"+directory).decode().strip(),
                 ROOT.replace("/blob/","/tree/")+directory))
table("proposal-census.tsv",["directory","topics","tex_files","git_tree","source"],rows)
print(f"{PIN}: {len(directories)} proposal directories; {sum(i[2] for i in rows)} TeX files.")
for role, mod, spans in BANDS:
    print(f"{sum(e-s+1 for s,e in spans):3d}  {role}")
