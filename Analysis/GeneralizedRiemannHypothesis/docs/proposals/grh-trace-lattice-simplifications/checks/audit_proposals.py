import argparse
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description='Reproduce the four-snapshot proposal census from local Git objects.')
parser.add_argument('repo', type=Path)
repo = parser.parse_args().repo
p='Analysis/GeneralizedRiemannHypothesis/docs/proposals'
subjects={
'bessel_dual_completion':'Exact completion of quadrature frames and a pointwise derivative estimate for the Bessel Gram section. The latter candidate was excluded from this report.',
'cm_norm_theta_simplification':'CM norm cancellation and four-copy local theta sharpness.',
'cyclotomic-interpolation-and-theta-lifts':'Cyclotomic interpolation, powers of one twist, moment selection of translates.',
'grh-arithmetic-simplifications':'Inverse-different fractional generator for an integral tight frame; Frobenius-paired null frames. The trace-dual lattice identity here works for arbitrary different ideals.',
'grh-direct-period-groups':'Direct period estimates on the original groups and rational functions for stationary position.',
'grh-two-precision-descent':'Two-precision Selmer descent, single matrix-coefficient peak and sampling a quotient.',
'grh_adaptive_far_cutoff':'Gamma-moment selection of the far cutoff.',
'grh_archimedean_simplification':'Gaussian domination on frame subspaces, balanced sets, unipotent integration. The compact Haar mass is a different normalization integral.',
'grh_finite_grids':'Finite-field grids for depth, finite-place frequency counting and principal minor estimates.',
'grh_frobenius_prefix_review':'Finite Frobenius prefix with a mixed cokernel annihilator.',
'grh_simplification':'Characteristic-polynomial filters for twisted Hecke trace transfer and Abel summation. The related spectral-projector candidate was excluded.',
'grh_frobenius_jet_simplification':'Finite Frobenius certificates for jet divisibility and a separate first-derivative sharpness certificate.',
'grh_lattice_count':'Count rows killing a sublattice and keep consecutive zeta exponents in the finite-index sum. This report supplies the complementary sum over rational spans.',
'grh_order_tests_2026-11-27':'Local norm and order tests for labels of finite-field types.',
'grh_simplifications':'Determinant obstruction in the odd Selmer bound and a direct Abel/Landau estimate.',
'grh_stationary_position':'Joint quadrature for stationary position and scalar odd-Selmer bound.',
'newton_torsion_simplification':'Newton divided differences on primitive shells for torsion specialization.',
'orbital_theta_exchange':'Canonical sections for matching and twisted orbital coinvariants of theta exchange.',
'proof_simplifications':'Twist selection with short Dirichlet polynomials, Fourier completion, contour shift and ramified-source spanning.',
'rh-simplifications':'Auxiliary-prime sieve, rank selection on the ramified source, torsion specialization.',
'shorter-theta-lift-proof':'Twist sieve/zero detection and direct ramified-source spanning.',
'signed_theta_gain_simplification':'Signed product formula and leaner local colength/determinant budget.'
}
def git(*args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


revisions = [
    "e091e5131af582af7dcc6f0ed4c9367f0569c6cc",
    "aa8cc2022997b27e66b63321655c102a3db435be",
    "f05a07be3bda29ddd100931fdb4bb28aeeaaa52b",
    "d2ce56328c6a1f95aa207c5a058b223aecffa878",
]
entries = {}
for revision in revisions:
    for line in git("ls-tree", f"{revision}:{p}").splitlines():
        prefix, name = line.split("\t")
        entries.setdefault(name, {})[revision] = prefix.split()[2]

assert set(subjects) == set(entries)
column_names = [f"tree_at_{revision[:8]}" for revision in revisions]
print("directory", *column_names, "subject_and_overlap", sep="\t")
for name, versions in sorted(entries.items()):
    trees = [versions.get(revision, "-") for revision in revisions]
    print(name, *trees, subjects[name], sep="\t")
