"""Reproduce current proposal inventory from the pinned ProveIt checkout."""
import argparse
import csv
import re
import subprocess
from pathlib import Path

PIN = "14a6a5c3bfcba64efa6957ab9b6b3abe73ecfc64"
DIR = "Analysis/GeneralizedRiemannHypothesis/docs/proposals"
MECHANISMS = {
    "grh-characteristic-polynomial-filters": "Polynomial filters for twisted eigensystems and direct Abel truncation.",
    "grh-parahoric-fock": "Finite parahoric Hecke return walk. Circle/Fejer polynomial approximation of archimedean Fock vectors.",
    "grh-trace-lattice-simplifications": "Trace-lattice sections, complementary lattices, compact unitary Haar mass in a Cayley chart.",
    "grh_adaptive_far_cutoff": "Signed remote prime remainder via positive Gamma moments.",
    "grh_direct_convolution_2026-11-28": "Scalar adjoint-convolution energy and quotient norm identity for the archimedean Bessel Schur estimate.",
    "grh_finite_jet": "Positive fixed-order finite differences to select a remote prime-sum cutoff.",
    "grh_green_character_simplification": "Green degree via flag enumeration, socle polynomials, graph counts, ramified form differences and Bessel Haar invariance.",
    "grh_quadric_density": "Local norm-fibre bounds by conditioning on half the coordinates of a hyperbolic form.",
    "grh_simplifications": "Determinant controls a congruence Hom module. Direct Abel summation for regular L-functions.",
    "proof_simplifications": "Good quadratic twists, smoothed Perron inversion, spanning ramified forms from selected translates.",
    "shorter-theta-lift-proof": "Quadratic-twist selection by short character sums or large sieve, direct ramified spanning and PNT inputs.",
    "signed_theta_gain_simplification": "Signed product formula and local colengths in determinant assembly.",
}
TARGET = re.compile(r'GaloisLaw|finMultiplier|VacuumProjections|omega_vacElem|finsum_finHeisenbergOp_unit_smul|stabilizer state|vacuum.{0,25}coset|coset.{0,25}vacuum', re.I)
CLOSE = {
    "grh-parahoric-fock": "Fejer-averaged real Fock approximants differ from exact finite adelic matrix coefficients and semilinear coordinate transport.",
    "grh_direct_convolution_2026-11-28": "The Archimedean convolution-Schur norm is an energy estimate on a quotient. It does not handle a lattice stabilizer of a finite Weil vacuum.",
    "proof_simplifications": "The translate-span works on ramified automorphic forms by second moments. Its quantified conclusion and operators differ from the exact orbit expansion.",
    "shorter-theta-lift-proof": "An averaged rank gain for ramified source forms uses selected translates, at a different proof stage.",
    "signed_theta_gain_simplification": "Works downstream on local colength and global normalization, leaving construction of theta inputs in place.",
}
def run(root, *args):
    return subprocess.check_output(['git','-C',str(root),*args]).decode().strip()
def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("repo",type=Path)
    arg.add_argument("output",type=Path)
    args = arg.parse_args()
    if run(args.repo, "rev-parse", "HEAD") != PIN:
        raise SystemExit("Use the pinned revision from the report.")
    base = args.repo / DIR
    folders = sorted(p for p in base.iterdir() if p.is_dir())
    assert set(d.name for d in folders) == MECHANISMS.keys()
    with args.output.open('w',newline='') as fp:
        t = csv.writer(fp)
        t.writerow(("folder","tree_oid","tex_count","prose_and_support_text_count","targeted_literal_hits","reviewed_mechanism","comparison"))
        for d in folders:
            files = sorted(p for p in d.rglob("*") if p.suffix.lower() in ('.tex','.md','.txt'))
            hits = sum(len(TARGET.findall(p.read_text(errors='replace'))) for p in files)
            oid = run(args.repo,"rev-parse",f"{PIN}:{DIR}/{d.name}")
            t.writerow((d.name,oid,sum(p.suffix=='.tex' for p in files),len(files),hits,MECHANISMS[d.name],CLOSE.get(d.name,"Independent mathematical target.")))
if __name__ == "__main__":
    main()
