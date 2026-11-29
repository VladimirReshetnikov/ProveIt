"""Run as python3 catalogue.py /path/to/ProveIt to emit the pinned comparison table."""
from pathlib import Path
import subprocess
import csv
import sys

BASE = Path("Analysis/GeneralizedRiemannHypothesis/docs/proposals")
TOPICS = {
"dirichlet-grh-prime-windows": ("prime-windows/prime-windows.tex", "Real Euler-product anchor in a small disk; fixed-order signed sine test for a prime in an arithmetic progression and logarithmic window."),
"grh-proof-simplifications": ("report.tex", "Bordered determinant for Selmer twisting and valuation along a line; Hecke continuation by counting generators with a smooth unit partition; edgewise cyclic weights in Frobenius substitution."),
"grh-tuple-packing-and-minors": ("report.tex", "Pack generating tuples by reducing a lattice modulo a squared modulus; estimate real principal minors by trace-log expansion in matrix words and mixed norms."),
"grh_adelic_minima_and_cm_periods": ("report.tex", "Dyadic flag-residue count for translates and round-ball successive minima; Mellin–Poisson Gaussian expansion for CM period normalization."),
"grh_cup_transgression_review": ("grh_cup_transgression/report.tex", "Cup-homotopy on a quotient and transport of edge potentials along safe moves; Frobenius-difference descent."),
"grh_flag_density_simplification": ("grh_haar_factorization/report.tex", "Quotient determinant for the Hermitian flag Jacobian; complementary Haar factors, a triangular cutoff and positive QR for compact and indefinite groups."),
"grh_proof_simplifications_2": ("grh_proof_simplifications/report.tex", "Sum weighted local Bessel shells by denominator ideals; primitive torsion functions and Frobenius factorization for the tangent dimension in the Shimura model."),
"grh_simplification": ("grh_simplification.tex", "Construct a selfdual neighbour and integral section without the neighbour unitary, then prove its Heisenberg fixed line; secondary compact-torus Fourier reconstruction."),
"grh_simplification_proposal_2e2be247": ("grh_simplification_report/report.tex", "Finite-Hecke symmetrizer reconstruction, spherical average, minuscule Satake and U U* root chains; projector and square-zero gauge for gluing lattices."),
}

def main():
    repo = Path(sys.argv[1])
    pin = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"], text=True).strip()
    actual = {p.name for p in (repo / BASE).iterdir() if p.is_dir()}
    if actual != TOPICS.keys():
        sys.exit("Proposal set differs from this comparison snapshot.")
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("package","mechanisms","prose_files","primary_report","git_blob","revision"))
    for name,(file,topics) in sorted(TOPICS.items()):
        package = BASE/name
        main_file = package/file
        blob = subprocess.check_output(["git","-C",str(repo),"rev-parse",f"HEAD:{main_file}"], text=True).strip()
        n = sum(p.suffix.lower() in {".tex",".md"} for p in (repo/package).rglob("*") if p.is_file())
        writer.writerow((name,topics,n,str(main_file),blob,pin))
if __name__=="__main__":
    main()
