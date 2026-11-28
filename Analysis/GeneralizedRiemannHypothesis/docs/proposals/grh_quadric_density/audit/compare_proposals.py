#!/usr/bin/env python3
"""Reproduce the folder inventory, report-text scan, and reviewed scopes.

Pass a ProveIt checkout as the only argument. The scope column records manual
reading. The identifier scan is complementary and does not prove originality.
"""
import argparse
import csv
from pathlib import Path
import subprocess
import sys

# Reviewed against the paper titles, conclusions, subordinate chapters and
# source-anchored applications. Directory tree hashes distinguish revisions.
SCOPE = {
    'bessel_dual_completion': (
        'Real Bessel conjugator from quadrature duals; Gram-section derivative.',
        'Uses signed real interpolation and operator norms on an archimedean orbit.'),
    'grh-characteristic-polynomial-filters': (
        'Twisted eigensystem transfer by characteristic-polynomial filters; Abel estimates.',
        'Controls spectra and analytic truncation.'),
    'grh-green-socle-simplifications': (
        'Green characters via primary socles and flags; free-level fibres; integral CM sections.',
        'Its fibre argument concerns supports and basis vectors for ramified forms.'),
    'grh-parahoric-fock': (
        'Projective return weights for a local Hecke product; Fejér contractions in the real Fock model.',
        'The finite-place input is a two-subgroup walk on projective lines. The Fock approximation is archimedean.'),
    'grh_direct_convolution_2026-11-28': (
        'Scalar adjoint-energy identity and quotient norm transfer for the real Bessel Schur bound.',
        'Bounds L2 norms of convolution using a minimal idempotent and its formal degree. Its attribution list mentions generic continuity lemmas in QuadricDisintegration; it does not replace a finite-place norm-fibre estimate.'),
    'grh_finite_jet': (
        'Finite Taylor expansion of the Laplace transform for a favourable remote cutoff.',
        'Changes analytic selection of a cutoff, following the adaptive far-cutoff proposal.'),
    'grh-trace-lattice-simplifications': (
        'Trace lattices and complementary ranks; compact Haar mass via the real Cayley chart.',
        'Counts global subspaces and computes an archimedean group volume.'),
    'grh_adaptive_far_cutoff': (
        'Gamma averages choose a favourable prime-remainder cutoff.',
        'Averages a signed analytic remainder over cutoffs.'),
    'grh_frobenius_prefix_review': (
        'Unramified and mixed crystalline descent using a finite Frobenius prefix.',
        'Estimates local lift-ideal cokernels.'),
    'grh_green_character_simplification': (
        'Green character degrees and other identities; ramified short forms; Bessel Haar invariance.',
        'The Haar step proves conjugation invariance on a unipotent Bessel group by a commutator.'),
    'grh_lattice_count': (
        'Rows annihilating sublattices and a submodule-zeta recursion.',
        'Bounds off-diagonal lattice multiplicities. The local quadric bound feeds the main term.'),
    'grh_simplifications': (
        'Selmer determinant discrepancy for a congruence-Hom module; direct Abel estimate.',
        'Bounds finite congruence modules and a complex analytic sum.'),
    'proof_simplifications': (
        'Auxiliary-prime selection, Fourier/Perron estimates and direct ramified spanning.',
        'The spanning change consumes the moment inequalities after the local density estimate.'),
    'shorter-theta-lift-proof': (
        'Quadratic-character zero detection, direct ramified spanning, prime-number estimates.',
        'Its Gauss transform estimates a one-variable quadratic Dirichlet twist.'),
    'signed_theta_gain_simplification': (
        'Signed divisibility and colength using a fixed determinant.',
        'Changes the arithmetic comparison of a determinant across places.'),
}
ANCHORS = ['StandardQuadrics', 'SemilocalDensityBounds', 'classGaussSum',
           'exists_kernel_isDisintegration_le', 'lintegral_contentIndex_pow_le']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    root = parser.parse_args().checkout.resolve()
    rel = Path('Analysis/GeneralizedRiemannHypothesis/docs/proposals')
    row = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    row.writerow(['directory', 'git_tree', 'TeX_Markdown_README_file_count',
                  'files_with_exact_target_anchors', 'reviewed_mechanisms', 'relation_to_this_application'])
    for p in sorted((root / rel).iterdir()):
        if not p.is_dir():
            continue
        texts = [f for f in p.rglob('*') if f.is_file() and
                 (f.suffix.lower() in {'.tex', '.md'} or f.name.startswith('README'))]
        hit = []
        for f in sorted(texts):
            src = f.read_text()
            words = [w for w in ANCHORS if w in src]
            if words:
                hit.append(f'{f.relative_to(p)} [{", ".join(words)}]')
        tree = subprocess.check_output(['git', 'rev-parse', 'HEAD:' + str(rel / p.name)],
                                       cwd=root, text=True).strip()
        row.writerow([p.name, tree, len(texts), ', '.join(hit) or 'none', *SCOPE[p.name]])


if __name__ == '__main__':
    main()
