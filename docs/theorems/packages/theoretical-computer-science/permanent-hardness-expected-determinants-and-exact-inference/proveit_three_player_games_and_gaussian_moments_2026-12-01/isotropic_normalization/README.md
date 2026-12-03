# Gaussian moments with hard normalization

This research note proves a hierarchy of explicitly described analytic,
strongly log-concave probability densities whose joint moments agree exactly
with a standard Gaussian through any prescribed finite order, while their
normalizing constant and the next specified one-coordinate moment encode the
permanent.

The main case has dimension `2 L n` and agrees with the Gaussian on every
polynomial of total degree less than `4 L`. Its normalized coordinate moment of
order `4 L` is

`1 - rho_L + rho_L / Z(A)`,

where `rho_L = 2^(4L) / binom(4L,2L)^2` and
`Z(A) = 1 + lambda * perm(A)`.

The elementary `L=1` construction uses dimension `2n`, rational parameters,
exponentials, and a logarithm. It is exactly centered and isotropic, has a
known minimizer at zero, and has a hard normalizer and hard fourth moment
simultaneously. This answers an explicitly proposed extension in the
ProveIt package `gaussian_inference_research`.

## Contents

- `gaussian_moment_hierarchy.tex`: complete manuscript with proofs and sources.
- `gaussian_moment_hierarchy.pdf`: compiled manuscript.
- `verification/verify_exact.py`: exact rational checks of the quadrature,
  permanent filter, first-moment-defect identities and precision reductions.
- `verification/results.json`: recorded verification output.
- `Makefile`: build and verification commands.
- `source_manifest.json`: pinned source URLs and Git blob identifiers.
- `independent_audit.md`: independent review of the mathematical deductions.

## Assumptions and status

The construction, moment identities, curvature bounds, precision reductions,
and curvature rigidity theorem are proved in the note. Superpolynomial
arithmetic circuit lower bounds use the Anthropic permanent lower bound
cataloged by ProveIt, accepted as a premise as requested. Standard #P-hardness
of the 0-1 permanent supplies the separate bit-complexity reduction. No Lean
formalization is claimed. Historical priority beyond the inspected catalog
and nearby literature is not certified.

Exact isotropy is stated at the standard-Gaussian scale. Curvature is bounded
on both sides of the identity. The note proves why retaining exact isotropy
and requiring the Hessian to lie everywhere on only one side of the identity
would force the law to be Gaussian.

## Reproduction

Run `python3 verification/verify_exact.py` and then `make` in this
directory. The verification script uses only Python's standard library.
A normal installation of pdflatex and the packages named in the manuscript
preamble is sufficient to rebuild the PDF.
