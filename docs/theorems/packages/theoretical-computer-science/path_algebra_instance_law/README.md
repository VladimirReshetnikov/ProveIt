# Instance-optimal exponents for acyclic path algebras

Research note — 2 December 2026. Start with `paper.pdf` (10 pages).

## Results

1. **Unconditional reverse restriction.** For any weighted finite acyclic quiver over any field, its multiplication tensor and the direct sum of rectangular matrix multiplication tensors in the existing heavy-chain compiler have ordinary and asymptotic ranks within a factor O((1+log H)^2 (1+log D)), where D is the algebra dimension and H is its maximum weighted path length. The reverse reduction separates inputs by rectangle depths and separates shared output coordinates by simultaneous binary masks, valid also in characteristic two.
2. **Instance-optimal exponent.** Assuming the exact rectangular exponent and exact asymptotic sum formula in the collection, the sum P of the individual rectangular asymptotic ranks determines optimal arithmetic circuit size up to D^{o(1)} factors (in exponent notation). This is an instance-by-instance lower bound, not only a worst-case statement for D,H. The more precise spectral profile S is within polylogarithmic factors of P.
3. **Succinct certificate.** An integer E satisfying E <= P <= 16 E can be computed in polynomial bit time from the explicit graph and binary vertex weights without enumerating paths. This is a certificate for the exponent, not a constant-factor approximation of finite circuit size.
4. **Connected hourglass family.** For a chain of h vertices and h^a sources and sinks on each side (a >= 1), the exact dimension exponent is 1 + max(0,2-a)^2/(8a). It drops to one at a=2, despite a polynomially long path.

## Contents

- `paper.tex`, `paper.pdf`: complete proof, comparison with the predecessor, assumptions, applications, limitations and further research questions.
- `profile.py`: deterministic compact certificate calculator; uses exact integers and fractions only.
- `example.json`, `example_profile.json`: example input and actual output of the calculator.
- `verify.py`, `verification.json`: independently enumerate the formal multiplication monomials; check the compiler, depth-group separation, mask recovery over four prime fields, and the compact profile against path enumeration. The recorded run covers 77 quivers, 417 blocks, 134 groups, 12,616 decoded coordinates, 154 compact profile checks and 14,816 masked evaluations.
- `SOURCES.md`: exact source locations and inspected blob identifiers.
- `proof_audit.md`: check of proof obligations and limits.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduce

Python 3.10+ and a standard pdfLaTeX installation with AMS packages, Latin Modern, microtype, booktabs, geometry, xcolor and hyperref suffice. No third-party Python libraries or network access are required.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 profile.py example.json --shapes
make pdf
```

The verification code uses naive multiplication and finite regression cases. It does not implement or validate the accepted fast matrix multiplication backend, prove the upstream exact exponent, or benchmark the asymptotic runtime. The mathematical proof is in the manuscript, not a Lean formalization. The numerical classification is conditional on the catalogued claims, as stipulated. The rank restriction itself is unconditional. A targeted catalog and literature screen is not a worldwide novelty certification. No repository files were modified.
