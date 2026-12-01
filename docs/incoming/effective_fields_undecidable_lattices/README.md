# Effective fields with undecidable intermediate-field lattice realization

Research note, 1 December 2026.

## Result

Assume the finite subgroup-interval undecidability and quantitative bounded-solution argument of OpenAI/math, family 206. The note constructs fixed recursive totally real algebraic fields `Q ⊂ K ⊂ Ω ⊂ Qbar` with decidable polynomial factorization, finite local degrees, and effective Northcott property. Every finite group occurs as a Galois group over K within Ω, even with any specified finite set of rational primes completely split. Every given finite extension has an effectively computable intermediate-field lattice, but the unbounded lattice-realization problem has Turing degree 0'. Minimal degree and bounded-height witness envelopes are noncomputable; the minimum-degree envelope is Turing equivalent to the halting problem. A finite-number-field version gives halting-hard discriminant bounds even under the stipulated totally real ERH theorem of AxiomMath.

## Files

- `paper.tex`, `paper.pdf`: complete proof, source and compiled PDF.
- `construct_stage.py`: deterministic CRT construction and exact verification of the symmetric-extension lemma, using SymPy.
- `sample_certificates.json`: four illustrative polynomial certificates (chosen finite sample, not a prefix of the exhaustive field enumeration). The modest sample primes are not required to satisfy the giant Northcott prime-size bound; the theorem's algorithm adds that bound.
- `verification.log`: output of generation and separate replay of the serialized certificates.
- `sources.md`: repository provenance and dependency/novelty limitations.

## Reproduce

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
python -m pip install sympy
python construct_stage.py --output sample_certificates.json
python construct_stage.py --verify sample_certificates.json
```

The finite examples were executed using SymPy 1.14.0. The paper describes a fully effective infinite construction; the finite verification script does not implement the algebraic-closure and fixed-field operations of the entire tower, nor does it verify the imported results. No Lean proof is claimed. No GitHub files were changed.

## Assumptions and status

- The source interval theorem is used as assumed correct, as requested. The stronger Turing-completeness statement additionally uses the precise bounded-solution implication of the source's proof of the subgroup-interval corollary, stated explicitly as input (T) in the paper. The algebraic tower construction itself is independent of this input.
- The analytic ERH corollary uses AxiomMath's stated totally real zero-free results, which in that repository depend on three cited external axioms. The arithmetic undecidability and height results do not use ERH.
- This is a derived candidate research result. A limited literature search found related classical constructions, not the combined theorem. Priority, originality, and independent correctness of the source proofs are not established here.
