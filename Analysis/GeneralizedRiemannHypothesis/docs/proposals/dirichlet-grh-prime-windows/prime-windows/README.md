# A small disk for the auxiliary primes in the theta-lift proof

Read **prime-windows.pdf** for the eight-page report. **prime-windows.tex** is the editable source. Run `latexmk -pdf prime-windows.tex` here with TeX Live to rebuild it. The vector figure is included. Its source is `figures/plot_sine.py` (Matplotlib and NumPy).

## Reading order

- Pages 1–3 locate the auxiliary-prime argument and replace a tall zero-free strip with one real Euler-product estimate. This first change can keep the original window proof and reuse the checked-in growth bounds.
- Pages 4–5 prove the theorem actually needed in the Lean development using a single fixed-order sine test. The current growing-modulus disk statement suffices. The test selects a prime in a prescribed logarithmic window, with no upper restriction on its starting point.
- Page 6 uses the same test to prove a stronger result. For fixed positive M divisible by 4, q=M^k with k≥2, every reduced class modulo q, U≥0 and W≥C_M(1+log q)^10, the weighted prime mass in (U,U+W) is at least W/(1024 φ(q)).
- Pages 7–8 compare with prior proposals, give the dependency change at the newer source revision, and distinguish the formal verification from the paper proof.

## Reproduce the checks

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With that Lean and Lake on PATH and the corresponding built Mathlib checkout, run

```sh
sh checks/replay_lean.sh /absolute/path/to/mathlib4
python3 checks/check_sine_window.py
```

The first command compiles the 47-line character lemma, the unconditional real-anchor upper bound with its disk specialization, and the exact finite-difference cancellation. The three transcripts in `evidence/` record the checked theorems and axioms. The second command reproduces `evidence/sine-checks.json` with Python's standard library. It verifies rational constants and representative exact Fourier moments. The signed-test integral and its use in the prime estimate are proved on paper.

For source provenance, point GRH at the directory `Analysis/GeneralizedRiemannHypothesis` in a ProveIt checkout. Generate `evidence/source-audit.json` at the earlier revision, then `evidence/final-source-audit.json` and the full digest check at the later revision.

```sh
# With GRH pointed at revision 42fef19fc350f962f2764d4f969997453437fe61
python3 checks/audit_source.py "$GRH"

# With GRH pointed at revision 6a67b12661e9ba9f9310381ded321e74752462f4
python3 checks/audit_source.py "$GRH" --revision 6a67b12661e9ba9f9310381ded321e74752462f4
python3 checks/verify_current_imports.py "$GRH/Lean/grh/src"
```

The final pin has 808 local Lean source files. Their Git blob identities are supplied in `evidence/source-blobs.json`. The manifest and verifier cover every local module. The proposal comparisons in `evidence/prior-work.tsv` cover all twelve directories present at the earlier pin, including four removed by the later one, plus historical sources for the finite Abel estimate.

The complete window theorem and its integration have not been checked end to end in Lean. The source counts in the report are gross counts of existing code. Actual net savings require a formal port and a full build.

## Status in the Lean package (28 November 2026)

The first change of pages 1–3 is integrated in `Lean/grh/src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean`, in the package's own terms. The module now proves nonvanishing and the bound for the logarithmic derivative only on the disk `|s - 1| ≤ l⁻²⁵`:

- If `χ²` is not principal, the 3-4-1 inequality is applied at the single real point `1 + 2 l⁻²⁵`. The three factors are bounded by the existing estimates for `regularL` (`norm_LSeries_char_le`, `norm_LSeries_le_mul_norm_regularL`, `norm_regularL_le_sq`), and `norm_deriv_regularL_le` carries the lower bound over the disk. The separate hypotheses of `lean/CharacterAnchor.lean` (bounds for the principal factor, the square character and the derivative on the disk) are thereby supplied by lemmas already in `LFunctionGrowth`.
- If `χ²` is principal, the hypothesis from the fixed modulus `M²` gives the lower bound directly.

The height parameter, the shifted point `re s + 2 i im s` and the case split on the distance from `1` are gone. `norm_logDeriv_entireL_le` now takes `‖s - 1‖ ≤ 1 / l ^ 25` in place of a strip and a height; its one caller in `Lib/Analytic/Primes.lean` passes the disk it already had. The statement of `eventually_norm_logDeriv_entireL_le_near_one` is unchanged. The two modules lose 29 code lines (142 to 119 and 333 to 327).

The module was not deleted, as the gross count on page 7 would suggest: the reduction to `regularL` and the continuity argument for real characters still live there. Both edited modules were elaborated with their dependencies elaborated in full; the package as a whole was not rebuilt.

Still open: the sine test of pages 4–5 for the window theorem, and the statement without an upper bound on `U`.
