# Stark's class number conjecture for CM fields from a zero-free half-plane

Contents of this archive:

| File | What it is |
|---|---|
| `main.pdf` | the paper (15 pages) |
| `main.tex`, `numbers.tex`, `tables.tex` | LaTeX source; the last two are generated from the certified results |
| `code/certify.py` | certification of all constants in ball arithmetic (Arb via python-flint) |
| `code/certify_all.py` | certifies every stored data set; `certify_all.log` is the run the paper's numbers come from |
| `code/design.py`, `code/build_all.py` | floating-point linear programming that proposes parameter sets (no role in the proofs) |
| `code/validate_ladder.py` | direct certification of the construction of Section 6 for three values of θ₀ |
| `code/negative_controls.py` | shows that slightly corrupted parameter sets are rejected |
| `code/sanity_checks.py` | floating-point checks of the formulas against known class numbers of cyclotomic fields |
| `code/gen_tex.py` | writes `numbers.tex` and `tables.tex` |
| `code/results_rh.json`, `results_qrh.json`, `results_uni128.json` | all parameter sets with their certified constants |
| `code/*.log` | output of the runs |

## What is proved

Let K be a CM field of degree 2n with maximal real subfield k, and let Z_K(θ) be the statement that
ζ_K and ζ_k have no zeros with Re s > θ.

1. **Any zero-free half-plane suffices (Theorem 1.1).** If Z_K(θ₀) holds for some 255/256 ≤ θ₀ < 1, then
   log h⁻_K ≥ log(Q_K w_K) + 0.008 log d_K + 0.1067 n − 51.52 − 0.0359/(1 − θ₀).
   Hence Stark's conjecture (finitely many CM fields with given class number), with explicit bounds.
2. **θ₀ = 31/32 (Theorem 1.3).** log h⁻_K ≥ log(Q_K w_K) + 0.14704 n − 14.1867; so h⁻_K > 1 for n ≥ 92.
   Every CM field of relative class number one has degree ≤ 182; discriminant bounds per degree in Table 1.
3. **Riemann hypothesis for ζ_K, ζ_k (Theorem 1.5).** log h⁻_K ≥ log(Q_K w_K) + 0.26422 n − 11.9278;
   relative class number one forces degree ≤ 84; discriminant bounds per degree in Table 2.
4. **Asymptotics under RH (Theorem 1.7).** (h⁻_K)^{1/n} ≥ √(2/π)·e^{π/4+γ/2} − o(1) = 2.3355… uniformly as n → ∞.

## What it depends on

The theorems are implications from Z_K(θ). The hypotheses are supplied by two Lean developments, which
were **not rebuilt here**; their published statements are used:

* `AxiomMath/DedekindZetaZeroFree` (a dependency of `AxiomMath/erh-totally-real`): ζ_F has no zeros with
  Re s > 31/32 for every number field F; stated to use only Lean's standard axioms.
  (Version 1 of the accompanying preprint states 1 − 1/6000 instead; Theorem 1.1 covers every θ₀ < 1.)
* `AxiomMath/erh-totally-real`: the Riemann hypothesis for ζ_F, F totally real or CM, conditional on
  three literature theorems entered as axioms (Yuan–Zhang, Dasgupta–Kakde, Dasgupta–Kakde–Silliman–Wang).

That GRH implies Stark's conjecture is due to Odlyzko (1975). New here: the reduction to an arbitrary
zero-free half-plane, the single master inequality with certified constants, the degree bounds for
arbitrary (not necessarily normal) CM fields, and the asymptotic constant.

## Status

Not refereed; written by an AI model in one session. The proofs are ordinary mathematical proofs, not
formalized. The numerical constants are certified with ball arithmetic, but the scripts themselves are
not formally verified.

## Reproducing the numbers

```
pip install python-flint numpy scipy sympy mpmath
cd code
python3 certify_all.py -v        # ~3 min: certifies all 143 data sets, rewrites results_*.json
python3 validate_ladder.py       # ~2 min
python3 negative_controls.py
python3 sanity_checks.py
python3 gen_tex.py && cd .. && latexmk -pdf main.tex
```

`build_all.py rh|qrh|uni128` reruns the design step (linear programming, then certification); it takes
about 5–10 minutes per tier. The `build_*.log` files are from the design runs; the authoritative
certified values are those of `certify_all.log`.
