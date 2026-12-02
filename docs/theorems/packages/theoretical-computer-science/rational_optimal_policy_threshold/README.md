# The four-stage threshold for rational optimal policies

Research note dated 2026-12-01.

## Results and scope

* Unconditional: the rational global minimizers of a rational polynomial of degree at most three on a compact rational polytope have an effective finite rational-polytope representation on rational points. This decides exact rational optimum existence for stationary randomized finite-horizon POMDPs with at most three decisions.
* Unconditional reduction: a rational quadratic system is solvable if and only if a constructed one-observation, four-decision-stage POMDP has a rational globally optimal stationary randomized policy. Its real optimum is 1/2, all real optima are fully mixed near uniform, terminal success probabilities are dyadic near 1/2, and exact algebraic optimality certificates exist over every completion of Q.
* Conditional: accepting the catalogued Hilbert-tenth-over-Q arithmetic premise, the four-stage problem has Turing degree 0'. No computable denominator bound exists, despite efficient rational approximation for this constructed family. The paper also proves a four-player versus three-player threshold for symmetric global welfare, distinct from symmetric Nash equilibrium existence.

The decision class uses a single fixed probability distribution per observation, fresh independent draws, and no time or history input. The arithmetic premise is not independently verified here. The proof is human-readable, not Lean-certified, and publication priority is not established. See paper sections 6–7 for comparisons and research questions.

## Files and reproduction

- `paper.tex` / `paper.pdf`: complete eight-page proof.
- `compile_policy.py`: exact standard-library Python compiler and regression checks.
- `examples/soluble.json`: x-2=0, with an exact rational optimal policy and three algebraic certificates.
- `examples/insoluble.json`: x^2+1=0, with three algebraic optimality certificates but no rational optimizer, by the theorem.
- `verification.txt`: actual successful regression output.
- `sources.tsv`: source provenance and blob identifiers when obtained.
- `SHA256SUMS`: integrity manifest, excluding itself.

```sh
python3 compile_policy.py --out examples
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

The PDF is built with common TeX Live math and font packages. The compiler also accepts `--input input.json --out output`, where input JSON has the form `{"n":1,"quadratics":[[[1,[0,0]],[1,[]]]],"epsilon":"1/10","eta":"1/4"}`. Each polynomial is a list of [integer coefficient, monomial index list] pairs; an empty monomial denotes the constant term. Output lists exact terminal probabilities as fractions and policy coordinates as pairs (a,b) representing a+b sqrt(k). A missing terminal probability defaults to 1/2. Action indices are zero-based; terminal action multisets are sorted four-tuples. The certificates use exact arithmetic, with no floating-point tolerances.

Regression checks are finite checks of the compiler's identities and supplied witnesses; they do not constitute a formal proof or certify the external arithmetic theorem. The first attempt at generating the rational example used an unnecessarily large four-square denominator and was stopped; the implementation was corrected to use the common coordinate denominator, and the recorded final run completed successfully.
