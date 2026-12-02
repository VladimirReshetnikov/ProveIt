# Undecidable rational symmetric equilibria in four-player team games

Research note, December 1, 2026. Start with `paper.pdf` (complete human-readable proof), and `paper.tex` (complete source).

## Results

An explicit polynomial-size compiler from integer quadratic feasibility produces a four-player game in which every player receives the same payoff and all players are interchangeable. All symmetric Nash equilibria are fully mixed and arbitrarily close to uniform, an explicit real algebraic symmetric equilibrium is always supplied, and rational symmetric equilibria are exactly the rational global maximizers of a quartic diagonal payoff. Their existence is equivalent to rational feasibility of the source equations. The compiler works with arbitrary source coefficient heights and no source witness bound.

Accepting OpenAI family 004 in the repository's `web` catalog, the promised rational symmetric equilibrium decision problem is undecidable, of Turing degree 0' using its degree refinement. It admits no computable denominator bound. The construction also preserves arbitrary bounded Diophantine coordinate projections and their closures. Combining that result with the existing octic package's fractal rational-locus theorem (and its integer-definability premise) produces one finite game with a rational symmetric equilibrium closure having continuum-many connected components and a halting-complete coordinate supremum.

The new proof is the quartic rank-zero elliptic gate and quantitative radial exclusion of all boundary equilibria. The arithmetic gate and compact encoding are adapted from the existing octic package. Earlier results of Datta, Berthelsen–Hansen, and Tewolde et al. are discussed in the paper. In particular, bounded-rational-feasibility hardness for general/symmetric multiplayer games is already known; the claim here is the substantially more restricted common-payoff construction and its geometric consequences. Historical priority is not established.

## Contents

- `paper.tex`, `paper.pdf`: full theorem statements, proofs, source citations, limitations and research questions.
- `code/compiler.py`: standard-library-only exact rational compiler from quadratic lists; optional complete tensor output, and independent polarization oracle.
- `code/verify.py`, `code/verification.json`: exact finite consistency tests and results.
- `code/{linear_yes,square_root_no,marked_yes}.json`: input examples, with corresponding `_compiled.json` outputs including an exact witness over Q(sqrt(2)). The no example is x^2=2; its lack of rational source solutions follows mathematically, not from finite enumeration.
- `code/linear_yes_tensor.json`: the complete 8,855-entry multiset-indexed payoff tensor of the twenty-action positive example. Every pure profile uses the entry indexed by the sorted tuple of its four actions.
- `source_ledger.json`: repository blobs, theorem dependencies and related-work references.
- `SHA256SUMS`: delivery integrity checks.

## Reproduce

Use Python 3.10 or later (standard library only):

```sh
python3 code/verify.py
python3 code/compiler.py code/linear_yes.json --output /tmp/game.json --tensor /tmp/tensor.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The input quadratics are lists of `[integer_coefficient, exponent_vector]` pairs. Each vector has length `nvars` and total degree at most two. Use `marker_count` to specify the first input variables to preserve; the norm-at-most-1/4 promise on their rational projection is the caller's responsibility. Rational numbers in output JSON are strings. All action indices in code/JSON are zero-based. For algebraic witnesses, `[a,b]` encodes `a+b*sqrt(2)`. The `centered_potential` entries are `[coefficient, sorted_variable_index_tuple]`; a repeated index represents a power, and the empty tuple represents a constant. The payoff normalization and centered coordinate convention are recorded in the compiler output.

The verification script checks gradient identities, the coefficient scale certificate, two separate radial cases, real algebraic witnesses by exact quadratic-field arithmetic, rational lifts, the marked decoding, and the payoff tensor/diagonal/deviation identities. The checks do not constitute a formal proof of the general theorem. No Lean formalization, independent upstream proof verification, practical decision procedure for rational feasibility, or numerical fixed-action universality bound is claimed. The fractal corollary is an existence result using the upstream Diophantine presentation; its large particular tensor is not expanded. The general compiler and three concrete smaller examples are supplied.

The conclusion concerns *symmetric* equilibria, not arbitrary equilibria: all finite common-payoff games have a pure Nash equilibrium. The problem for three-player anonymous common-payoff games with the same promises remains unaddressed here. The paper makes no claim to have settled a previously named open conjecture or established worldwide priority.
