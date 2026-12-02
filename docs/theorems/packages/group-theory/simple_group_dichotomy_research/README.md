# A single simple group with a sharp characteristic dichotomy

Research note prepared on November 30, 2026.

## Read first

`paper.pdf` contains the complete argument, with precise assumptions and a novelty audit. The note proves an extension and synthesis of the cited source theorems. Its mathematical conclusions are proved relative to those inputs; its worldwide priority and description as a “breakthrough” have not been independently established.

The recent all-prime input is Jaikin-Zapirain's November 2026 extension of the OpenAI construction. It is an external primary source, not a theorem silently attributed to the three repositories in the request. The final argument uses the OpenAI repository; the Anthropic and Axiom repositories were explored but are not dependencies of the selected proof.

## Principal results

1. There is one infinite simple group S of type F-infinity containing every word-hyperbolic group such that, for every field k, k[S] is directly finite if and only if it is stably finite if and only if k has characteristic zero.
2. For this same S, every finite alphabet with at least two symbols admits an injective nonsurjective cellular automaton with a cellular-automaton left inverse. The image is a proper subshift of finite type conjugate to the full shift. On every finite cyclic alphabet, the full shift also absorbs a nonzero strongly irreducible subshift of finite type whose only periodic point is zero.
3. For any group G and any field of prime characteristic p, if ab=1 but ba is not 1, and s is the sum of the two support sizes, then

   `log(p) <= 32 (s+2)(s+3)(s+10) 2^s log(s+3)`.

   All logarithms are natural. In particular, s is at least log(log(p))/log(2), up to a lower-order term of order log(log(log(p))). This theorem uses classical characteristic-zero direct finiteness and the arithmetic Nullstellensatz, independently of the recent existence inputs.
4. For a fixed finite presentation and generating set of S, the minimum radius simultaneously supporting an F_p one-sided inverse pair is a total computable function of p that tends to infinity. For every fixed radius, the exact finite set of possible primes is computable.

The constants in the numerical estimate are explicit but not claimed optimal. The qualitative transfer mechanism has established antecedents, credited in the paper.

## Files

| File | Purpose |
| --- | --- |
| `paper.pdf` | Compiled mathematical paper |
| `paper.tex` and `sections/*.tex` | Complete LaTeX source |
| `references.bib` and `paper.bbl` | Bibliography source and generated bibliography |
| `build.sh` | Rebuilds checks and PDF with a standard TeX installation or Tectonic |
| `code/verify_constructions.py` | Exact deterministic consistency checks; Python standard library only |
| `evidence/computational_checks.json` | Recorded results and precise verification scope |
| `evidence/source_ledger.json` | Pinned repository source locators, hashes, and primary external references |
| `evidence/proof_dependencies.json` | What each principal conclusion depends on |
| `evidence/novelty_audit.md` | Bounded literature search and known antecedents |
| `evidence/quantitative_prior_art.md` | More focused quantitative-support prior-art audit |
| `evidence/verification_report.json` | Compilation and PDF layout verification record |
| `MANIFEST.sha256` | Integrity hashes of the delivered files |

## Reproduce

Run from this directory:

```sh
python3 code/verify_constructions.py
./build.sh
```

The checker completes in seconds on an ordinary Python installation. It uses exact arithmetic in a bicyclic **monoid** algebra to test the universal one-sided-inverse identities, together with exact tests of the powers-of-two support arithmetic. That monoid algebra is not itself the group-algebra counterexample. The script does not construct S, decide its actual word problem, prove the imported theorems, or provide a Lean verification.

The LaTeX source uses standard packages. With a complete TeX Live installation, the manual build is:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Alternatively, a configured Tectonic installation can run `tectonic --keep-logs --keep-intermediates paper.tex`.

## What is and is not explicit

The effective sparse embedding, its word-problem algorithm, the finite-ring lifting, the shift conjugacies, and the numerical support estimate are written out. The simple ambient group is obtained through an existence theorem and is not expanded into a small list of relators. Consequently, the computability statements are mathematical statements relative to a fixed finite presentation; this archive does not offer practical witness elements for each prime.

No claim is made that the source conjecture counterexamples, the simple-overgroup theorem, or the qualitative Lefschetz transfer argument were first proved here. The candidate advance is their simultaneous realization in one simple group, together with the explicit universal support bound and its locality consequences.
