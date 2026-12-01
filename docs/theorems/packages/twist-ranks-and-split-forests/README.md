# Perfect matchings as rank densities, and a sharp law for split preimage forests

Two self-contained research manuscripts, November 30, 2026. Each PDF has its complete LaTeX source alongside it.

## Perfect matchings as densities of Mordell–Weil ranks

Read `twist-ranks.pdf` for the main result. For each n there is one n-by-n array of pairwise geometrically nonisogenous elliptic curves over the rationals. For a bipartite graph on n+n labeled vertices, take one copy of the factor for an edge and two copies for a missing edge. Among positive squarefree twists coprime to the common conductor support, the density at rank n is the number of perfect matchings divided by 2^((n−1)^2). A different choice of the array recovers the same integer by rounding a normalized density over all positive squarefree parameters.

Theorem 1.1 identifies and realizes the underlying affine binary distributions of ranks. Section 6 gives the permanent identity, arithmetic circuit bounds and a nine-curve example with an absolute density computed explicitly. The density statements use the OpenAI collection's Goldfeld theorem. The full-BSD refinement uses its low-corank BSD theorem. The circuit applications use permanent lower bounds from the Anthropic and OpenAI collections. The manuscript links the precise theorem sources and distinguishes the manuscript and formalized circuit statements.

## The forest below a growing split level

Read `split-forests.pdf` for a separate theorem on iterating z²−8 modulo primes. Conditional on complete splitting at level h, put r = 2^h. The law of the ordered forest below this level approaches r independent critical binary Galton–Watson trees in total variation exactly when r is little-o of sqrt(log X), where X bounds the primes. The main theorem gives matching upper and lower estimates. Its corollary gives the joint limit of total size and maximum height. The proof takes the Axiom Math totally real Dedekind ERH as supplied, and uses Stoll's full-image criterion and the prime-ideal estimate of Grenié and Molteni.

## Reproducing the checks

The four scripts in `checks/` use Python 3.10 or later and the standard library. From this directory run

```sh
python3 checks/verify_matchings.py
python3 checks/verify_twist_triple.py
python3 checks/verify_nine_curves.py
python3 checks/verify_forests.py
```

The matching script compares rank counts with permutation counts for every labeled graph when n=2,3 and selected graphs at n=4. The triple script enumerates residue classes. The nine-curve script verifies the listed factorizations, the coprime sign law, and the exact all-positive density by integer convolution. The forest script enumerates a finite tree automorphism group, checks a random-walk tail identity, and illustrates the prime samples and transform convergence. Recorded outputs are in `checks/results.txt`. These computations verify finite identities and examples. The asymptotic assertions are proved in the manuscripts.

To rebuild the PDFs with a standard TeX Live installation, run twice for each source

```sh
pdflatex -interaction=nonstopmode -halt-on-error twist-ranks.tex
pdflatex -interaction=nonstopmode -halt-on-error twist-ranks.tex
pdflatex -interaction=nonstopmode -halt-on-error split-forests.tex
pdflatex -interaction=nonstopmode -halt-on-error split-forests.tex
```

The new proofs are mathematical manuscripts, with the repository results taken as hypotheses as requested. Independent peer review, machine verification of the new proofs, and historical priority remain open.
