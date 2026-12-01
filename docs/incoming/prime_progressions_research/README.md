# Prime progressions whose common difference generates every residue group

**Research note — November 30, 2026**

The complete mathematical argument is in [paper.pdf](paper.pdf), with editable LaTeX in [paper.tex](paper.tex). This package derives two linked results from the named repository theorems, accepting those source claims as correct as requested.

## Main results

### Many short prime progressions with a common primitive-root step

For every fixed integer $k\ge 2$, there are positive constants $\eta_k,C_k,A_k,x_k$ such that every real $x\ge x_k$ admits at least

$$
\eta_k\frac{x}{(\log x)^2}
$$

arithmetic progressions $p_0,p_0+d,\ldots,p_0+(k-1)d$ with pairwise disjoint sets of terms, for which:

- Every term is a prime in $(x,2x)$ congruent to $3\pmod 8$.
- The positive common difference $d$ is a primitive root modulo every term: $\operatorname{ord}_{p_i}(d)=p_i-1$.
- Each progression has diameter at most $\exp(C_k(\log\log x)^{A_k})=x^{o(1)}$.
- For each pair of different terms, one is a primitive root modulo the other, and the reverse multiplicative order is half the group order. Precisely,

$$
\left(\frac{\operatorname{ord}_{p_i}(p_j)}{p_i-1},
      \frac{\operatorname{ord}_{p_j}(p_i)}{p_j-1}\right)
\in\left\{(1,\tfrac12),(\tfrac12,1)\right\}.
$$

The progression length is fixed before $x$ tends to infinity; the constants and onset may depend on that length.

### One set of primes for an entire growing rational family

Write

$$
L=\log x,\qquad Y=\exp(L^{1/10}),\qquad
H=\left\lfloor\sqrt{Y/L}\right\rfloor,\qquad
B=\left\lfloor Y/L\right\rfloor.
$$

There are absolute constants $c>0$ and $x_0$ such that, for each real $x\ge x_0$, at least $c x/L^2$ primes $p\in(x,2x)$, all $3\pmod8$, satisfy the following simultaneously. Put $m=(p-1)/2$. Every nontrivial positive rational with reduced numerator and denominator at most $H$ has order $m$ when it is a quadratic residue modulo $p$, and order $2m$ otherwise. The same law holds for its negative, and for every integer $a$ with $2\le |a|\le B$. The rationals $1$ and $-1$ are excluded and retain their usual orders.

Consequently, for every integer exponent $j$, the map $a\mapsto a^j$ on $\{1,\ldots,H\}$ has an exact classification:

| Exponent class | Resulting map modulo $p$ |
|---|---|
| $m\nmid j$ | Injective |
| $j\equiv m\pmod{2m}$ | The quadratic-character map |
| $j\equiv0\pmod{2m}$ | The constant map with value $1$ |

In particular, when $H\ge4$, the first positive exponent producing any collision is exactly $(p-1)/2$.

## Assumptions, contribution, and status

The main proof uses **OpenAI R029**, *Primitive roots for every admissible integer base*, and **OpenAI R159**, *Quasipolynomial Bounds for Arithmetic Progressions*, at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The exact source paths, theorem labels, statements, and quantifiers are recorded in [sources/source_manifest.json](sources/source_manifest.json).

The accepted inputs are a fixed congruence class containing many primes with controlled factors of $p-1$, a common Hecke zero-free half-plane, a field-uniform smoothed prime-ideal estimate, and the quantitative progression theorem. R159 is needed for the progression result; the growing-family order theorem uses R029 alone. All three repositories named in the request were inspected. Anthropic's `formal-math` and AxiomMath's `erh-totally-real` are recorded as research context and are not premises of this argument.

The additional work tracks degree and discriminant uniformly for a moving family of rational Kummer extensions, removes all odd index obstructions for the whole family at once, and extracts short progressions whose step has the required quadratic character. Applying the source's fixed-base estimate with an unspecified base-dependent constant would not establish the growing-family theorem.

These are **proposed research extensions**. The manuscript contains the proof and a targeted comparison with related literature; priority and an external assessment of significance remain provisional. The package does not claim to solve an additional named open problem, or that its height and prime-count bounds are optimal. It contains a human-readable deduction from the accepted source claims, **not a completed Lean formalization**. [formalization_plan.md](formalization_plan.md) specifies the proposed finite lemmas and analytic interfaces for future formal work.

## Contents

| File | Purpose |
|---|---|
| `paper.tex` | Complete proof, exact inputs, corollaries, comparisons, and references |
| `paper.pdf` | Compiled manuscript |
| `build.py` | Portable certificate and PDF build helper |
| `code/verify_examples.py` | Deterministic exact finite arithmetic verification and example regeneration |
| `data/verification_results.json` | Full factorizations, residues, exact orders, and order-minimality witnesses |
| `data/verification_summary.txt` | Readable summary of the finite verification |
| `sources/source_manifest.json` | Pinned repository revisions and source metadata |
| `formalization_plan.md` | Specification for future Lean work; no compiled Lean proof |

## Rebuild and reproduce

Requirements are **Python 3.8 or newer** and a standard LaTeX installation providing **`pdflatex`**. The Python code uses only the standard library. The manuscript uses `fontenc`, `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `microtype`, `booktabs`, `enumitem`, `xcolor`, and `hyperref`. These are standard TeX Live/MiKTeX packages. No BibTeX invocation or external data download is required.

From the archive root, run:

```bash
python3 build.py
```

This verifies the recorded finite examples, regenerates their JSON and text certificates under `data/`, and runs `pdflatex` three times to resolve cross-references and links. The helper can also be invoked by its path from another working directory. It reports a missing `pdflatex` executable or a failed command as an error.

For either stage separately:

```bash
python3 build.py --verify-only
python3 build.py --pdf-only
```

To reproduce the deterministic searches that selected the examples as well, use `python3 build.py --search` or `python3 build.py --verify-only --search`.

Equivalent direct commands are:

```bash
python3 code/verify_examples.py
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
```

The standalone verifier also accepts `--search` to regenerate the examples before checking them. Its optional `--full-check-all` flag performs the much larger exhaustive exponent loops; that flag is unnecessary for the exact order certificates and is not used by the build helper. The certificate JSON and text are deterministic. PDF bytes may vary between TeX versions or builds because of PDF metadata.

## What the finite certificates establish

The supplied bounded-ratio examples are:

| Height | Prime | Factorization of $p-1$ |
|---:|---:|---|
| 5 | 3,539 | $2\cdot29\cdot61$ |
| 10 | 36,563 | $2\cdot101\cdot181$ |
| 20 | 433,883 | $2\cdot401\cdot541$ |
| 50 | 16,034,219 | $2\cdot2503\cdot3203$ |
| 10 | 5,488,139 | $2\cdot101^2\cdot269$ |

Every listed reduced positive ratio and its negative is checked by exact integer arithmetic. The last row explicitly allows a repeated odd prime factor. Across the five rows there are 1,942 distinct positive-ratio certificates. The first three rows additionally check all 473,982 exponent classes by direct iteration; the remaining all-exponent conclusions follow from their exact order certificates.

The separate progression

$$
27779,\quad27803,\quad27827,\quad27851
$$

has common difference $24$, which is verified to be a primitive root modulo each term. All twelve ordered mutual prime orders satisfy the full/half-order law. No bounded-ratio interval claim is made for this progression.

These are finite arithmetic illustrations. Their heights are chosen for practical verification, not by substituting their primes into the asymptotic formula for $H(x)$. They do not establish the analytic estimates, the prime-count lower bound, or a numerical onset for “sufficiently large.” Those conclusions rest on the manuscript's proof from the explicitly accepted inputs.
