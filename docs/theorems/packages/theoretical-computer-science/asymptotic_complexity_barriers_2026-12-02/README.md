# Two Barriers in Asymptotic Complexity

Research prepared with AI assistance, December 2, 2026.

## Read first

`research_report.pdf` combines a short overview and two complete mathematical
papers. Each paper is also available separately, with its LaTeX source.

The specified ProveIt claims are accepted as premises, as requested. The new
deductions are proved in the manuscripts. They have received independent AI
proof review and finite exact computational checks, but have not been
formalized in a proof assistant or externally peer reviewed. A targeted
literature search does not certify worldwide priority.

## Main results

**Exact counting and fixed-error exponent hardness.** From an explicitly listed
ternary matrix A with k rows and m columns, the group paper constructs an
exponent-three group Gamma(A) of order 3^(8m+k). Assuming the accepted
semisimple rank formula at matrix multiplication exponent 9/4, its complex
group-algebra asymptotic rank is exactly

    R(A) = 3^(8m) * sum_{lambda in F_3^k} 3^weight(lambda A).

This integer-valued function is #P-complete under polynomial-time Turing
reductions. A single rank query recovers every coefficient of a ternary code's
Hamming weight polynomial. Even approximation of the optimal arithmetic
exponent for convolution on direct powers within absolute error 1/2000 is
NP-hard. Rank approximation within the two-sided factor |Gamma|^(1/2000) is
also NP-hard. The input is a succinct matrix or group presentation; no claim
is made about hardness relative to an expanded group table or tensor.

**Exact convex reachability and local projection depth.** In a polytope, allow
arbitrary parallel branching, free convex mixtures of generated points, and
arbitrary moves within a face of dimension at most s containing the current
point. At local depth t, the reachable set is exactly the convex hull of the
radius-t ball in the s-face graph. This identity is unconditional. Applied to
the catalog's objective-gap diameter theorem, it gives superpolynomial local
depth for relative progress in rational quadratic minimization with identity
Hessian, including after normalization to projection of the origin onto a
polytope inside the unit ball. This is a lower bound for the specified
geometric update model, measured in facet count, not an unrestricted
optimization or total input bit-complexity lower bound.

## Contents

| File | Purpose |
|---|---|
| `research_report.pdf` | Combined overview and both papers, with document bookmarks |
| `overview.tex`, `overview.pdf` | Main conclusions, dependencies, and limits |
| `group_rank.tex`, `group_rank.pdf` | Complete algebraic construction and complexity reductions |
| `convex_mixing.tex`, `convex_mixing.pdf` | Complete reachable-set and projection-depth proofs |
| `verify_group_rank.py` | Exact finite algebraic and combinatorial checks; Python standard library only |
| `group_checks.json` | Recorded successful validation results, examples, and constants |
| `source_manifest.json` | Pinned source URLs, original Git blob hashes, SHA-256 hashes, and literature references |
| `fetch_sources.py` | Optional download and hash verification of the catalog files used or surveyed |
| `PROOF_REVIEW.md` | Proof obligations, review findings, and precise boundaries of the claims |
| `build.py` | Recompile all three documents, run finite checks, and combine PDFs |
| `scripts/build_tex_local.py` | Optional local TeX fallback for an installation with missing file indexes/formats |
| `CHECKSUMS.sha256` | Checksums of the delivered files other than the checksum manifest itself |

## Accepted inputs and provenance

The pinned ProveIt commit is
`76960aedf99f02be123c9bac65517c32c6090e1a`:

<https://github.com/VladimirReshetnikov/ProveIt/tree/76960aedf99f02be123c9bac65517c32c6090e1a/docs/theorems>

The main index reports 237 research packages and 1,753 theorem, proposition,
and corollary statements. The web subdirectory was also inspected. The actual
dependencies are narrower than the surveyed collection:

1. The package `asymptotic_sum_formula` gives the semisimple/group-algebra
   asymptotic-rank law. Web entry 379.6 gives the square exponent 9/4.
2. Web entry 380.2 gives the objective-gap face-diameter family. This is the
   only imported premise needed for the convex paper's asymptotic lower bound.
3. Web entry 380.1 gives strongly polynomial convex quadratic programming. It
   is used only to compare unrestricted optimization with restricted local
   motion, and is not needed for that lower bound.

Classical external inputs are separately cited in the papers: counting graph
three-colorings and the Austrin–O'Donnell–Tan–Wright gap-coloring theorem.
The finite group-algebra decomposition and all reductions are proved in the
group paper. The papers include references to the relevant earlier group
counting and active-set work; these results are not claimed as new.

`source_manifest.json` records hashes of the original catalog files. Source
contents are not copied into this archive. For optional retrieval over the
network:

```bash
python3 fetch_sources.py
```

This writes `sources/` and verifies both Git blob SHA-1 and SHA-256 for every
download. It downloads only fixed, public GitHub paths recorded in the
manifest; it does not update a repository or execute downloaded code.

## Reproduce the checks

Python 3.10 or newer is sufficient; no third-party Python package is needed:

```bash
python3 verify_group_rank.py --output group_checks.json
```

The script uses exact integers, rational numbers, and arithmetic modulo three.
It checks all 1,099 simple graphs on one through five labeled vertices, 1,094
nonempty-graph digit recoveries and approximation gaps, finite matrix and group
identities, and weighted rounding. It does not numerically estimate asymptotic
tensor rank or validate the accepted matrix multiplication theorem.

## Rebuild the PDFs

Requirements: Python 3.10+, `pypdf`, and a LaTeX installation with `pdflatex`,
Latin Modern, AMS packages, `mathtools`, `booktabs`, `enumitem`, `microtype`,
`geometry`, `xcolor`, and `hyperref`.

```bash
python3 build.py
```

The build compiles each source twice, checks references, reruns the finite
verification, and merges the documents with bookmarks. Temporary TeX outputs
are kept outside the deliverable directory and removed on successful exit.
The resulting PDF bytes may differ across TeX versions and build dates.

The supplied execution environment has installed TeX files but incomplete
file indexes and no prebuilt pdflatex format. In such an environment, use:

```bash
python3 build.py --local-tex
```

That fallback searches the installed `/usr/share/texmf` and
`/usr/share/texlive/texmf-dist` trees directly and creates only temporary local
format and font-map files. It does not install software or change system
configuration. On a normal TeX installation, use the default command.

Each `.tex` file is also an independent article and can be compiled directly
with `pdflatex` twice. The combined report is assembled from those PDFs by
`build.py`; it contains no additional mathematical text absent from the
LaTeX sources.

## Interpreting the conclusions

The strongest complexity conclusion concerns determining an optimal
asymptotic arithmetic exponent from a compact algebraic description. It is
conditional on the explicitly accepted rank premise. NP-hardness and
#P-completeness do not assert P != NP or FP != #P.

The optimization result controls relative gap improvement and geometric
depth. Identity Hessian controls the objective, not the conditioning of the
constraints. No coefficient-size bound is imported for the polytope family,
so a superpolynomial lower bound in total input bit length is not inferred.
Global linear optimization and global projection can produce remote feasible
points and fall outside the local update model.
