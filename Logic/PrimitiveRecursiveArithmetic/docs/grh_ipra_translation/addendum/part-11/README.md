# Dirichlet GRH in intuitionistic primitive recursive arithmetic

**Translation Addendum XI · 30 November 2026**

Read **report.pdf** for the results and proofs. Its final section gives the current endpoint, the remaining quantifiers, and a ledger keyed to the repository's obligations. The source is **report.tex** with six included TeX files. All results refer to [ProveIt revision c1fcbc2065fd8d0efd922218dfa88ef6eda1459a](https://github.com/VladimirReshetnikov/ProveIt/tree/c1fcbc2065fd8d0efd922218dfa88ef6eda1459a).

The final native declaration derives `Prf PRAAx [] RiemannIPRA.GRH` from three open proof inputs. The archive supplies a checked reduction of the factor-degree budget to one exponent per pair of inputs, a uniform bounded-induction proof on paper for this algebraic input, several closed arithmetic lemmas, mathematical proofs for the degree profile and the terminal determinant tests, and exact finite analytic calculations. An unconditional derivation of the full iPRA sentence remains open.

## Read or replay each result

| Directory | Contents |
| --- | --- |
| `manuscript/` | Definition of the literal integer target, source-to-target assembly and obligation ledger. |
| `spectrum/` | Two Lean modules for the maximum layer, gcd projection and an all-exponents ground instance. Generic prime-polynomial prefix certificates, orbit calculations and pairwise short Bézout certificates with transcripts. |
| `kernel/` | Marked-factor transfer, preservation through a prefix, exact degree accounting and the native three-input endpoint. Includes a prime and a composite example, the combined Lean verifier, and its full transcript. |
| `obligations/` | Analytic precision bounds, integer-polynomial Sturm/Rouché calculations through height 32, character evaluator, an object proof of the local sign rule and the full finite transcript. |
| `bridge/` | Number-field height argument, integral value-row computation, sufficient rank and cost conditions, a local numeric proof in iPRA, and two finite determinant experiments. |
| `evidence/` | Source paths and Git blob IDs, upstream license and combined finite replay transcript. |

### Exact finite calculations

From the extracted directory run the following with Python 3.10 or newer. Only the Python standard library is required. Leave Python assertions enabled. The full boundary replay computes the rational polynomial models afresh.

```sh
python3 -B verify.py
```

The verifier checks all seven complete transcripts. The generic polynomial replay exhausts 127 binary monics through degree six and 121 ternary monics through degree four. Including three repeated-factor instances, it checks 23,286 scan positions, 449 accepted updates and 233 local Bézout identities. For a fast sample of the boundary calculation, run `python3 -B obligations/sturm_boxes.py --quick`. The report derives the analytic conclusions from the checked polynomial data and the stated approximation estimates. The replay covers 13 character tables, 32 positive unit-height bands, and two horizontal ranges.

### Lean object derivations

Use Git, Lean 4.32.0, Lake, and a checkout of the pinned ProveIt root with its locked Lake packages. If the packages are already populated at the locked commits, use that checkout directly. With a new checkout, initialize these packages and fetch the mathlib cache as follows on a system with network access and elan installed.

```sh
git clone https://github.com/VladimirReshetnikov/ProveIt.git /path/to/ProveIt
git -C /path/to/ProveIt checkout --detach c1fcbc2065fd8d0efd922218dfa88ef6eda1459a
(cd /path/to/ProveIt && lake exe cache get)
python3 -B kernel/verify_lean.py /path/to/ProveIt
```

An explicit Lake executable may be passed with `--lake /path/to/lake`. The verifier checks the revision, the relevant tracked sources, toolchain version and dependency revisions. It builds the requisite arithmetic project modules, recompiles 45 supplemental imports in a temporary directory, checks the seven delivered modules and inspects the host axioms of 21 declarations. The recorded run is in `kernel/lean-replay.txt`. It also prints the final endpoint types with all three proof arguments visible. The separate GRH analytic project uses a different toolchain. The report cites that project's source declarations and describes where their content is needed in the weak theory.

### Paper and provenance

Run pdfLaTeX three times from the extracted directory to update cross-references and the contents page. Use a TeX distribution with the packages listed at the top of `report.tex`.

```sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
```

`evidence/source-blobs.tsv` records 61 selected sources with their exact Git object IDs. For any listed repository path, the expected blob ID is the result of `git -C /path/to/ProveIt rev-parse HEAD:<repository_path>` at the pin. To check the delivered bytes on extraction, before rebuilding the PDF, run `sha256sum -c SHA256SUMS`. The manifest covers all distributed files except itself. The analyzed repository and its Lean dependencies are obtained separately through the pinned project.

