# Replay artifacts, part 11

Proof objects, checks and provenance cited in the report ([`../../report.pdf`](../../report.pdf)) as `artifacts/part-11/...`. They were produced against ProveIt revision [`c1fcbc2065fd`](https://github.com/VladimirReshetnikov/ProveIt/tree/c1fcbc2065fd8d0efd922218dfa88ef6eda1459a); pinned links in the report for this material use the same revision. Paths in this directory are relative to it, so run the replays from here. `../../verify.py --artifacts` runs this bundle together with the others.

The report's text is the merged document in `../../chapters/`; the separate report that originally accompanied these files has been folded into it.

## Read or replay each result

| Directory | Contents |
| --- | --- |
| `spectrum/` | Two Lean modules for the maximum layer, gcd projection and an all-exponents ground instance. Generic prime-polynomial prefix certificates, orbit calculations and pairwise short Bézout certificates with transcripts. |
| `kernel/` | Marked-factor transfer, preservation through a prefix, exact degree accounting and the native three-input endpoint. Includes a prime and a composite example, the combined Lean verifier, and its full transcript. |
| `obligations/` | Integer-polynomial Sturm/Rouché calculations through height 32, character evaluator, an object proof of the local sign rule and the full finite transcript. |
| `bridge/` | Value-row computation, a local numeric proof in iPRA, and two finite determinant experiments. |
| `evidence/` | Source paths and Git blob IDs, upstream license and combined finite replay transcript. |

### Exact finite calculations

Run the following from this directory with Python 3.10 or newer. Only the Python standard library is required. Leave Python assertions enabled. The full boundary replay computes the rational polynomial models afresh.

```sh
python3 -B verify.py
```

The verifier checks all seven complete transcripts. The generic polynomial replay exhausts 127 binary monics through degree six and 121 ternary monics through degree four. Including three repeated-factor instances, it checks 23,286 scan positions, 449 accepted updates and 233 local Bézout identities. For a fast sample of the boundary calculation, run `python3 -B obligations/sturm_boxes.py --quick`. The replay covers 13 character tables, 32 positive unit-height bands, and two horizontal ranges. The analytic conclusions are derived in the report from the checked polynomial data and the stated approximation estimates.

### Lean object derivations

Use Git, Lean 4.32.0, Lake, and a checkout of ProveIt at the pinned revision with its locked Lake packages. If the packages are already populated at the locked commits, use that checkout directly. With a new checkout, initialize these packages and fetch the mathlib cache as follows on a system with network access and elan installed.

```sh
git clone https://github.com/VladimirReshetnikov/ProveIt.git /path/to/ProveIt
git -C /path/to/ProveIt checkout --detach c1fcbc2065fd8d0efd922218dfa88ef6eda1459a
(cd /path/to/ProveIt && lake exe cache get)
python3 -B kernel/verify_lean.py /path/to/ProveIt
```

An explicit Lake executable may be passed with `--lake /path/to/lake`. The verifier checks the revision, the relevant tracked sources, toolchain version and dependency revisions. It builds the requisite arithmetic project modules, recompiles 45 supplemental imports in a temporary directory, checks the seven delivered modules and inspects the host axioms of 21 declarations. The recorded run is in `kernel/lean-replay.txt`. It also prints the final endpoint types with all three proof arguments visible. The separate GRH analytic project uses a different toolchain; the report cites that project's source declarations and describes where their content is needed in the weak theory.

### Provenance

`evidence/source-blobs.tsv` records 61 selected sources with their exact Git object IDs. For any listed repository path, the expected blob ID is the result of `git -C /path/to/ProveIt rev-parse HEAD:<repository_path>` at the pin. The analyzed repository and its Lean dependencies are obtained separately through the pinned project.
