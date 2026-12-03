# Hardness at the boundary of planar hard-core models

Research note, December 2, 2026. All claimed results in the cited ProveIt catalog are taken as hypotheses, per the request.

## Results

* Explicit connected simple planar bipartite subcubic graphs, all variable weights cofacial and all nonvariable weights exactly 1. Assuming OpenAI 379.3, the boundary independence polynomial has truncated complex Zariski border size exp(Omega((log N)^2/(log log N)^2)). Every fixed girth exponent beta < 1/2 is attainable; a logarithmic-girth construction has order O(n^8 log^3 n) in the original permanent order n.
* Independent weaker quantitative fallback using Anthropic AF-V01/AF-V02: exp(Omega((log N)^(4/3))) exact and Laurent-border size, over characteristic zero.
* A single-component variant with fixed positive palette {1,t}, for any transcendental t in [1/2,1], achieves girth Omega(N^beta) for every fixed beta < 1, with the same asymptotic form of the lower bound.
* Deterministic fully polynomial relative approximation on rational positive activities in [1/2,1], with an elementary explicit contraction proof. Exact rational straight-line programs (including divisions) still satisfy the first lower bound.

These are conditional transfers of the assumed source results, not independent proofs of VP vs VNP or lower bounds for arbitrary bit algorithms. Novelty is the combined boundary-only, unit-fixed-weight, polynomial-girth restriction; priority has not been established by comprehensive literature search.

## Files

- `paper.tex`, `paper.pdf`: complete proof, figures, sources, limitations, further questions.
- `verify.py`: deterministic signed graph compiler, positive-tree compiler, connected union, exact local and small-instance checks. Uses NetworkX for embedding and graph validation.
- `verification.txt`: actual passing default verification run.
- `integration_run.txt`: completed additional signed n=1, n=2 checks and n=1 decoration check, followed by explicit timeout note for the next test. Not a completed full integration run.
- `source_notes.md`: inspected GitHub sources and prior-work context.
- `requirements.txt`, `Makefile`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

```sh
python -m pip install -r requirements.txt
python -u verify.py --test
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

Optional `python -u verify.py --test --integration` additionally evaluates the n=1 signed compiler and its positive decoration. The actual extra integration run recorded in `integration_run.txt` also completed the n=2 signed compiler check before timing out in its positive-decoration phase. It used the earlier test loop containing both n=1 and n=2. The default test is intentionally kept small.

```sh
python verify.py --mode base --n 1 --stretch 4 --output signed.json
python verify.py --mode sample --n 1 --stretch 4 --index 0 --output positive.json
python verify.py --mode full --n 1 --stretch 4 --limit 2000000 --output full.json
```

The last command is an illustration of the interface, not a promise that the size guard will permit this instance; the full construction is large even for n=1. The code aborts safely when its upper estimate exceeds `--limit`. A full permanent-indexed positive union was not materialized; the union and interpolation were tested on a small signed base. The output schema uses `weights` (integer or variable label), `boundary` (variable vertex IDs), and `edges`. `--stretch` must be 4 modulo 6. Omit it for the logarithmic-girth choice. For polynomial girth, choose a fixed exponent a as in the paper and the next integer L = 4 mod 6 at least n^a.

The finite tests verify identities and small constructions, not the asymptotic theorem or the imported claims. No Lean formalization or GitHub repository modification is claimed.
