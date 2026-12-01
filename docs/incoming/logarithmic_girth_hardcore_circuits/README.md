# Arithmetic hardness with fast numerical evaluation on logarithmic-girth cubic bipartite graphs

Research note, 30 November 2026.

## Contents

- `paper.tex` / `paper.pdf`: complete mathematical argument. The quantitative lower bounds and sparse #SAT algorithms are taken as imported hypotheses, as requested. The integral transfer, high-girth construction and approximation proofs are independent derivations.
- `construction.py`: deterministic graph/projection generator, finite tests, signed rational-to-3-CNF reduction, and exact-rational truncation approximation.
- `verification.txt`: actual output from `python -u construction.py --test`.
- `example_n2.json` / `example_n2_metadata.json`: generated explicit 50,560-vertex example. Graph vertices are 0-based integers; the JSON `projection` object maps stringified vertex indices to scalar constants or marked Hamiltonian variables such as `x_0_1`. Each edge is a pair of indices. The JSON example is a structural example, not a demonstration of an asymptotic circuit bound at n=2.
- `source_provenance.md`: inspected repository paths, file hashes, and dependency status.
- `requirements.txt`: graph library used by the generator.

## Reproduce

```sh
python -m pip install -r requirements.txt
python -u construction.py --test
python construction.py --n 2 --output example_n2.json
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

Python 3.10 or later is recommended. Tests use the small Heawood completion and verify the graph construction on n=2 and n=3, plus bounded tests of the algebraic gadgets and verifier. The large modular group branch is mathematically explicit but impractically large; it was not executed. Do not attempt large indices expecting a practical generator. The code does not implement or certify the imported subexponential #SAT algorithms or circuit lower bounds. No Lean formalization of the new theorem is claimed.

The graph construction is independent of the source complexity hypotheses. The VNP completeness consequence uses the classical completeness of directed Hamiltonian cycle. The strongest arithmetic lower bound uses OpenAI's November 24 manuscript claim, whose precise quantitative border result is not currently formalized in its Lean scope. Anthropic's formal statements give a weaker quantitative fallback. The sharp sparse time plus polynomial space is a manuscript-level counting bound; the formalized polynomial-space bound incurs a logarithmic loss. No result from AxiomMath's ERH proof is used. Priority for the combined high-girth theorem has not been established by a comprehensive literature search.
