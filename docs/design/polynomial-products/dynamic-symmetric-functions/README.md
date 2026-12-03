# Dynamic elementary symmetric functions from sparse changes of roots

Read `paper.pdf` for the proofs and `paper.tex` plus `finite-field.tex` for the complete LaTeX source. The problem is to maintain a product of monic linear factors when one root is reassigned, then return a coefficient of an order chosen at query time.

## Results

| Interface | Worst-case update | Worst-case query | Working space |
| --- | --- | --- | --- |
| Any order over a field, in field operations | Õ(n^(2/3)) | Õ(n^(2/3)) | Õ(n^(4/3)) field cells |
| Any order over a polynomial-size prime field, in bit operations | O(n^(1/2+ε)) | O(n^(1/2+ε)) | O(n^(1+ε)) bits |
| One fixed linear readout, in field operations | Õ(√n) | O(1) | Õ(n) field cells |

Here Õ suppresses polylogarithms and ε is any fixed positive constant. The finite-field theorem is deterministic. The paper proves a reusable oracle for the remainder of a fixed polynomial modulo a monic polynomial supplied at query time. It also gives coefficient windows, weighted prefixes, and exact edits to the distribution of independent Bernoulli trials.

The published eager comparator of Frandsen, Hansen, and Miltersen spends O(n) per assignment and reads one stored coefficient in O(1). The new all-order bounds improve worst-case update time and the maximum of the two operation times. The cited infinite-field lower bound is Ω(√n) in the authors' history-dependent algebraic model.

## Run the checks

Use Python 3.10 or newer. These scripts use only the standard library. Run in this directory with assertions enabled.

```sh
python3 verify.py
python3 verify_any_order.py
python3 verify_modular_oracle.py
python3 reliability.py
```

The output from the verification run is in `verification.txt`. The scripts use fixed seeds where inputs are randomized.

| File | What it exercises |
| --- | --- |
| `coefficient_index.py` and `verify.py` | Immutable fixed-readout snapshot, repeated-root local Taylor data, reconstruction, and derivatives with respect to all nominated new root values. |
| `any_order.py` and `verify_any_order.py` | Strided snapshots, arbitrary coefficient orders, windows, prefix sums, and an epoch-based live update interface. Includes the case in which a removed factor vanishes at the prefix evaluation point. |
| `verify_modular_oracle.py` | Multivariate grid lookup, two integer CRT reconstructions, interpolation and reduction by a query-supplied modulus. An end-to-end check forms suffixes from coefficient-tree blocks and compares the patched answer with direct signed subset sums. |
| `reliability.py` | Changing one independent Bernoulli trial and querying point masses, cumulative probabilities, and interval probabilities. Includes rational examples and tests at probabilities zero and one. |

The reference implementation prioritizes inspectable arithmetic. It uses schoolbook multiplication, synchronous epoch rebuilds, and small fully materialized modular tables. The asymptotic theorems use fast polynomial arithmetic and spread snapshot work across updates. The test output measures correctness.

## Examples

All slots and degree indices start at zero. Supply a prime modulus, and give each patched position at most once. The finite-field points in these examples equal the reductions of the corresponding integer answers.

```python
from coefficient_index import CoefficientIndex
from any_order import EpochIndex

base = [1, 1, 2, 3]
fixed = CoefficientIndex(base, weights=[0, 0, 1, 0, 0], prime=101)
assert fixed.query_with_gradient({0: 0, 1: 4}) == (26, {0: 9, 1: 5})
assert fixed.query({}) == 17

live = EpochIndex(base, stride=2, epoch_size=3, prime=101)
live.replace(0, 0)
live.replace(1, 4)
assert live.coefficient(2) == 26
assert live.window(1, 3) == [77, 26, 92]  # -24, 26, -9 modulo 101
```

## Rebuild the paper

Run these commands in the extracted directory using a standard TeX Live installation.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Research sources

The ProveIt snapshot used here is commit `9aad859d10ab24b2c10ab5f9cadfa5758d2bf094`. The relevant neighboring design is BranchConv, which changes input coefficients of two polynomial factors. The present problem changes roots and compresses their multiplicative effect into a quotient of low-degree polynomials. The formal convolution result in web catalog item 379.4 refines the logarithmic overhead in the supplied-circuit model. The principal polynomial-exponent bounds also hold using classical multiplication.

- [ProveIt theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/9aad859d10ab24b2c10ab5f9cadfa5758d2bf094/docs/theorems)
- [ProveIt web catalog, formal convolution](https://github.com/VladimirReshetnikov/ProveIt/blob/9aad859d10ab24b2c10ab5f9cadfa5758d2bf094/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.4-the-logarithmic-exponent-of-finite.md)
- [ProveIt design catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/9aad859d10ab24b2c10ab5f9cadfa5758d2bf094/docs/design)
- [Durable7 immutable snapshot semantics](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md)
- [Frandsen, Hansen, and Miltersen, Theorems 1 and 4 in the BRICS edition](https://www.brics.dk/RS/98/11/BRICS-RS-98-11.pdf)
- [Kedlaya and Umans on modular composition and evaluation structures](https://doi.org/10.1137/08073408X)
