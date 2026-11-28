# Explicit dual vectors for the stationary Bessel frame

Read **stationary_frames.pdf** for the mathematical argument. It answers the explicit-dual question in the existing direct-period proposal. The result constructs the conjugating matrix at the real Bessel place and proves the ordinary operator-norm bound `1 + ‖x‖ ≤ b^(4n)` in the source parameters. The report treats the previously proposed stationary-position construction as an input and identifies the exact caller that can use the new matrix.

## Reproduce the examples

Run these commands in the extracted archive with Python 3.10 or later. They use the standard library.

```sh
python3 bessel_frame.py 0 -2 -3 -4 -5
python3 bessel_conjugator.py 0 -2 -3 -4 -5
python3 bessel_conjugator.py --self-test
python3 -B checks/check_frame.py
python3 checks/check_stationary.py
python3 checks/check_gram_jet.py
```

The first command constructs the four-node example in `checks/four_node_frame.json`. A matrix entry is the printed rational entry multiplied by the square roots specified for its row and column. The conjugator command outputs two exact factors for the chosen matrix and accepts `--common k` for an additional identity block. Its self-test checks 54 examples. The frame-specific test independently reconstructs the duals on 89 rational grids. The stationary test checks finite interpolation, compression, duality, the hyperbolic Gram matrix, and the coordinate bounds with exact arithmetic. The final command checks the separate estimates for the derivative of a local Gram section.

## Replay the Lean proofs

Use Lean 4.35.0 and a configured copy of Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, or the ProveIt `Analysis/GeneralizedRiemannHypothesis/Lean/grh` project with its matching Mathlib dependency. Install the project's Mathlib build cache where necessary. Put the pinned toolchain's `lake` on the executable path. Then run

```sh
bash check_lean.sh /path/to/configured/grh-or-mathlib
```

The script builds the modules in a temporary directory, replays each with `leanchecker`, and prints the axiom dependencies of the new public theorems. The transcript from the reference run is in `checks/lean.txt`. The components are:

| Module | Checked content |
| --- | --- |
| `DualCompletion.lean` | Coefficient functionals on the left grid, centered dual pairings, finite moment inversion, and the half-Gram correction in a symmetric form |
| `BesselPairings.lean` | The concrete flag–dual and dual–dual pairings of the coefficient-tail construction |
| `Budget.lean` | Balanced factorial products, their uniform numerical bound, and absorption into the fourth-power-per-rank estimate |
| `PowerDefect.lean` | Exactness of compressed powers through degree `2d+1`, factorization of the next defect and nonvanishing of its factors |
| `GramJetProduct.lean` | Pointwise Fréchet derivative bound for a contractive bilinear operation, including composition of complex rectangular operators |
| `GramJetBudget.lean` | Scalar product-rule and exponent inequalities for the independent first-derivative argument |
| `sources/stationary_position/JointQuadrature.lean` and `OrderedNodes.lean` | Unmodified inputs from the earlier stationary-position proposal, imported by `PowerDefect.lean` |

The report proves the complete Bessel construction on paper. The checked components and exact examples support that argument. The source-specific assembly into the repository's stationary-point theorem and a rebuild of the public GRH endpoint remain outstanding.

## Source comparison and report build

The source inventory follows four snapshots of ProveIt. The main reference is `ef75c1ba72e4486879c1d2647c1de059836fdd90`. At follow-up `e091e5131af582af7dcc6f0ed4c9367f0569c6cc`, the direct-period refactor is in the source and the generic Bessel length helper and its witness assembly are byte-for-byte identical to the reference. The comparison identifies which part of the previous proposal supplies the input and where its proposed patch still calls the Bessel length helper. With the four commits available in a local clone, run

```sh
python3 sources/exclusion_audit.py /path/to/ProveIt
```

To rebuild the PDF with TeX Live, run the following in the archive directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error stationary_frames.tex
```

Keep the `text` directory alongside the TeX master. Mathematical attribution and the source notices appear in the report and in `NOTICE.txt`.
