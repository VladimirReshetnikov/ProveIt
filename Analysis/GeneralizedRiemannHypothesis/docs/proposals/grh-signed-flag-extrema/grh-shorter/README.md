# An exact boundary minimum for the Dirichlet GRH proof

Open **report.pdf** for the eight-page mathematical note. Its editable source is **report.tex**. The two sharp finite-dimensional formulas are equations (2) and (6). Page 5 gives the maximizing coordinate pair in every weight-gap regime.

The comparison commit is `82d756a44de7a44a0a1a14ce974856bad9a1a835` in [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt). Let `REPO` denote an absolute path to a checkout of that revision, `NOTE` the directory containing this README, and `GRH="$REPO/Analysis/GeneralizedRiemannHypothesis/Lean/grh"`. The project's toolchain is Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## What is verified

- The mathematical note proves both global orbit extrema and the substitution in the real formal-degree proof. The general signed-inertia argument and that final substitution remain paper proofs.
- `plucker/` contains the checked weighted-minor bounds, a Bernoulli coefficient estimate that gives a second approach to the signed-inertia argument, the four scalar maxima and a replay script. `lean/BoundaryWitness.lean` verifies the extremizing plane for the denominator.
- `patches/sharp-minors.patch` is a 143-line net reduction in the project. `selmer/SharpMinorsUnconditional.lean` proves its public theorem with both input estimates from Mathlib. `selmer/SharpMinorsCore.lean` isolates the shorter argument with the two imported estimates supplied as parameters. The inclusion of this second harness allows the new argument to be inspected without the supporting algebra.
- `patches/cm-homothety.patch` is a 130-line net reduction. `cm/FiniteLattices.lean` is the proposed module. `cm/CMHomothetyCore.lean` contains the five supporting results that passed Lean and kernel replay. The patched CM module has not been elaborated in the complete project.
- Both patches apply at the pin. The whole GRH project was not rebuilt. The counts describe the two source patches. The independent replay harnesses and tests are not part of the proposed project file changes.

## Reproduction

From the unpacked archive, the exact matrix tests require Python 3 and SymPy. The minor enumeration requires only Python's standard library.

```sh
python3 checks/orbit_minimum.py
python3 plucker/verify/check_full_integrand.py
python3 selmer/check_minors.py
python3 audit/source_review.py "$REPO"
git -C "$REPO" apply --check "$NOTE/patches/sharp-minors.patch" "$NOTE/patches/cm-homothety.patch"
```

For the Lean replays, run in the pinned project with its Mathlib cache. The commands keep generated objects in a temporary directory.

```sh
cd "$GRH"
lake env python3 "$NOTE/plucker/verify/check_lean.py" "$GRH"
bash "$NOTE/cm/replay.sh" "$GRH"
OUT=$(mktemp -d)
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$2/selmer"
  lean -o "$1/SharpMinorsUnconditional.olean" SharpMinorsUnconditional.lean
  leanchecker SharpMinorsUnconditional
  cd "$2/lean"
  lean -o "$1/BoundaryWitness.olean" BoundaryWitness.lean
  leanchecker BoundaryWitness
' bash "$OUT" "$NOTE"
```

To test integration, apply the two diffs in a disposable checkout of the comparison pin and run `lake build Main` in the GRH project, followed by `lake env lean scripts/PrintAxioms.lean`. The open-orbit integration is specified in the paper and does not have a patch in this archive. A usual LaTeX installation builds the PDF with two runs of `pdflatex report.tex`.

## Source and proposal records

`audit/source_review.json` records exact Git blobs and import paths to the five public theorems' module. `audit/proposal_census.tsv` distinguishes the twelve directly compared reports from historical entries identified by repository inventories. `audit/proposal_refresh.tsv` covers two later additions and one retirement. The proposal tree was identical at `033bb93ec8e3b2fb979769457286b5c5c5faded1` and `a80edf9dc2cec40211f119dc9609a497db8b1608`. The three source files discussed in the report have the same blobs at those revisions as at the primary pin. `selmer/selmer-audit.md` identifies the closest historical Fitting proposals and why the fixed-family specialization theorem is separate. Source notices and licenses accompany the adapted Lean code in `licenses/`.

The final proposal comparison at `c89d59303a5c3ea518ebc1c2c00c6f98f9186aea` also includes the new finite Weil-column and compact coprime-factor proposals. See `audit/final-comparison.tsv`. The three primary target blobs remain the same.
