# Period bounds on the original groups

Start with **periods.pdf**. The seven-page report develops two local simplifications in the readable proof of Dirichlet GRH. Its LaTeX source is **periods.tex**.

## Included work

- **formal/direct-period-groups.patch** is a candidate migration of the two period applications. It contains the adapter, both compact lifts, both calls to the existing Laplace theorem, and removal of the auxiliary group layer. The other three Lean source/fragment files in this directory reproduce the principal additions separately for review. Apply the patch alone.
- **checks/check_stationary.py** verifies the independent scalar-resolvent construction, including the extended chain, the signed target Gram matrix, the size bounds and sample group identities.
- **checks/check_compact.py** and **checks/check_bessel_diagonal.py** verify the compact lifts, including changes of frame that preserve an indefinite form.
- **checks/audit_patch.py**, **checks/audit_stationary.py** and their JSON reports record the source counts, callers and proposal comparison.
- **formal/LICENSE** and **formal/NOTICE** are from the readable project. The patch modifies its period group construction and Bessel caller.

## Verification status

The patch was checked for applicability on the pinned revision, applied to temporary copies, and measured. Its final net size change is −382 physical lines and −203 nonblank, noncomment lines. The script audit includes the extra Bessel import for the definite-column identity. The patch has not been built with Lean. No formal net saving is claimed for the resolvent construction. The archived exact checks ran with Python 3 and SymPy 1.14.0.

## Reproduction

Use a ProveIt checkout at commit `6e1b236f34f7840c014fac93343746acfa69223b`. In a shell at the extracted archive directory, use the following commands. The audit scripts only read the checkout.

```sh
python3 checks/check_compact.py
python3 checks/check_bessel_diagonal.py
python3 checks/check_stationary.py
python3 checks/audit_stationary.py /path/to/ProveIt
python3 checks/audit_patch.py /path/to/ProveIt
pdflatex -interaction=nonstopmode -halt-on-error periods.tex
pdflatex -interaction=nonstopmode -halt-on-error periods.tex
```

To elaborate the draft in an independent checkout at that revision, apply the patch from the repository root. Use the project-pinned Lean and Mathlib. These are integration commands, not completed checks.

```sh
git apply --check /absolute/path/to/formal/direct-period-groups.patch
git apply /absolute/path/to/formal/direct-period-groups.patch
cd Analysis/GeneralizedRiemannHypothesis/Lean/grh
lake exe cache get
lake build New.Appendix.DiscreteSeries.PositionGroup New.Spanning.Bessel.LargeFunction
lake build New.Spanning.Bessel.FillingData New.Determinant.AuxiliaryForms.DeepLevelVanishing Main
lake env lean scripts/PrintAxioms.lean
```

The semantic comparison of proposals is in section 4 of the report. The subsequent repository revision `ec5a7fcb13902e7deaba45b12b8b3622b38f85e8` has the same proposal tree and target source modules.
