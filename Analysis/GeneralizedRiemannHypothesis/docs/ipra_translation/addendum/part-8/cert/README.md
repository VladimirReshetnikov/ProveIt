# Monic quotient and remainder in the object calculus

`MonicProduct.lean` constructs object derivations in the repository's calculus for intuitionistic primitive recursive arithmetic. The five universally bound variables of `closedDivision` encode a base (s+2), divisor degree, divisor word, dividend degree, and dividend word. The new remainder is an ordinary lower word whose leading positions may be zero.

Read the mathematical proof in the arithmetic section of the report. To check the modules from source, use an appropriately configured ProveIt checkout at `36001bdd36a7aa5049c0b7f52f94b26bd45cdd8c` with its Lake dependencies and Lean 4.32.0:

```sh
python3 cert/replay.py /absolute/path/to/ProveIt
```

An explicit `--lake /path/to/lake` is supported. The replay checks the root and supplemental source bytes in `sources.json` and the Lake package revisions. It compiles the supplemental import closure into a temporary directory and audits the displayed declarations. The upstream part-V project adapter supplies the compatibility modules. It is loaded from the pinned revision's `artifacts/part-5/integration` directory. The `#print axioms` results describe Lean's implementation of the proof constructors. The result types carry the object logic.

Run `python3 -B cert/examples.py` for an independent finite cross-check, using integer arithmetic and brute-force enumeration of all possible quotient witnesses on the stated range. The standard-library Python run requires no Lean installation.
