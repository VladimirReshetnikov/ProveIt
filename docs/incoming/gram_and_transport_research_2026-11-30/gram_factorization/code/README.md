# Exact reference implementation

`gram_factorization.py` demonstrates both the square-factorization reduction
and the actual rectangular gluing reduction with one additional row, through
discriminant groups, isotropic subgroups, and integral unimodular overlattices.
It uses **exhaustive classical search** to find norm-one vectors. The theorem's
promised quantum standard-lattice recovery routine (`RotationTheorem`) is not
implemented here. Exhaustive unit-vector enumeration is an alternative exact
standard-lattice recognizer used only in these small checks. No claimed
quasipolynomial running time applies to this reference code.

An independent algorithm enumerates integer columns of prescribed lengths and
inner products. It handles tiny rectangular factors and is used to cross-check
every square example against the gluing construction.

Requirements: Python 3.10 or later and SymPy (validated with SymPy 1.14.0).

```sh
python3 gram_factorization.py '[[5,0],[0,5]]'
python3 gram_factorization.py '[[2]]' --rows 2
python3 gram_factorization.py '[[2,1],[1,2]]' --codimension-one
python3 validate_examples.py
```

The validation script writes `validation_report.json`. It checks 38 square
examples, including large shear conjugations, five direct rectangular examples,
and 16 comparisons of actual codimension-one gluing against independent direct
enumeration. The latter exercise nontrivial saturation indices, nonsquare input
determinants, empty realization spaces, and duplicate gluings representing the
same output class. All decisions are exact. Explicit resource caps prevent
accidental huge searches.

Factors are canonicalized only under signed permutations of their **rows**.
Column changes are not identified: the input Gram matrix fixes the labeled
vectors. In particular, `5 I_2` has two classes under this equivalence.
