# Higher-degree scan interface

At ProveIt revision `d97f9ca4d86369358c8fd71c5f109a245ac1f305`, run

```sh
python3 higher_art/replay.py /path/to/ProveIt
```

The script uses Lean 4.32.0, the frozen package manifest, and the adjacent
`arithmetic_art` pin files. It builds six supplemental modules in a new
temporary directory. For an extracted copy of the part-V supplement use
`--part5 /path/to/part-5`. Use `--lake` to select an explicit Lake executable.

`GuardedBudget.lean` proves a rule in the repository’s object calculus whose
residual equations only require a positive `primeCode` mask, with consumption
inside the literal degree loop. The theorem still takes the local conservation
certificates as arguments.

`CompositeWitness.lean` proves in Lean the value of the packet's literal
compiled `factorSum` at the two assignments `[8,1,2,7]` and `[8,3,2,7]`.
It translates each PR subprogram using the repository's proved semantic
compiler equation and discharges the resulting numeral equalities using
`decide +kernel`. These are standard-natural semantics computations.
