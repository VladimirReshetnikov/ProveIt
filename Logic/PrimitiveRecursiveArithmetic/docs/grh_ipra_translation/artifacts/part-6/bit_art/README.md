# From two buffered floor bounds to the original iPRA endpoint

Run `python replay.py` with Lean 4.32.0 on PATH, or set LEAN to its executable.
The script verifies the twelve pinned inputs and compiles thirteen modules in a
fresh directory. It appends FloorBudget.inc.lean to the unchanged LogFloor
source bytes so its private power-doubling, addition and monotonicity proofs
can be reused. EndpointBudget.lean imports the original RawEndpoint module.

For P(j)=2^j the assumptions in bufferedEnclosures are P(a)≤X<2P(a),
P(b)≤Y<2P(b), a+2≤2b+e, and 2b+2≤a+e. Its object conclusion is
2X≤Y²P(e) and Y²≤XP(e). bufferedProducts obtains all four floors from the
upstream closed object derivation primeProductFloors for two arbitrary input
vectors. packet_from_buffered_budgets specializes them at the literal n and
2n vectors and calls packet_from_raw_products. The two price-buffered branch
inequalities still need arithmetic proofs.

Each two-unit margin can be necessary for general inputs given the other
two-unit inequality. X=3,Y=1,e=2 violates the forward raw inequality when
the forward margin is decreased to one. X=2,Y=3,e=2 does the same for the
backward inequality when its margin is decreased to one.
