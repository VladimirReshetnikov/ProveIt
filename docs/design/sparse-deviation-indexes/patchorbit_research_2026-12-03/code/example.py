"""A twelve-state example with a newly created seven-state cycle."""
from patchorbit import PatchOrbit

p = PatchOrbit([0] + list(range(11)))
p.set_successor(3, 9)
assert p.jump(11, 10) == 8
assert p.orbit(11) == (2, 7, 9)
assert p.first_hit(11, 4) == 7
assert p.first_hit(11, 0) is None
print("One live rewire: 3 -> 9")
print("State after 10 steps from 11:", p.jump(11, 10))
print("Tail, period, cycle entry:", p.orbit(11))
print("First hit of state 4:", p.first_hit(11, 4))
print("First hit of state 0:", p.first_hit(11, 0))
p.restore(3)
assert p.support == 0 and not p.parent
print("After restoration: support =", p.support, "; live kernel =", len(p.parent))
print("Baseline orbit:", p.orbit(11))

