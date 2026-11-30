"""Emit a signed, symbolically quantified Gram identity for an odd prime.

The natural-number sides are obtained by moving all negative coefficients
across the equality. Lean independently checks the identity with ipra_ring.
"""
import argparse
from pathlib import Path


def plus(xs):
    return "(" + " + ".join(xs) + ")" if xs else "zero"


def paired_square(positive, negative):
    return (f"({positive}*{positive} + {negative}*{negative})",
            f"(two*{positive}*{negative})")


def proof(prime):
    if prime < 3 or prime % 2 == 0 or any(prime % t == 0 for t in range(2, prime) ):
        raise ValueError("Expected an odd prime")
    p = prime
    residues = {i*i % p for i in range(1, p)}
    u, v = [[f"{prefix}{i}" for i in range(p)] for prefix in ("u", "v")]
    inp = [paired_square(a,b) for a,b in zip(u,v)]
    out = []
    for i in range(p):
        pos, neg = [], []
        for j in range(p):
            d = (i-j) % p
            if d:
                a,b = (u[j],v[j]) if d in residues else (v[j],u[j])
                pos.append(a)
                neg.append(b)
        out.append(paired_square(plus(pos),plus(neg)))
    mean = paired_square(plus(u),plus(v))
    # p * input energy = output energy + signed-mean square
    left = plus([f"(num {p})*{plus([a for a,b in inp])}", mean[1],
                 plus([b for a,b in out])])
    right = plus([f"(num {p})*{plus([b for a,b in inp])}", mean[0],
                  plus([a for a,b in out])])
    name = f"gram_{p}"
    return f"""
/-- Exact Gram decomposition with signed input coordinates encoded by pairs. -/
theorem {name} ({' '.join(u + v)} : PTm n) : Γ ⊢[PRAAx]
    {left} ≐
    {right} := by
  ipra_ring

#print axioms {name}
"""


def source(primes):
    return ("""import IPRADerivations.Core.CommonLemmas
namespace GRHPort.LegendreGram
open_ipra exports
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {n : ℕ} {Γ : List (Fm PTm n)}
""" + "".join(proof(p) for p in primes) + "end GRHPort.LegendreGram\n")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("output", type=Path)
    args.add_argument("prime", nargs="+", type=int)
    a = args.parse_args()
    a.output.write_text(source(a.prime))
