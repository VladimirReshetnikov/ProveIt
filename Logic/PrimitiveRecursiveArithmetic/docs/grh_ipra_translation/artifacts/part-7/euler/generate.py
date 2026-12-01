"""Generate the two homogeneous nonnegative-coefficient witnesses for a local Euler factor.

Only standard-library integer polynomial operations are used.  The template contains
the interpretation in the ProveIt calculus; Lean independently checks the identities.
"""
from collections import defaultdict
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


class Poly(dict):
    def __add__(self, other):
        out = Poly(self)
        for powers, value in other.items():
            out[powers] = out.get(powers, 0) + value
        return out

    def __sub__(self, other):
        return self + Poly({powers: -value for powers, value in other.items()})

    def __mul__(self, other):
        out = defaultdict(int)
        for left, a in self.items():
            for right, b in other.items():
                out[tuple(l+r for l, r in zip(left, right))] += a*b
        return Poly(out)

    def __pow__(self, exponent):
        value = ONE
        for _ in range(exponent):
            value = value * self
        return value


ONE = Poly({(0, 0, 0, 0): 1})
R, S, X, Y = [Poly({tuple(int(i == j) for j in range(4)): 1}) for i in range(4)]


def witnesses():
    denominator, phase_denominator, distance = R+R+S, X+Y, R+S
    common = distance**2*phase_denominator**2 + (ONE+ONE)**2*denominator*R*Y*(X+X+Y)
    out = {}
    for name, phase in [('plus', Y), ('minus', X+X+Y)]:
        factor = distance**2*phase_denominator + (ONE+ONE)*denominator*R*phase
        delta = denominator**16*phase_denominator**6 - distance**6*factor**4*common
        result = []
        for powers, weight in sorted(delta.items()):
            i, a, j, b = powers
            assert i+a == 16 and j+b == 6 and weight >= 0
            if weight:
                result.append([i, j, weight])
        out[name] = result
    return out


def main():
    data = witnesses()
    source = (HERE/'EulerTemplate.txt').read_text()
    for name, rows in data.items():
        terms = ',\n  '.join('(%d,%d,%d)' % tuple(row) for row in rows)
        source = source.replace('@'+name+'@', terms)
    (HERE/'EulerEntry.lean').write_text(source, newline='\n')
    (HERE/'coefficients.json').write_text(json.dumps(data, indent=1)+'\n', newline='\n')
    print('Positive coefficients in the two slack polynomials:',
          {name: len(rows) for name, rows in data.items()})


if __name__ == '__main__':
    main()
