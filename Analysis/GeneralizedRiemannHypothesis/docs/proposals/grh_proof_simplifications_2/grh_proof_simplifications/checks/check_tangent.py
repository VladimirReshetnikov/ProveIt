"""Exact primitive, scalar-weight and tangent calculations in truncated coordinate rings.

The non-linear examples transport the additive law along z=t+t^2. This program
solves all coefficient equations in the original coordinate by Gaussian elimination.
"""

class Field:
    def __init__(self, p, degree):
        self.p = p
        self.s = degree
        self.q = p**degree
        if degree > 1 and (p, degree) != (2, 2):
            raise ValueError("The extension implemented is F4=F2[w]/(w^2+w+1)")

    def add(self, a, b):
        return (a+b) % self.p if self.s == 1 else a ^ b

    def mul(self, a, b):
        if self.s == 1:
            return a*b % self.p
        poly = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
        return poly ^ 7 if poly & 4 else poly

    def neg(self, a):
        return (-a) % self.p if self.s == 1 else a

    def inv(self, a):
        return next(b for b in range(1, self.q) if self.mul(a,b) == 1)


class Poly:
    """Bivariate polynomials modulo (x^d,y^d), with sparse coefficient dictionaries."""
    def __init__(self, field, d):
        self.k = field
        self.d = d

    def add(self, p, q):
        r = p.copy()
        for m,c in q.items():
            v = self.k.add(r.get(m,0), c)
            if v:
                r[m] = v
            else:
                r.pop(m,None)
        return r

    def scale(self, p, a):
        return {m:self.k.mul(a,c) for m,c in p.items()} if a else {}

    def mul(self, p, q):
        r = {}
        for (i,j),a in p.items():
            for (u,v),b in q.items():
                m = i+u, j+v
                if max(m) < self.d:
                    r = self.add(r,{m:self.k.mul(a,b)})
        return r

    def undo_coordinate(self, z):
        """The inverse of t+t^2 at z using t=z-t^2, completed by total degree."""
        t = {}
        for _ in range(2*self.d):
            t1 = self.add(z,self.scale(self.mul(t,t),self.k.neg(1)))
            if t == t1:
                break
            t = t1
        assert self.add(t,self.mul(t,t)) == z
        return t


def rank(field, rows, cols):
    basis = {}
    for row in rows:
        v = [row[c] for c in cols]
        for j in sorted(basis):
            if v[j]:
                a = field.neg(v[j])
                v = [field.add(b,field.mul(a,c)) for b,c in zip(v,basis[j])]
        pivot = next((j for j,b in enumerate(v) if b),None)
        if pivot is not None:
            z = field.inv(v[pivot])
            basis[pivot] = [field.mul(z,b) for b in v]
    return len(basis)


def check(p,s,h,model):
    k = Field(p,s)
    d = p**h
    r = Poly(k,d)
    x,y = {(1,0):1},{(0,1):1}
    def coord(t):
        return r.add(t,r.mul(t,t)) if model == "changed additive" else t
    def undo(z):
        return r.undo_coordinate(z) if model == "changed additive" else z
    if model == "multiplicative":
        assert k.q == 2
        law = r.add(r.add(x,y),r.mul(x,y))
    else:
        law = undo(r.add(coord(x),coord(y)))
    # Assemble the homogeneous linear equations on coefficients (degrees 1 to d-1).
    # Tangent-vanishing, primitive and scalar conditions are imposed independently.
    equations = {"tangent": [1]+[0]*(d-2)}
    power = {(0,0):1}
    for i in range(1,d):
        power = r.mul(power,law)
        residual = r.add(power,{(i,0):k.neg(1),(0,i):k.neg(1)})
        for m,c in residual.items():
            equations.setdefault(("group",m),[0]*(d-1))[i-1] = c
    for a in range(1,k.q):
        ax = undo(r.scale(coord(x),a))
        power = {(0,0):1}
        for i in range(1,d):
            power = r.mul(power,ax)
            residual = r.add(power,{(i,0):k.neg(a)})
            for m,c in residual.items():
                equations.setdefault(("scalar",a,m),[0]*(d-1))[i-1] = c
    dimensions = []
    for j in range(h+1):
        cols = [i-1 for i in range(1,d) if i%(p**j) == 0]
        dimensions.append(len(cols)-rank(k,equations.values(),cols))
    jumps = [a-b for a,b in zip(dimensions,dimensions[1:])]
    if model == "multiplicative":
        assert not any(jumps)
    else:
        assert jumps == [int(j>0 and j%s == 0) for j in range(h)]
    print(f"{model:16}  p={p}  q={k.q}  d={d:2}  dimensions={dimensions}")


if __name__ == "__main__":
    for p,s,h in [(2,1,1),(2,2,1),(2,2,2),(2,1,3),(2,1,4),(3,1,2),(3,1,3),(2,2,3),(2,2,4),(2,2,5)]:
        for law in ("additive","changed additive"):
            check(p,s,h,law)
    # This last example checks the local-law lemma only. The multiplicative group
    # kernel mu_16 need not carry an additive F2-module structure.
    check(2,1,4,"multiplicative")
