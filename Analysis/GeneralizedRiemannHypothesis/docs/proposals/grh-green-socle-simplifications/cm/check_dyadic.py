"""Optimal three-sample test on Y^2 + X Y = X^3 + X in characteristic two."""
from itertools import permutations


def multiply(x, y):
    # F_16 in the basis 1,a,a^2,a^3 with a^4+a+1=0
    product = 0
    while y:
        if y & 1:
            product ^= x
        x <<= 1
        if x & 16:
            x ^= 0b10011
        y >>= 1
    return product


def divide(x, y):
    assert y != 0
    return multiply(x, next(z for z in range(1,16) if multiply(y,z)==1))


def on_curve(point):
    if point is None:
        return True
    x, y = point
    xx = multiply(x,x)
    return multiply(y,y)^multiply(x,y) == multiply(xx,x)^x


def add(p, q):
    if p is None or q is None:
        return q if p is None else p
    x, y = p
    z, w = q
    if x == z:
        if y^w == x:
            return None
        slope = divide(multiply(x,x)^1^y, x)
    else:
        slope = divide(y^w, x^z)
    intercept = y^multiply(slope,x)
    new_x = multiply(slope,slope)^slope^x^z
    result = (new_x, multiply(slope^1,new_x)^intercept)
    assert on_curve(result)
    return result


def determinant(rows):
    determinant_value = 0
    for perm in permutations(range(len(rows))):
        term = 1
        for i,j in enumerate(perm):
            term = multiply(term, rows[i][j])
        determinant_value ^= term
    return determinant_value


if __name__ == "__main__":
    h, t = (8,6), (0,0)
    assert on_curve(h) and on_curve(t)
    chain = [h]
    for _ in range(4):
        chain.append(add(chain[-1],chain[-1]))
    assert chain == [h,(6,1),(1,1),t,None]
    samples = [add(v,t) for v in (chain[2],chain[1],chain[0])]
    assert samples == [(1,0),(7,1),(15,6)]
    assert determinant([(1,x,y) for x,y in samples]) == 9
    print("F_16, m=3: H has order 16, the three shifted abscissas are 1,7,15.")
    print("The evaluation determinant in basis (1,X,Y) is 9 = a^3+1, a unit.")
