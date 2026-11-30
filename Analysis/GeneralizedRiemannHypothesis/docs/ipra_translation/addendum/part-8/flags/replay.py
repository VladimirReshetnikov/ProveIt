"""Independent differential tests of finite flag and determinant calculations."""
from random import Random
from itertools import combinations
from flag_prices import (F, rank_profile_bound, det, identity, local_diagonal, valuation, exact_price,
                         line_prices, flag_bound, multiply, transpose, prod)


def main():
    rng = Random(713621)
    count = prefixes = split = 0
    for v in range(2, 6):
        for case in range(18):
            G0 = [[rng.randrange(-3, 4) for _ in range(v)] for _ in range(v)]
            G = multiply(transpose(G0), G0)
            for i in range(v):
                G[i][i] += 1
            gauges = {}
            for p in [2, 3]:
                A = [[F(rng.randrange(-3, 4), p**rng.randrange(3)) for _ in range(v)]
                     for _ in range(v+2)]
                for i in range(v):
                    for j in range(v):
                        if i > j:
                            A[i][j] = 0
                    A[i][i] = F(p)**rng.randrange(-2, 3)
                gauges[p] = A
                diag = local_diagonal(A, p)
                for k in range(1, v+1):
                    ms = [det([A[i][:k] for i in I]) for I in combinations(range(v+2), k)]
                    assert min(valuation(x, p) for x in ms if x) == sum(diag[:k])
                    prefixes += 1
            prices = line_prices(G, gauges)
            for n in range(1,v+1):
                Y = [[F(rng.randrange(-4, 5), rng.randrange(1,5)) for _ in range(n)]
                     for _ in range(v)]
                for i in range(n):
                    for j in range(i+1):
                        Y[i][j] = F(i == j)
                actual, I = exact_price(G, gauges, Y)
                assert actual >= flag_bound(prices, n, I) >= flag_bound(prices, n)
                if n == v:
                    assert actual == prod(prices)
                count += 1

            Gsplit = [[(j+2) if i == j else 0 for j in range(v)] for i in range(v)]
            diag2 = [[F(2)**(i-2) if i == j else 0 for j in range(v)] for i in range(v)]
            prices = line_prices(Gsplit, {2:diag2})
            for n in range(1,v+1):
                for I in combinations(range(v),n):
                    Y = [[row[j] for j in I] for row in identity(v)]
                    actual, J = exact_price(Gsplit,{2:diag2},Y)
                    assert I==J and actual==flag_bound(prices,n,I)
                    split += 1
    print(f"PASS: {prefixes} prefix minor ideals, {count} independent wedge comparisons, "
          f"{split} split-flag equality tests")
    G = [[101,10],[10,1]]
    assert line_prices(G,{}) == [101,F(1,101)]
    assert line_prices([[1,10],[10,101]],{}) == [1,1]
    G = [[4,0,0],[0,9,0],[0,0,25]]
    A = [[F(1,2),0,0],[0,1,0],[0,0,2],[0,0,4]]
    assert line_prices(G,{2:A}) == [16,9,F(25,4)]
    print("PASS: flag order changes the uniform lower bound from 1/101 to 1")
    print("PASS: rectangular example yields 225/4 for all planes and 100 when e1 belongs to the plane")
    cases = 0
    for v in range(2,9):
        for _ in range(45):
            n = rng.randint(1,v)
            prices = [F(rng.randint(1,13),rng.randint(1,9)) for _ in range(v)]
            bands = [sorted([rng.randint(0, v-i),rng.randint(0,v-i)]) for i in range(v)]
            direct = [(prod(prices[j] for j in I),I) for I in combinations(range(v),n)
                      if all(a <= sum(j >= i for j in I) <= b for i,(a,b) in enumerate(bands))]
            assert rank_profile_bound(prices,n,bands) == min(direct,default=None)
            cases += 1
    g = [F(1),F(4),F(9),F(16)]
    bands = [(2,2),(0,3),(1,2),(1,1)]
    assert rank_profile_bound(g,2,bands) == (16,(0,3))
    print(f"PASS: {cases} suffix-rank interval programs compared with exhaustive search")
    print("PASS: witnessed final-row rank raises uniform plane bound from 4 to 16")
    for data in [([[1,2],[2,1]],{}), ([[1,0],[0,1]],{2:[[1,0],[2,0]]}),
                 ([[1,0],[0,1]],{4:[[1,0],[0,1]]})]:
        try:
            line_prices(*data)
        except ValueError:
            continue
        raise AssertionError("invalid presentation accepted")
    print("PASS: indefinite metric, rank loss and nonprime place rejected")


if __name__ == "__main__":
    main()
