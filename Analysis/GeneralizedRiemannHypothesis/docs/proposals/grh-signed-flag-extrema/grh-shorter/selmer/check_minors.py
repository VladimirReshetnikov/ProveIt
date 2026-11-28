"""Exact counts over Z/(p^s) for the sharp-minor theorem. Standard Python only."""
from itertools import combinations, product
from math import inf
from collections import Counter

def determinant(rows):
    if not rows:
        return 1
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1) ** j * b * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, b in enumerate(rows[0]))

def valuation(x, p):
    if not x:
        return inf
    exponent = 0
    while x % p == 0:
        x //= p
        exponent += 1
    return exponent

def check(rows, k, p, s):
    a = p ** s
    stack = list(rows) + [tuple(a if i == j else 0 for j in range(k)) for i in range(k)]
    num_kernel = sum(all(sum(b*x for b, x in zip(row,w)) % a == 0 for row in rows)
                     for w in product(range(a), repeat=k))
    exponent = min(valuation(determinant(list(c)), p) for c in combinations(stack,k))
    assert p ** exponent == num_kernel, (p,s,k,rows,num_kernel,exponent)
    return exponent

def main():
    data = Counter()
    for p,s in [(2,0),(2,1),(2,2),(3,2),(5,1)]:
        a = p**s
        for k in range(3):
            alphabet = list(product(range(min(a,3)), repeat=k))
            for r in range(4):
                for rows in product(alphabet, repeat=r):
                    check(rows,k,p,s)
                    data[(p,s)] += 1
    # A repeated row, a negative coefficient, and a cyclic square-kernel example.
    for p,s,k,rows in [(2,2,3,[(2,0,-2),(0,4,0),(2,0,-2)]),
                          (3,2,3,[(3,0,0),(0,9,0)]),
                          (2,2,3,[(1,3,0),(0,2,1),(1,3,0)])]:
        check(rows,k,p,s)
        data[(p,s)]+=1
    # At p=2 and a=4, only a mixed minor can attain length 3.
    assert check([(2,0)], 2, 2, 2) == 3
    for key,count in sorted(data.items()):
        print(f"p={key[0]}, s={key[1]}, cases={count}")
    print("Total:", sum(data.values()) + 1, "exact tests passed.")

if __name__ == "__main__":
    main()
