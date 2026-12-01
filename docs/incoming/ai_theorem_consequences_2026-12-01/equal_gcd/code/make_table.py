"""Builds ../table.tex from ../data/f{3,4,5}.json and checks the fibre bound
of Theorem 1.6 on the extremal sets (fibres over y-smooth parts have at most
M_3(k) elements, k = floor(log N / log y), for the values M_3(1)=2, M_3(2)=6)."""
import json
from math import log, floor
from common import factor

D = {r: json.load(open(f"../data/f{r}.json")) for r in (3, 4, 5)}
for r, d in D.items():
    assert all(d["proved_optimal"].values())
    v = [d["values"][str(n)] for n in range(1, len(d["values"]) + 1)]
    assert all(0 <= b - a <= 1 for a, b in zip(v, v[1:]))
rows = []
for r, d in D.items():
    v = d["values"]; Nmax = len(v)
    first = {}
    for n in range(1, Nmax + 1):
        first.setdefault(v[str(n)], n)
    rows.append((r, Nmax, first))
with open("../table.tex", "w") as fh:
    fh.write("\\begin{table}[ht]\n\\centering\\small\n\\begin{tabular}{@{}cp{0.86\\textwidth}@{}}\n\\toprule\n$r$ & least $N$ with $f_r(N)=v$, for $v=1,2,3,\\dots$ \\\\\n\\midrule\n")
    for r, Nmax, first in rows:
        seq = ", ".join(str(first[k]) for k in sorted(first))
        fh.write(f"${r}$ & {seq} \\quad ($N\\le {Nmax}$) \\\\\n")
    fh.write("\\bottomrule\n\\end{tabular}\n\\caption{Exact values of $f_r(N)$: the $v$-th entry is the least $N$ with $f_r(N)=v$.}\\label{tab:f}\n\\end{table}\n")
M3 = {1: 2, 2: 6}
chk = 0
for N, A in D[3]["witness"].items():
    N = int(N)
    for y in (2, 3, 5, 7, 11, 13):
        if y > N: continue
        k = floor(log(N) / log(y) + 1e-12)
        if k not in M3: continue
        fib = {}
        for n in A:
            d = 1
            for p, e in factor(n).items():
                if p <= y: d *= p ** e
            fib[d] = fib.get(d, 0) + 1
        assert max(fib.values()) <= M3[k]; chk += 1
print("fibre checks passed:", chk)
print(open("../table.tex").read())
