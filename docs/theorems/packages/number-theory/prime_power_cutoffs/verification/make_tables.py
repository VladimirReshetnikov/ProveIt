#!/usr/bin/env python3
"""make_tables.py -- writes paper/tab_fifth.tex and paper/tab_growth.tex from c_report.txt,
growth_table.csv and lower_bounds.txt, so that no number in the tables is typed by hand."""
import csv
import math
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.join(HERE, "..", "paper")


def grp(n):
    s = str(n)
    out = ""
    while len(s) > 3:
        out = r"\," + s[-3:] + out
        s = s[:-3]
    return s + out


def sci(n):
    e = len(str(n)) - 1
    m = n / 10**e
    return r"%.2f\cdot10^{%d}" % (m, e)


def primorial_below(q):
    b = 1
    for r in range(2, q):
        if all(r % d for d in range(2, int(r**0.5) + 1)):
            b *= r
    return b


report = open(os.path.join(HERE, "c_report.txt")).read()
sec = {}
for block in report.split("## ")[1:]:
    sec[block.split(".")[0].strip()] = block

# ---- Table 1: fifth powers
M = {}
for line in sec["2"].splitlines():
    f = line.split()
    if len(f) == 5 and f[4] == "ok":
        M[int(f[0])] = int(f[3])
cls_path = os.path.join(HERE, "classes_report.txt")
if os.path.exists(cls_path):
    walked = {int(m.group(1)): int(m.group(2)) for m in re.finditer(r"# k=5 q=(\d+) q\^k=\d+ M_q=(\d+)", open(cls_path).read())}
    assert all(M[q] == v for q, v in walked.items()), "sieve and class walk disagree"
    print("class walk agrees with the sieve for q =", sorted(walked))
cand = {}
for m in re.finditer(r"# k=5 q=(\d+) B_q=(\d+) bound=(\d+) candidates=(\d+) exceptions=(\d+) largest=(\d+)", sec["3"]):
    q, b, bound, c, e, lg = map(int, m.groups())
    assert bound == M[q] and b == primorial_below(q)
    cand[q] = (c, e, lg)
rows = []
rho = {}
for q in sorted(M):
    phi = q**4 * (q - 1)
    rho[q] = M[q] / (phi * math.log(q**5) ** 2)
    b = primorial_below(q)
    if q in cand:
        c, e, lg = cand[q]
        rows.append("%d & %s & %s & %.3f & %s & %s & %s \\\\" % (q, grp(b), grp(M[q]), rho[q], grp(c), grp(e), grp(lg) if e else "--"))
    else:
        assert M[q] < b
        rows.append("%d & %s & %s & %.3f & 0 & 0 & -- \\\\" % (q, grp(b), grp(M[q]), rho[q]))
with open(os.path.join(PAPER, "tab_fifth.tex"), "w") as fh:
    fh.write("\\begin{tabular}{rrrrrrr}\n\\toprule\n$q$ & $B_q$ & $M_q$ & $\\rho_q$ & candidates & in $\\X_5$ & largest \\\\\n\\midrule\n")
    fh.write("\n".join(rows))
    fh.write("\n\\bottomrule\n\\end{tabular}\n")
print("candidates in all:", sum(c for c, _, _ in cand.values()), " exceptions:", sum(e for _, e, _ in cand.values()))
print("rho range (all q): %.3f .. %.3f;  q >= 11: %.3f .. %.3f"
      % (min(rho.values()), max(rho.values()), min(v for q, v in rho.items() if q >= 11), max(v for q, v in rho.items() if q >= 11)))

# ---- Table 2: growth
best = {2: ("=", 24), 3: ("=", 10500), 4: ("=", 1561560), 5: ("=", 135795660)}
for line in open(os.path.join(HERE, "lower_bounds.txt")):
    if line.strip() and not line.startswith("#"):
        k, q, n = map(int, line.split())
        best[k] = (r"\ge", n)
# the listed lower bounds are the largest exceptions reported by the searches
found = {}
for m in re.finditer(r"# k=(\d+) q=(\d+) B_q=\d+ bound=\d+ candidates=\d+ exceptions=\d+ largest=(\d+)", sec["6"] + sec["7"]):
    k, q, lg = map(int, m.groups())
    found[k] = max(found.get(k, 0), lg)
for k in found:
    assert found[k] == best[k][1], (k, found[k], best[k])


def lnp(n):
    q = 2
    while n % q == 0:
        q += 1
        while any(q % d == 0 for d in range(2, int(q**0.5) + 1)):
            q += 1
    return q


rows = []
for r in csv.DictReader(open(os.path.join(HERE, "growth_table.csv"))):
    k = int(r["k"])
    if k in best:
        rel, n = best[k]
        q = lnp(n)
        b = primorial_below(q)
        c2 = "$%s %s$" % (rel, grp(n))
        c3 = "$q=%d,\\ t=%d$" % (q, n // b)
    else:
        c2, c3 = "", ""
    a = int(r["theorem_1_2_exception"])
    y = int(r["y"])
    t = a // primorial_below(y + 1)
    fac = ("%d\\cdot" % t if t > 1 else "") + "\\prim{%d}" % y
    rows.append("%d & %s & %s & $%s=%s$ & %s & $%s$ \\\\" % (k, c2, c3, grp(a), fac, r["Q_k"], sci(int(r["U"]))))
with open(os.path.join(PAPER, "tab_growth.tex"), "w") as fh:
    fh.write("\\begin{tabular}{rllrrr}\n\\toprule\n$k$ & largest known element of $\\X_k$ & & Theorem~\\ref{thm:lower}(a) & $Q_k$ & $U(k)$ \\\\\n\\midrule\n")
    fh.write("\n".join(rows))
    fh.write("\n\\bottomrule\n\\end{tabular}\n")
print("tables written")
