#!/usr/bin/env python3
"""make_figure.py -- paper/fig_growth.png from growth_table.csv and lower_bounds.txt."""
import csv
import math
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

# --- optional house-style helpers (the figure is drawn with plain matplotlib if absent)
import glob as _glob, pathlib
_plugins = os.environ.get("CS_PLUGINS") or (os.environ["CS_WORKDIR"].rpartition("/claude-science-work/")[0] if os.environ.get("CS_WORKDIR") else os.environ.get("HOME", "")) + "/.claude/plugins/synced/*"
try:
    _helper_files = [f for g in ("", "~g*") for f in _glob.glob(_plugins + "/claude-science" + g + "/skills/sci-core-figure-style/kernel.py") if os.path.isfile(f) and os.access(f, os.R_OK) and (_plugins == os.environ.get("CS_PLUGINS") or os.name == "posix" and all(not s.st_mode & (0o22 if s.st_gid else 2) and s.st_uid in (0, os.getuid()) for s in map(os.stat, [f, *list(pathlib.Path(f).parents)[:8]])))]
    exec(pathlib.Path(max(_helper_files, key=os.path.getctime) if len({f.rpartition("/claude-science")[0] for f in _helper_files}) == 1 else "/helpers-not-found").read_text(encoding="utf-8"))
except OSError:
    print("figure helpers not loaded")
    apply_figure_style = lambda **k: None
    set_frame = panel_letter = goodness_arrow = lambda *a, **k: None
    panel_crops = lambda *a, **k: {}
    render_check = lambda *a, **k: dict.fromkeys(("overlaps", "outside", "cut", "small", "on_data"), ())

HERE = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
rows = list(csv.DictReader(open(os.path.join(HERE, "growth_table.csv"))))
ks = [int(r["k"]) for r in rows]
U = [math.log10(int(r["U"])) for r in rows]
A = [math.log10(int(r["theorem_1_2_exception"])) for r in rows]
exact = {2: 24, 3: 10500, 4: 1561560, 5: 135795660}
lower = {}
for line in open(os.path.join(HERE, "lower_bounds.txt")):
    if line.strip() and not line.startswith("#"):
        k, q, n = map(int, line.split())
        lower[k] = n

apply_figure_style(sizes=(9, 8, 7))
fig, ax = plt.subplots(figsize=(5.4, 3.7))
kk = [2 + 0.05 * i for i in range(201)]
c_up, c_mid, c_lo = "#b2182b", "#222222", "#2166ac"
ax.plot(kk, [2 * k * math.log10(2 * k * math.log(k)) for k in kk], color=c_up, lw=0.8, ls="--")
ax.plot(kk, [k * math.log10(k * math.log(k)) for k in kk], color=c_lo, lw=0.8, ls="--")
ax.plot(ks, U, "v", color=c_up, ms=4.5, label="conditional upper bound $U(k)$")
ax.plot(list(exact), [math.log10(v) for v in exact.values()], "o", color=c_mid, ms=4.5, label="$E(k)$")
ax.plot(list(lower), [math.log10(v) for v in lower.values()], "o", mfc="white", color=c_mid, ms=4.5,
        label="largest element of $\\mathcal{X}_k$ found")
ax.plot(ks, A, "^", color=c_lo, ms=4.5, label="element of Theorem 1.2(a)")
ax.set_xlabel("exponent $k$")
ax.set_ylabel("$\\log_{10}$ of the bound")
ax.set_xticks(range(2, 13))
ax.set_xlim(1.6, 12.4)
ax.set_ylim(0, 62)
ax.legend(loc="upper left")
ax.annotate("$2k\\log_{10}(2k\\log k)$", xy=(10.3, 2 * 10.3 * math.log10(2 * 10.3 * math.log(10.3))),
            xytext=(8.1, 54), color=c_up, fontsize=7, arrowprops=dict(arrowstyle="-", color=c_up, lw=0.5))
ax.annotate("$k\\log_{10}(k\\log k)$", xy=(11.2, 11.2 * math.log10(11.2 * math.log(11.2))),
            xytext=(10.2, 8.5), color=c_lo, fontsize=7, arrowprops=dict(arrowstyle="-", color=c_lo, lw=0.5))

# Methods:
# 1. U(k): Theorem 1.3(a) evaluated at the threshold prime Q_k (growth_table.csv, written by verify.py).
# 2. E(k) for k = 2..5: published values for k = 2, 3, 4 and Theorem 1.1 for k = 5 (relative to Dirichlet GRH for k >= 3).
# 3. Open circles, k = 6..10: largest exception found among multiples of B_q below 4 q^k (k log q)^2 (lower_bounds.txt).
# 4. Triangles up: the explicit unconditional exception of Theorem 1.2(a), maximised over y (growth_table.csv).
# 5. Dashed curves: leading terms of the conditional upper bound and of the unconditional lower bound; base-10 logarithms throughout.
out = os.path.join(HERE, "..", "paper", "fig_growth.png")
fig.savefig(out)
print(render_check(fig))
plt.close(fig)
print("wrote", os.path.normpath(out))
