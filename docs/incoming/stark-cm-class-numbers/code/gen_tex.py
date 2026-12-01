#!/usr/bin/env python3
"""gen_tex.py -- turn the certified results (results_*.json) into LaTeX macros and tables (../numbers.tex, ../tables.tex).
Lower bounds are rounded down, upper bounds are rounded up."""
import json, math
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Fr
R = json.load(open('results_rh.json')); Q = json.load(open('results_qrh.json')); U = json.load(open('results_uni128.json'))
def dn(x, k): return str(Decimal(repr(x)).quantize(Decimal(1).scaleb(-k), rounding=ROUND_FLOOR))
def up(x, k): return str(Decimal(repr(x)).quantize(Decimal(1).scaleb(-k), rounding=ROUND_CEILING))
M = []
def mac(name, val): M.append(f"\\newcommand{{\\{name}}}{{{val}}}")
for tag, res in (('R', R), ('Q', Q)):
    t = res['results'][f'{tag}thr']; nthr = res['thresholds']['nthr']
    mac(f'C{tag}thr', dn(t['C'], 5)); mac(f'B{tag}thr', up(t['B'], 4)); mac(f'N{tag}thr', nthr)
    mac(f'Deg{tag}', 2*(nthr - 1)); mac(f'N{tag}max', nthr - 1)
    C5 = float(dn(t['C'], 5)); B4 = float(up(t['B'], 4))
    val = math.log(2) + nthr*C5 - B4; assert val > 0
    mac(f'Val{tag}thr', dn(val, 3)); mac(f'Exp{tag}thr', dn(math.exp(val), 2))
    mac(f'InvC{tag}thr', up(1/C5, 2)); mac(f'Lin{tag}thr', up((B4 - math.log(2))/C5, 2))
    i = res['results'][f'{tag}inf']; mac(f'C{tag}inf', dn(i['C'], 4)); mac(f'B{tag}inf', up(i['B'], 2)); mac(f'Base{tag}inf', dn(math.exp(float(dn(i['C'], 4))), 3))
    g = res['results'][f'{tag}gen']; mac(f'Tau{tag}gen', dn(g['tau'], 4)); mac(f'TauQ{tag}gen', dn(g['tau']/4, 4)); mac(f'C{tag}gen', dn(g['C'], 4)); mac(f'B{tag}gen', up(g['B'], 2))
u = U['results']['U128_0.05']
mac('TauU', dn(u['tau'], 5)); mac('CU', dn(u['C'], 4)); mac('BU', up(u['B'], 2))
tauG = u['tau'] - 2.16/128; mac('TauG', dn(tauG, 4)); mac('TauQG', dn(tauG/4, 3)); mac('BGslope', up(4.59/128, 4))
open('../numbers.tex', 'w').write("\n".join(M) + "\n")

T = []
def degree_table(tag, res, ncols):
    nthr = res['thresholds']['nthr']; rows = []
    for n in range(1, nthr):
        r = res['results'][f'{tag}d{n}']
        rows.append((n, up(r['logd'], 1), up(r['rd'], 2) if r['rd'] < 1e4 else f"{float(up(r['rd'], 0)):.0f}"))
    per = math.ceil(len(rows)/ncols)
    out = ["\\begin{tabular}{" + "|".join(["rrr"]*ncols) + "}", "\\hline",
           " & ".join(["$n$ & $\\log d_K\\le$ & $\\mathrm{rd}_K\\le$"]*ncols) + "\\\\", "\\hline"]
    for i in range(per):
        cells = []
        for j in range(ncols):
            k = i + j*per
            cells.append(" & ".join(str(x) for x in rows[k]) if k < len(rows) else " & & ")
        out.append(" & ".join(cells) + "\\\\")
    out += ["\\hline", "\\end{tabular}"]
    return "\n".join(out)
T.append("\\newcommand{\\TableRdeg}{%\n" + degree_table('R', R, 3) + "}")
T.append("\\newcommand{\\TableQdeg}{%\n" + degree_table('Q', Q, 4) + "}")
def fr(s):
    f = Fr(s) if '/' not in s else Fr(int(s.split('/')[0]), int(s.split('/')[1]))
    d = Decimal(f.numerator)/Decimal(f.denominator)
    return format(d.normalize(), 'f')
def ds_table(d, r):
    kind = {'g': 'G', 'o': 'O', 'e': 'X'}
    u = "$, $".join(f"({s},\\,{fr(w)})" for s, w in d['u'])
    c = "$, $".join(f"({s},\\,{fr(w)})" for s, w in d['c'])
    f = "$, $".join(f"(\\mathrm{{{kind[k]}}}_{{{p}}},\\,{fr(w)})" for k, p, w in d['fam'])
    nm = 'U' if d['name'].startswith('U') else d['name']
    return (f"\\noindent\\textbf{{{nm}}} ($\\theta_0={d['theta0']}$"
            + (f", $b_F={d['bF']}$, digamma shift ${d['gshift']}$" if d.get('bF') else "") + f"): "
            f"$\\tau={dn(r['tau'], 6) if r['tau'] > 1e-9 else '0'}$, $C\\ge {dn(r['C'], 6)}$, $B\\le {up(r['B'], 5)}$.\\\\\n"
            f"$(s_i,u_i)$: ${u}$.\\\\\n$(s_j,c_j)$: ${c}$.\\\\\n$(F_l,\\omega_l)$: ${f}$.\\par\\medskip\n")
blocks = [ds_table(R['datasets'][k], R['results'][k]) for k in ('Rthr', 'Rinf', 'Rgen')] + \
         [ds_table(Q['datasets'][k], Q['results'][k]) for k in ('Qthr', 'Qinf', 'Qgen')] + \
         [ds_table(U['datasets']['U128_0.05'], U['results']['U128_0.05'])]
T.append("\\newcommand{\\DataSets}{%\n" + "".join(blocks) + "}")
open('../tables.tex', 'w').write("\n".join(T) + "\n")
print("\n".join(M))
