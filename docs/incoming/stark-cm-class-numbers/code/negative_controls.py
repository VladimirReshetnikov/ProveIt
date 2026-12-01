#!/usr/bin/env python3
"""negative_controls.py -- the certifier must REJECT slightly corrupted data sets (it is not vacuous)."""
import json, copy
from fractions import Fraction as Fr
import certify as CF
primes = CF.primes_upto(30000)
R = json.load(open('results_rh.json'))['datasets']['Rthr']
Q = json.load(open('results_qrh.json'))['datasets']['Qthr']
def run(d, label):
    try:
        ds = CF.DataSet(d['name'], d['theta0'], d['u'], d['c'], d['fam'])
        tau, C, B = ds.certify(primes, 30000, verbose=False)
        print(f"{label}: ACCEPTED  (C >= {C:.5f}, B <= {B:.4f})"); return True
    except (RuntimeError, AssertionError) as e:
        print(f"{label}: rejected ({str(e)[:70] or 'assertion'})"); return False
def scale(d, key, idx, factor):
    e = copy.deepcopy(d); s, w = e[key][idx]
    a, b = w.split('/'); f = Fr(int(a), int(b))*factor; e[key][idx] = [s, f"{f.numerator}/{f.denominator}"]
    return e
assert run(R, "Rthr unchanged")
assert run(Q, "Qthr unchanged")
ok = True
ok &= not run(scale(R, 'c', 0, Fr(98, 100)), "Rthr, first kernel weight c_1 reduced by 2%")
ok &= not run(scale(Q, 'c', 0, Fr(98, 100)), "Qthr, first kernel weight c_1 reduced by 2%")
e = copy.deepcopy(R); e['theta0'] = "31/32"
ok &= not run(e, "Rthr with the kernel line moved to Re(rho) = 31/32")
e = copy.deepcopy(Q); e['fam'] = [f for f in e['fam'] if f[0] != 'e']      # drop the component that covers large primes
r = run(e, "Qthr without its exponential test function")
e = copy.deepcopy(R); e['fam'] = e['fam'][:1]                               # only the compactly supported function
r2 = run(e, "Rthr with the compactly supported test function only")
print("negative controls behave as expected" if ok and not r and not r2 else "UNEXPECTED")
