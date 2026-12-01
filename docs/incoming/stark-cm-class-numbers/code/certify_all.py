#!/usr/bin/env python3
"""
certify_all.py -- certify every data set stored in results_{rh,qrh,uni128}.json with certify.py and
rewrite the certified constants.  This is the run that the numbers in the paper come from.
   usage: python3 certify_all.py [-v]        (-v: verbose output for the main data sets)
"""
import json, math, sys, time
import certify as CF
P1 = 30000
primes = CF.primes_upto(P1)
verbose = '-v' in sys.argv
t00 = time.time()
for fn in ('results_rh.json', 'results_qrh.json', 'results_uni128.json'):
    res = json.load(open(fn))
    for name, d in res['datasets'].items():
        ds = CF.DataSet(d['name'], d['theta0'], d['u'], d['c'], d['fam'], bF=d.get('bF'), gshift=d.get('gshift'))
        main = not (name[1] == 'd' and name[2:].isdigit())
        tau, C, B = ds.certify(primes, P1, verbose=(verbose and main), L=d.get('L', 150))
        r = dict(tau=tau, C=C, B=B, coef=float(ds.coef.mid()))
        if name[1] == 'd' and name[2:].isdigit():
            n = int(name[2:]); assert tau > 0
            r['logd'] = 4*(B - n*C - math.log(2))/tau; r['rd'] = math.exp(r['logd']/(2*n))
        old = res['results'].get(name)
        if old is not None and (abs(old['C'] - C) > 1e-6 or abs(old['B'] - B) > 1e-6):
            print(f"   note: {name} changed: C {old['C']:.8f} -> {C:.8f}, B {old['B']:.8f} -> {B:.8f}")
        res['results'][name] = r
        print(f"{name:10s} theta0={d['theta0']:8s} tau={tau:.8f} C>={C:+.8f} B<={B:.8f}" + (f"  log d_K<={r['logd']:.3f}" if 'logd' in r else ""))
        sys.stdout.flush()
    if 'thresholds' in res and res['thresholds']:
        t = res['results'][[k for k in res['results'] if k.endswith('thr')][0]]
        nthr = res['thresholds']['nthr']
        assert math.log(2) + nthr*t['C'] - t['B'] > 0
        print(f"   threshold: log 2 + {nthr} C - B = {math.log(2) + nthr*t['C'] - t['B']:.6f} > 0;  at {nthr-1}: {math.log(2) + (nthr-1)*t['C'] - t['B']:.6f}")
    json.dump(res, open(fn, 'w'), indent=1)
print(f"all data sets certified in {time.time()-t00:.0f}s")
