#!/usr/bin/env python3
"""Design (LP, floating point) + certify (ball arithmetic) every data set used in the paper.
   usage: build_all.py [rh] [qrh] [uni]     -> results_<tier>.json"""
import json, math, sys, time
import design as DS, certify as CF
P1 = 30000
primes = CF.primes_upto(P1)
def cert(d):
    ds = CF.DataSet(d['name'], d['theta0'], d['u'], d['c'], d['fam'], bF=d.get('bF'), gshift=d.get('gshift'))
    tau, C, B = ds.certify(primes, P1, verbose=False, L=d.get('L', 150))
    return dict(tau=tau, C=C, B=B, coef=float(ds.coef.mid()))
def try_cert(d):
    try: return cert(d)
    except RuntimeError as e:
        print("   certification failed:", e); return None
def robust(make, name):
    """design with increasing slacks until the certificate goes through"""
    for ks, cs in ((0.002, 0.03), (0.004, 0.06), (0.008, 0.12), (0.016, 0.25), (0.03, 0.5)):
        Dg.kslack, Dg.cslack = ks, cs
        sol = make()
        if sol is None: continue
        d = DS.round_solution(sol, th, name)
        if tier.startswith('uni'): d['bF'] = "1/2"; d['gshift'] = f"1/{int(tier[3:] or 32)}"; d['L'] = 3000
        r = try_cert(d)
        if r is not None:
            Dg.kslack, Dg.cslack = 0.002, 0.03
            return d, r
    Dg.kslack, Dg.cslack = 0.002, 0.03
    return None, None
for tier in (sys.argv[1:] or ['rh', 'qrh', 'uni']):
    out = {'datasets': {}, 'results': {}, 'thresholds': {}}
    Dg, th = DS.standard(tier)
    T = {'rh': 'R', 'qrh': 'Q'}.get(tier, 'U')
    def keep(d, r):
        out['datasets'][d['name']] = d; out['results'][d['name']] = r
    if tier in ('rh', 'qrh'):
        # (1) threshold: smallest n with a certified positive bound
        guess = 43 if tier == 'rh' else 92
        best = None
        for nd in range(guess - 2, guess + 3):
            d, r = robust(lambda: Dg.solve(nd), f"{T}thr")
            if r is None or r['C'] <= 0: continue
            nmin = math.floor((r['B'] - math.log(2))/r['C']) + 1          # log2 + n C - B > 0  for n >= nmin
            print(f"  design n={nd}: C={r['C']:.6f} B={r['B']:.6f} -> h^- > 1 for n >= {nmin}"); sys.stdout.flush()
            if best is None or nmin < best[0] or (nmin == best[0] and math.log(2) + nmin*r['C'] - r['B'] > best[3]):
                best = (nmin, d, r, math.log(2) + nmin*r['C'] - r['B'])
        nthr, d, r, _ = best; keep(d, r); out['thresholds']['nthr'] = nthr
        print(f"{d['name']}: certified threshold n >= {nthr}", r)
        # (2) large-degree data set
        d, r = robust(lambda: Dg.solve(20000), f"{T}inf"); keep(d, r); print(d['name'], r)
        # (3) general-purpose data set, tau >= taumin, large C
        tm = 0.1 if tier == 'rh' else 0.05
        d, r = robust(lambda: Dg.solve(2000, taumin=tm), f"{T}gen"); keep(d, r); print(d['name'], r)
        sys.stdout.flush()
        # (4) per-degree discriminant bounds for relative class number one
        for n in range(1, nthr):
            t0 = time.time()
            d, r = robust(lambda: Dg.dinkelbach(n), f"{T}d{n}")
            if r is None or r['tau'] <= 0: print("  n =", n, "no certificate"); continue
            r['logd'] = 4*(r['B'] - n*r['C'] - math.log(2))/r['tau']; r['rd'] = math.exp(r['logd']/(2*n))
            keep(d, r)
            print(f"  {d['name']}: tau={r['tau']:.4f} C={r['C']:+.4f} B={r['B']:.3f}  log d_K <= {r['logd']:.2f}  rd_K <= {r['rd']:.2f}   [{time.time()-t0:.0f}s]"); sys.stdout.flush()
    else:
        for tm in (0.03, 0.05, 0.08, 0.12):
            d, r = robust(lambda: Dg.solve(5000, taumin=tm), f"U{tier[3:]}_{tm}")
            if d is not None: keep(d, r); print(d['name'], r); sys.stdout.flush()
    json.dump(out, open(f'results_{tier}.json', 'w'), indent=1)
