#!/usr/bin/env python3
"""Exact regression checks for the octic normal form. Not a theorem prover."""
from fractions import Fraction
import json
from pathlib import Path
import sympy as s
from compiler import construct, scale, smoothness_test, serialize, lift_mod

root=Path(__file__).parent

def test():
    report={}
    R,P,M=s.symbols('R P M'); u=(R-1)/(R+1); v=P/(M*(R+1)**2)
    assert s.cancel((u**3+u-v*v)*M*M*(R+1)**4-(2*M*M*(R**4-1)-P*P))==0
    report['elliptic_gate_identity']='passed'
    tests=0; coherence=0
    for p in list(s.primerange(2,301)):
        prev=None
        for k in range(1,13):
            b,c=lift_mod(int(p),k); mod=int(p)**k
            assert (1+sum(z*z for z in b))%mod==0
            assert (sum(z*z for z in b+c)-1)%mod==0
            tests+=1
            if prev is not None:
                assert [v%(int(p)**(k-1)) for v in b+c]==prev
                coherence+=1
            prev=b+c
    report['local_modular_witnesses']=tests
    report['compatible_precision_pairs']=coherence
    for name in ['constant_no','linear_yes','marker_yes']:
        data=json.loads((root/(name+'.json')).read_text()); m=construct(data); eps=Fraction(1,10)
        M=scale(m,eps); d=len(m['vs']); P=m['P']; R=m['R']
        assert d==data['nvars']+14+data.get('marker_count',0)
        assert s.Poly(P,*m['vs']).total_degree()<=4
        assert not any(P.has(c) for c in m['c'])
        assert Fraction(d*m['C']**2,M*M)<=eps/100000
        H=2*M*M*(R**4-1)-P**2
        assert s.expand(H.subs({v:0 for v in m['vs'] if v!=m['c'][0]})).coeff(m['c'][0],8)==2*M*M
        record={'ambient_dimension':d,'coefficient_bound':m['C'],'M':M,'geometry_scale_certificate':'passed'}
        if name!='marker_yes':
            assert smoothness_test(m,M)
            record['complex_smoothness_exact']='passed'
        else:
            record['complex_smoothness_exact']='not completed on this example; compiler candidate not certified'
        if name=='constant_no':
            # Given t>0 forced by the rational decoding theorem, the
            # constant residual t^2 cannot vanish.
            assert m['qs'][0]==m['t']**2
            record['source_instance']='constant 1 has no zero'
        else:
            vals={v:s.S.Zero for v in m['vs']}
            vals[m['t']]=s.Rational(1,4); vals[m['r']]=s.Rational(1,2)
            if name=='linear_yes':
                vals[m['u'][0]]=s.Rational(1,2)
                vals.update(zip(m['c'],map(s.Rational,['1/2','1/4','1/4','1/4'])))
                assert vals[m['x'][0]]/vals[m['t']]==0
            else:
                vals[m['x'][0]]=s.Rational(1,32); vals[m['y'][0]]=s.Rational(1,8)
                vals.update(zip(m['u'],[s.Rational(v,32) for v in (15,5,2,1)]))
                vals.update(zip(m['c'],[s.Rational(v,8) for v in (5,1,1,0)]))
                assert vals[m['x'][0]]/vals[m['t']]==vals[m['y'][0]]==s.Rational(1,8)
            assert P.subs(vals)==0 and R.subs(vals)==1 and H.subs(vals)==0
            record['rational_lift']={str(k):str(v) for k,v in vals.items()}
        report[name]=record
    # A finite check of the positive base-4 decoder used in the corollary.
    for mask in range(256):
        a=sum((Fraction(1,4**(j+2)) for j in range(8) if mask>>j&1),Fraction())
        for j in range(8):
            w=Fraction(1,4**(j+2)); bit=a>2*w/3
            assert bit==bool(mask>>j&1)
            if bit:a-=w
        assert a==0
    report['base4_decoder_finite_cases']=256
    report['status']='All executed checks passed; marked complex test excluded.'
    report['limitations']='Finite exact checks only; no Lean proof or explicit universal polynomial.'
    (root/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': test()
