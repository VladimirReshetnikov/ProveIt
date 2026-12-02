#!/usr/bin/env python3
"""Exact finite checks for the decorated-lattice construction.

Python standard library only. These are decidable toy models, not a numerical
universal Diophantine representation and not a formal proof of the theorems.
"""
from fractions import Fraction as F
from itertools import product
from dataclasses import dataclass
import json
import argparse

@dataclass
class Circuit:
    n: int
    gates: list
    outputs: tuple

    def values(self, x):
        assert len(x) == self.n and all(isinstance(t, int) and t >= 0 for t in x)
        a = list(x)
        for op, i, j in self.gates:
            a.append(i if op == 'const' else a[i]+a[j] if op == 'add' else a[i]*a[j])
        return a

    def residuals(self, a):
        assert len(a) == self.n+len(self.gates)
        out = []
        for k, (op,i,j) in enumerate(self.gates, self.n):
            out.append(a[k] - (i if op == 'const' else a[i]+a[j] if op == 'add' else a[i]*a[j]))
        out.append(a[self.outputs[0]]-a[self.outputs[1]])
        return out

    def Q(self, a):
        return sum(t*t for t in self.residuals(a))

    def description(self):
        return {'input_count':self.n,'gates':self.gates,'final_equality':self.outputs,
                'interpretation':'input variables first; each gate defines one new variable; Q is the sum of squared gate residuals and squared final difference'}


def compile_poly(n, terms):
    """terms = [(integer coefficient, nonnegative exponent tuple)]."""
    gates=[]
    def gate(op,i,j=0):
        gates.append((op,i,j)); return n+len(gates)-1
    p,m=gate('const',0),gate('const',0)
    for coeff,exp in terms:
        assert isinstance(coeff,int) and len(exp)==n and all(isinstance(k,int) and k>=0 for k in exp)
        if coeff==0: continue
        q=gate('const',abs(coeff))
        for i,k in enumerate(exp):
            for _ in range(k): q=gate('mul',q,i)
        if coeff>0: p=gate('add',p,q)
        else: m=gate('add',m,q)
    return Circuit(n,gates,(p,m))


def h(a,q):
    assert isinstance(q,int) and q>=0
    return F(100*(a+1)*q+1,100*(a+1)*(q+1))


def weight(x):
    return F(3,4)**len(x)*F(1,4)**sum(x)


def matrix(d,R,Q):
    xs=list(product(range(R+1), repeat=d))
    states=[(x,b) for x in xs for b in range(3)]
    loc={s:i for i,s in enumerate(states)}
    n=len(states)
    H=[[F(0) for _ in states] for _ in states]
    rates={}
    def edge(s,t,forward,backward,off):
        i,j=loc[s],loc[t]
        assert (i,j) not in rates and off*off==forward*backward
        rates[i,j]=forward; rates[j,i]=backward
        H[i][i]+=forward; H[j][j]+=backward
        H[i][j]=H[j][i]=-off
    for x in xs:
        for k in range(d):
            if x[k]<R:
                y=list(x);y[k]+=1;y=tuple(y)
                edge((x,0),(y,0),F(1,4),F(1),F(1,2))
        r=h(x[0],Q(x))
        for b in (1,2): edge((x,0),(x,b),r,r,r)
    # unnormalized stationary weights; ratios suffice for detailed balance
    pi=[weight(x)/3 for x,b in states]
    g=[F(1,2)**sum(x) for x,b in states]
    for (i,j),r in rates.items():
        assert pi[i]*r==pi[j]*rates[j,i]
        assert H[i][j]<=0
    for i in range(n):
        assert sum(H[i][j]*g[j] for j in range(n))==0
    # check an exact leaf antisymmetric eigenvector for each x
    for x in xs:
        i,j=loc[x,1],loc[x,2]
        r=h(x[0],Q(x))
        for k in range(n):
            assert H[k][i]-H[k][j]==r*(int(k==i)-int(k==j))
    return H,states


def inertia(A):
    """Exact inertia by congruence and Schur complements (Sylvester's law).

    Returns (negative, zero, positive); accepts any rational symmetric matrix.
    If all diagonal pivots are zero, a nonzero off-diagonal gives an
    invertible 2x2 block with one positive and one negative eigenvalue.
    """
    A=[list(row) for row in A]
    neg=zero=pos=0
    while A:
        n=len(A)
        i=next((i for i in range(n) if A[i][i]),None)
        if i is not None:
            p=A[i][i]
            neg+=p<0; pos+=p>0
            ids=[j for j in range(n) if j!=i]
            A=[[A[j][k]-A[j][i]*A[i][k]/p for k in ids] for j in ids]
            continue
        pair=next(((i,j) for i in range(n) for j in range(i+1,n) if A[i][j]),None)
        if pair is None:
            zero+=n; break
        i,j=pair;b=A[i][j]
        neg+=1;pos+=1
        ids=[k for k in range(n) if k not in pair]
        A=[[A[k][l]-(A[k][i]*A[j][l]+A[k][j]*A[i][l])/b for l in ids] for k in ids]
    return int(neg),zero,int(pos)


def shifted(H,t):
    return [[a-(t if i==j else 0) for j,a in enumerate(row)] for i,row in enumerate(H)]


def dense_check():
    # Finite version of the balanced four-state formula. The exact identity
    # for any probability base extends to the countably infinite case.
    sites=[(0,0),(1,2),(4,1)]
    raw=[weight(x) for x in sites]; total=sum(raw)
    pi=[p/total/4 for p in raw for _ in range(4)]
    rr=[]
    for u,v in sites:
        q=F(2*(u+1),u+v+2); Q=(u-v)**2
        r=(2*Q+q)/(Q+1); rr += [r,r,4-r,4-r]
    assert sum(p*r for p,r in zip(pi,rr))==2
    n=len(rr)
    # L not symmetric in the raw coordinates, but diag(pi)L is symmetric.
    L=[[rr[i]*(int(i==j)-pi[j]*rr[j]/2) for j in range(n)] for i in range(n)]
    for i in range(n):
        assert sum(L[i])==0
        for j in range(n): assert pi[i]*L[i][j]==pi[j]*L[j][i]
    rmin=min(rr)
    # Inertia after subtracting rmin on the centered subspace:
    # diag(pi)(L-rmin I+rmin 1*pi^T) is PSD with the constant in its kernel.
    A=[[pi[i]*(L[i][j]-rmin*int(i==j)+rmin*pi[j]) for j in range(n)] for i in range(n)]
    assert inertia(A)[0]==0
    for i in range(0,n,2):
        assert rr[i]==rr[i+1]
        assert all(L[k][i]-L[k][i+1]==rr[i]*(int(k==i)-int(k==i+1)) for k in range(n))
    return {'state_count':n,'balanced_mean_rate':'2','exact_minimum_rate':str(rmin),'centered_lower_bound':'verified by exact inertia'}


def run():
    # Compiler input P(e,a,z)=z^2-a-e. Verify canonical extension and
    # all single-coordinate perturbations on a grid; P is a decidable surrogate.
    terms=[(1,(0,0,2)),(-1,(0,1,0)),(-1,(1,0,0))]
    C=compile_poly(3,terms)
    can=pert=0
    for e,a,z in product(range(4),range(5),range(4)):
        vals=C.values((e,a,z)); P=z*z-a-e
        assert C.Q(vals)==P*P
        can+=1
        for j in range(C.n,len(vals)):
            bad=vals.copy();bad[j]+=1
            assert C.Q(bad)>0
            pert+=1
    # Direct low-degree residuals with known complete witnesses. Each has d=2.
    cases={
        'empty':lambda x:(x[1]+1)**2,
        'singleton_at_origin':lambda x:x[0]**2+x[1]**2,
        'singleton_remote':lambda x:(x[0]-2)**2+(x[1]-3)**2,
        'two_elements':lambda x:(x[0]*(x[0]-2))**2+x[1]**2,
        'all_indices':lambda x:x[1]**2,
        'squares':lambda x:(x[1]**2-x[0])**2,
    }
    tests=[]
    for name,Q in cases.items():
        for R in range(4):
            H,states=matrix(2,R,Q)
            roots=[x for x in product(range(R+1),repeat=2) if Q(x)==0]
            expected=1+2*len(roots)
            assert inertia(H)==(0,1,len(H)-1)
            # Distinct strict cutoffs inside the claimed open spectral band.
            for cutoff in [F(31,1000),F(1,25),F(49,1000)]:
                n,z,p=inertia(shifted(H,cutoff))
                assert (n,z,p)==(expected,0,len(H)-expected),(name,R,cutoff,n,z,p,expected)
            tests.append({'case':name,'box_radius':R,'states':len(H),'roots':[list(x) for x in roots],
                          'excited_rank':expected-1,'all_three_cutoffs_verified':True})
    # Direct exercise of zero-diagonal inertia pivot.
    assert inertia([[F(0),F(2)],[F(2),F(0)]])==(1,0,1)
    report={'compiler_canonical_assignments':can,'compiler_wire_perturbations':pert,
            'finite_box_cases':len(tests),'finite_box_checks':tests,'dense_balanced_example':dense_check(),
            'scope':'exact rational finite tests of decidable surrogates; not universal constants or a formal proof'}
    return report,C.description()

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output',default=None);ap.add_argument('--compiler-output',default=None)
    args=ap.parse_args();rep,desc=run()
    if args.output:
        with open(args.output,'w') as f: json.dump(rep,f,indent=2);f.write('\n')
    if args.compiler_output:
        with open(args.compiler_output,'w') as f: json.dump(desc,f,indent=2);f.write('\n')
    print('PASS: %d canonical assignments, %d perturbed wires, %d finite-box matrices.' % (rep['compiler_canonical_assignments'],rep['compiler_wire_perturbations'],rep['finite_box_cases']))
    print('PASS: detailed balance, ground vector, all leaf eigenvectors, inertia at zero and three cutoffs, dense balanced-gap identity.')
    print('All arithmetic exact; finite decidable examples only.')
