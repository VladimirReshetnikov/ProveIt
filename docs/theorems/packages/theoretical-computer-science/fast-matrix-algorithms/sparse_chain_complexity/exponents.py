"""Exact rational evaluation of the five-profile formula and phase diagrams."""
from fractions import Fraction as F
from itertools import product
import random


def W(*args):
    x, y, z = sorted(map(F, args), reverse=True)
    if z == 0:
        return x + y
    return x+y+max(F(0), (x+y)*z-x*y)**2/(4*x*y*z)


def chain(a):
    a = tuple(map(F, a))
    t = min(a)
    return max(W(t,u,v) for u,v in zip(a, a[1:]+a[:1]))


def sparse(a, s):
    a = tuple(map(F, a)); s = F(s)
    assert 0 <= s <= a[0]+a[-1]
    lo, hi = max(F(0),s-a[-1]), min(a[0],s)
    h = min(a[1:-1])
    profiles = sorted({x for x in (lo,hi,s/2,h,s-h) if lo<=x<=hi})
    L = max(u+v for u,v in zip(a,a[1:]))
    return max([L] + [chain((x,*a[1:-1],s-x)) for x in profiles])


def two(s):
    return F(2) if s<=F(3,2) else s+1/(4*(s-1))


def many(s):
    return F(2) if s<=1 else 1+s/2+1/(2*s)


def half(s):
    if s<=F(4,3): return F(3,2)
    if s<=F(3,2): return F(3,2)+(3*s-4)**2/(8*(s-1))
    return s+(2-s)**2/(8*(s-1))


def verify():
    phase_checks=0
    for j in range(241):
        s=F(j,120)
        assert sparse([1]*3,s)==two(s)
        phase_checks+=1
        for k in range(3,8):
            assert sparse([1]*(k+1),s)==many(s)
            phase_checks+=1
        for k in range(2,8):
            assert sparse([1]+[F(1,2)]*(k-1)+[1],s)==half(s)
            phase_checks+=1
    rng=random.Random(20261202)
    grid_checks=0
    for _ in range(200):
        k=rng.randrange(2,9)
        a=[F(rng.randrange(0,17),8) for _ in range(k+1)]
        s=(a[0]+a[-1])*F(rng.randrange(0,41),40)
        lo,hi=max(F(0),s-a[-1]),min(a[0],s)
        optimum=sparse(a,s)
        for j in range(65):
            x=lo+(hi-lo)*F(j,64)
            assert chain((x,*a[1:-1],s-x))<=optimum
            grid_checks+=1
        assert sparse(a,a[0]+a[-1])==chain(a)
        assert sparse(a,0)==max(u+v for u,v in zip(a,a[1:]))
    print(f'Exact phase formula comparisons: {phase_checks}')
    print(f'Rational grid points dominated by five-profile optimum: {grid_checks}')
    print('Full support and singleton-support endpoint checks: 400')
    print('s\t2 factors\t>=3 factors\tinternal sqrt(n)')
    for s in map(F,['0','1','4/3','3/2','7/4','2']):
        print(f'{s}\t{two(s)}\t{many(s)}\t{half(s)}')
    print('All exact rational exponent checks passed.')


def plot():
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    xs=[F(j,500) for j in range(1001)]
    fig,ax=plt.subplots(figsize=(7,3.5),layout='constrained')
    ax.plot([float(x) for x in xs],[float(two(x)) for x in xs],label='Two square factors',linewidth=2.4)
    ax.plot([float(x) for x in xs],[float(many(x)) for x in xs],label='Three or more square factors',linewidth=2.4)
    ax.axvline(1,linestyle=':',color='0.55',linewidth=1)
    ax.axvline(1.5,linestyle=':',color='0.55',linewidth=1)
    ax.scatter([1.5],[25/12],s=25,zorder=4)
    ax.annotate(r'$25/12$',xy=(1.5,25/12),xytext=(1.13,2.15),arrowprops={'arrowstyle':'->','color':'0.35'},fontsize=10)
    ax.set(xlabel=r'Final support exponent $s$',ylabel='Optimal arithmetic exponent',xlim=(0,2.02),ylim=(1.98,2.275))
    ax.set_xticks([0,.5,1,1.5,2]);ax.grid(alpha=.16)
    ax.legend(loc='upper left',frameon=False,fontsize=9)
    fig.savefig('phase_diagram.pdf')
    plt.close(fig)

if __name__=='__main__':
    import sys
    verify()
    if '--plot' in sys.argv: plot()
