#!/usr/bin/env python3
"""Reproduce the elementary checks, numerical illustrations, and paper figures.

The analytic proofs are in torus_nesting.tex. Floating-point checks do not
certify the imported isoperimetric theorem, BV compactness, or historical
novelty. The spectral routine computes the one-dimensional relaxation only.
"""
from pathlib import Path
import json
import math
import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import jn_zeros
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Rectangle

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / 'figures'
RESULTS = ROOT / 'results'
FIG.mkdir(exist_ok=True)
RESULTS.mkdir(exist_ok=True)
PI = math.pi
ALPHA = 4 * PI / 81
BETA = 1 / PI


def profile(v):
    z = min(v, 1-v)
    return min((36*PI)**(1/3)*z**(2/3), 2*math.sqrt(PI*z), 2.)


def ball_radius(v):
    return (3*v/(4*PI))**(1/3)


def tube_radius(v):
    return math.sqrt(v/PI)


def small_types(v):
    """Numerical convention: a tolerance identifies an exact transition input.

    Mathematical endpoint definitions, not floating point, govern the theorem.
    """
    if math.isclose(v, ALPHA, rel_tol=0, abs_tol=1e-13):
        return ('B', 'T')
    if math.isclose(v, BETA, rel_tol=0, abs_tol=1e-13):
        return ('T', 'S')
    return ('B',) if v < ALPHA else (('T',) if v < BETA else ('S',))


def ball_slab_loss(r, width):
    h = width/2
    return 0. if h >= r else (2*PI/3)*(r-h)**2*(2*r+h)


def tube_slab_loss(r, width):
    h = width/2
    if h >= r:
        return 0.
    return max(0., 2*r*r*math.acos(h/r)-2*h*math.sqrt(r*r-h*h))


def chosen_small_defect(a, b, inner, outer):
    if inner == outer:
        return 0.
    if (inner, outer) == ('B', 'T'):
        return 4*PI/3*max(ball_radius(a)**2-tube_radius(b)**2, 0.)**1.5
    if (inner, outer) == ('B', 'S'):
        return ball_slab_loss(ball_radius(a), b)
    if (inner, outer) == ('T', 'S'):
        return tube_slab_loss(tube_radius(a), b)
    raise ValueError('Types are not in increasing phase order.')


def defect(a, b):
    """Exact-formula geometric defect, evaluated numerically, 0<a<b<1."""
    if not (0 < a < b < 1):
        raise ValueError('Require 0 < a < b < 1.')
    if a >= .5:
        return defect(1-b, 1-a)
    if b <= .5:
        return min(chosen_small_defect(a,b,x,y)
                   for x in small_types(a) for y in small_types(b))
    c = 1-b
    values = []
    for x in small_types(a):
        for y in small_types(c):
            if x == 'S' and y == 'B':
                d = ball_slab_loss(ball_radius(c), 1-a)
            elif x == 'B' and y == 'S':
                d = ball_slab_loss(ball_radius(a), 1-c)
            elif x == 'S' and y == 'T':
                d = tube_slab_loss(tube_radius(c), 1-a)
            elif x == 'T' and y == 'S':
                d = tube_slab_loss(tube_radius(a), 1-c)
            else:
                d = 0.
            values.append(d)
    return min(values)


def compatible_chain(volumes):
    """Find consistent phase choices for a chain of volumes <=1/2.

    Chosen states are propagated, so different endpoint alternatives cannot
    be used inconsistently for the same level.
    """
    if not volumes or not all(0 < x <= .5 for x in volumes):
        raise ValueError('Use nonempty volumes in (0,1/2].')
    if any(a >= b for a,b in zip(volumes, volumes[1:])):
        raise ValueError('Volumes must increase strictly.')
    paths = {t:[t] for t in small_types(volumes[0])}
    for a,b in zip(volumes, volumes[1:]):
        new = {}
        for y in small_types(b):
            for x,path in paths.items():
                if chosen_small_defect(a,b,x,y) <= 1e-13:
                    new[y] = path+[y]
                    break
        paths = new
    return next(iter(paths.values()), None)


def shoot(lam, volume):
    """Natural-at-zero model solution g(volume), normalized by g(0)=1."""
    k = math.sqrt(lam)
    if volume <= ALPHA:
        r = ball_radius(volume)
        return math.sin(k*r)/(k*r)
    r0 = 1/3
    # q = I(s)^2 g'(s); on the spherical branch q = 4*pi*r^2*h'(r).
    state = [math.sin(k*r0)/(k*r0),
             4*PI*(r0*math.cos(k*r0)-math.sin(k*r0)/k)]
    cuts = [ALPHA] + [s for s in [BETA,1-BETA,1-ALPHA] if ALPHA < s < volume] + [volume]
    for left,right in zip(cuts,cuts[1:]):
        def rhs(s,y):
            return [y[1]/profile(s)**2, -lam*y[0]]
        sol = solve_ivp(rhs,(left,right),state,rtol=2e-10,atol=2e-12,
                        max_step=(right-left)/12)
        if not sol.success:
            raise RuntimeError(sol.message)
        state = sol.y[:,-1]
    return float(state[0])


def model_eigenvalue(volume):
    if volume <= ALPHA:
        return PI**2/ball_radius(volume)**2
    # The model's first eigenvalue is below the alpha eigenvalue.
    # Scan from zero to locate the first change of sign, not a higher root.
    grid = np.linspace(1e-7, 9*PI**2, 161)
    left = float(grid[0]); fleft = shoot(left, volume)
    for right in grid[1:]:
        right = float(right); fright = shoot(right,volume)
        if fleft*fright <= 0:
            return brentq(lambda x: shoot(x,volume),left,right,xtol=2e-10)
        left,fleft = right,fright
    raise RuntimeError('No first model root found.')


def main():
    # Symbolic checks for the exact example, phase slopes, and quadratic bound.
    p = sp.pi
    aa = 9*p/250; bb = p/16
    exact_d = 11*sp.sqrt(11)*p/6000
    symbolic = {}
    symbolic['example_defect'] = bool(sp.simplify(
        4*p/3*(sp.Rational(3,10)**2-sp.Rational(1,4)**2)**sp.Rational(3,2)
        - exact_d) == 0)
    v = sp.symbols('v',positive=True)
    fball=(36*p)**sp.Rational(1,3)*v**sp.Rational(2,3)
    ftube=2*sp.sqrt(p*v)
    symbolic['alpha_slopes'] = [str(sp.simplify(sp.diff(f,v).subs(v,4*p/81)))
                                for f in [fball,ftube]]
    symbolic['beta_slopes'] = [str(sp.simplify(sp.diff(ftube,v).subs(v,1/p))), '0']
    x,y,c,d=sp.symbols('x y c d',positive=True)
    symbolic['weighted_square_identity'] = bool(sp.simplify(
        c*x*x+d*y*y-c*d/(c+d)*(x+y)**2-(c*x-d*y)**2/(c+d)) == 0)
    assert symbolic['example_defect'] and symbolic['weighted_square_identity']
    assert symbolic['alpha_slopes'] == ['6','9/2']
    assert symbolic['beta_slopes'] == ['pi','0']

    # Integrate independent cross-section expressions to check the formulas.
    a=float(aa); b=float(bb); r=.3; R=.25
    captured_bt = quad(lambda z: PI*min(R*R,max(r*r-z*z,0)), -r,r,
                       points=[-math.sqrt(r*r-R*R),math.sqrt(r*r-R*R)],epsabs=1e-12)[0]
    r_bs=.3; b_bs=.4
    captured_bs=quad(lambda z: PI*(r_bs*r_bs-z*z),-b_bs/2,b_bs/2,epsabs=1e-12)[0]
    R_ts=.3; b_ts=.4
    captured_ts=quad(lambda z:2*math.sqrt(R_ts*R_ts-z*z),-b_ts/2,b_ts/2,epsabs=1e-12)[0]
    integration_errors = {
        'ball_tube': abs((a-captured_bt)-defect(a,b)),
        'ball_slab': abs((4*PI*r_bs**3/3-captured_bs)-ball_slab_loss(r_bs,b_bs)),
        'tube_slab': abs((PI*R_ts**2-captured_ts)-tube_slab_loss(R_ts,b_ts))}
    assert max(integration_errors.values()) < 1e-10
    rng=np.random.default_rng(20261130)
    complement_errors=[]
    for _ in range(300):
        a0,b0=sorted(rng.uniform(.001,.999,2))
        d0=defect(a0,b0)
        assert -1e-12 <= d0 <= min(a0,1-b0)+1e-12
        complement_errors.append(abs(d0-defect(1-b0,1-a0)))
    assert max(complement_errors)<1e-12
    # At the phase tie, pairwise adjacent choices cannot be selected afresh.
    assert compatible_chain([ALPHA-.001,ALPHA,ALPHA+.001]) is None
    assert compatible_chain([.02,.04,.08]) == ['B','B','B']

    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                         'axes.spines.top':False,'axes.spines.right':False,
                         'savefig.bbox':'tight'})
    n=310
    xs=np.linspace(.002,.498,n)
    heat=np.full((n,n),np.nan)
    for i,b0 in enumerate(xs):
        for j,a0 in enumerate(xs):
            if a0 < b0:
                heat[i,j]=defect(float(a0),float(b0))/a0
    fig,ax=plt.subplots(figsize=(7.2,5.7))
    im=ax.imshow(heat,origin='lower',extent=[xs[0],xs[-1],xs[0],xs[-1]],
                 cmap='magma_r',vmin=0,vmax=.5,aspect='equal',interpolation='nearest')
    for t,label in [(ALPHA,r'$\alpha=4\pi/81$'),(BETA,r'$\beta=1/\pi$')]:
        ax.axvline(t,color='#637080',ls=':',lw=.9)
        ax.axhline(t,color='#637080',ls=':',lw=.9)
        ax.text(t+.005,.486,label,rotation=90,va='top',fontsize=8)
    ax.plot([0,.5],[0,.5],color='#9aabb7',lw=.8)
    ax.set(xlim=(0,.5),ylim=(0,.5),xlabel='Inner volume a',ylabel='Outer volume b',
           title='Optimal shapes need not fit inside one another')
    cb=fig.colorbar(im,ax=ax,pad=.035)
    cb.set_label('Minimum fraction outside: D(a,b) / a')
    fig.savefig(FIG/'compatibility_map.pdf')
    fig.savefig(FIG/'compatibility_map.png',dpi=180)
    plt.close(fig)

    fig,ax=plt.subplots(figsize=(6.2,4.9))
    ax.add_patch(Rectangle((-.5,-.25),1,.5,facecolor='#d6e9f5',edgecolor='#307da8',lw=1.5))
    ax.add_patch(Circle((0,0),.3,facecolor='#e6a15a',alpha=.6,edgecolor='#9b4b0b',lw=1.8))
    ax.axhline(.25,color='#307da8',ls='--',lw=.9)
    ax.axhline(-.25,color='#307da8',ls='--',lw=.9)
    ax.annotate('Inner optimal ball: radius 0.30',xy=(.15,.26),xytext=(-.47,.42),
                arrowprops={'arrowstyle':'->','color':'#9b4b0b'},color='#8a420d',fontsize=9)
    ax.annotate('Outer optimal tube: radius 0.25',xy=(.4,-.25),xytext=(-.47,-.43),
                arrowprops={'arrowstyle':'->','color':'#307da8'},color='#225c7b',fontsize=9)
    ax.set(xlim=(-.52,.52),ylim=(-.5,.5),xlabel='Tube axis (periodic)',ylabel='Transverse coordinate',
           title='Central planar section of the exact example')
    ax.set_aspect('equal')
    fig.savefig(FIG/'exact_example.pdf')
    fig.savefig(FIG/'exact_example.png',dpi=180)
    plt.close(fig)

    # Model values are numerical illustrations, not numerical values of Lambda.
    vols=[.10,ALPHA,.17,.20,.25,.30,.35,.40,.45,.50]
    j0=float(jn_zeros(0,1)[0])
    spectrum=[]
    for V in vols:
        ev=model_eigenvalue(V)
        trial={'ball':PI**2/ball_radius(V)**2,
               'tube':j0*j0*PI/V,'slab':PI*PI/(V*V)}
        assert ev <= min(trial.values())+1e-7
        spectrum.append({'volume':V,'model_eigenvalue':ev,
                         'trial_upper_bound':min(trial.values()),'trial_shapes':trial})
    fig,ax=plt.subplots(figsize=(7.0,4.3))
    vv=[s['volume'] for s in spectrum]
    ee=[s['model_eigenvalue'] for s in spectrum]
    uu=[s['trial_upper_bound'] for s in spectrum]
    ax.plot(vv,ee,'o-',color='#267e9b',lw=1.8,ms=4,label=r'Profile model $\lambda_{I,2}(V)$')
    ax.plot(vv,uu,'s--',color='#ba6a29',lw=1.5,ms=3,label='Best of ball, tube, slab trials (upper bound)')
    ax.fill_between(vv,ee,uu,color='#cfdfdd',alpha=.5)
    ax.axvline(ALPHA,color='#6b7280',ls=':',label=r'Exactness threshold $4\pi/81$')
    ax.set(xlabel='Allowed nonzero volume V',ylabel='Rayleigh quotient',
           title='A strict relaxation after the first geometric transition')
    ax.legend(frameon=False,fontsize=8)
    fig.savefig(FIG/'spectral_relaxation.pdf')
    fig.savefig(FIG/'spectral_relaxation.png',dpi=180)
    plt.close(fig)

    # First-order prediction is exact analytically; branch differences verify it numerically.
    branch=lambda v: [(36*PI)**(1/3)*v**(2/3),2*math.sqrt(PI*v),2.]
    transition_checks=[]
    for v0,branches,slope in [(ALPHA,(0,1),1.5),(BETA,(1,2),PI)]:
        for eps in [1e-3,1e-4,1e-5]:
            a0,b0=v0-eps,v0+eps
            common=min(branch(a0)[k]+branch(b0)[k] for k in branches)
            transition_checks.append({'transition':v0,'epsilon':eps,
                                      'common_branch_excess_over_epsilon':(common-profile(a0)-profile(b0))/eps,
                                      'proved_limit':slope})
    report={
        'status':'Checks of formulas and numerical illustrations; not a formal proof checker.',
        'symbolic_checks':symbolic,'quadrature_absolute_errors':integration_errors,
        'random_complement_symmetry_max_error':max(complement_errors),
        'example':{'a':float(aa),'b':float(bb),'exact_defect':'11*sqrt(11)*pi/6000',
                   'defect':float(exact_d),'fraction_of_inner_volume':float(exact_d/aa)},
        'spectrum':spectrum,'transition_branch_checks':transition_checks,
        'limitations':['No numerical value is supplied for the global perimeter stability constants.',
                       'The genuine spectral minimum above alpha is not computed.',
                       'No novelty claim is verified by these checks.']}
    (RESULTS/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    (RESULTS/'spectral_table.csv').write_text(
        'volume,profile_model_eigenvalue,trial_upper_bound\n'+''.join(
        f"{s['volume']:.12g},{s['model_eigenvalue']:.12g},{s['trial_upper_bound']:.12g}\n" for s in spectrum))
    print(json.dumps({'symbolic_checks':symbolic,'quadrature_errors':integration_errors,
                      'example':report['example'],'spectrum':spectrum,'figures':6},indent=2))


if __name__=='__main__':
    main()
