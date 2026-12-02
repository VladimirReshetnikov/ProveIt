#!/usr/bin/env python3
"""Reproduce exact certificates and figures for the tensor allocation manuscript.

The symbolic identities are exact mathematical checks. Floating-point experiments
are diagnostics, never substitutes for the proofs. This program does not generate
the large integral crossing tensors supplied by the imported theorem.
"""
from pathlib import Path
import argparse
import json
import math
import platform
import numpy as np
import sympy as sp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificates'
FIG = ROOT / 'figures'
NAVY, TEAL, ORANGE = '#18324A', '#087E8B', '#C66A25'


def perron(a, b, c):
    M = np.array([[0., a, b], [a, 0., c], [b, c, 0.]])
    rho = float(np.linalg.eigvalsh(M)[-1])
    q = a * b * c / rho
    lengths = np.array([a, b, c], dtype=float)
    G = np.diag(lengths**2 + q) - q * np.ones((3, 3))
    h = 1 / (lengths**2 + q)
    D = h[0]*h[1] + h[0]*h[2] + h[1]*h[2]
    lam = np.array([(1-h[1]*h[2]/D)/2,
                    (1-h[0]*h[2]/D)/2,
                    (1-h[0]*h[1]/D)/2])
    s = math.sqrt(b*b - q*q/(a*a))
    V = np.array([[a, 0.], [-q/a, s],
                  [-q/a, -q*(1+q/(a*a))/s]])
    W = sum(math.sqrt(2-2*q/(lengths[i]*lengths[j]))
            for i in range(3) for j in range(i+1, 3))
    templates = []
    for j in range(3):
        other = [lengths[i] for i in range(3) if i != j]
        z, x, y = lengths[j], *other
        R = (z+math.sqrt(z*z+4*(x*x+y*y)))/2
        Gc = math.sqrt((x+y)**2+z*z)
        templates.append({'attached_rate': float(z), 'curved': float(R),
                          'grouped': float(Gc), 'best': float(min(R, Gc))})
    return dict(rho=rho, q=q, gram=G, kernel=h, dual=lam, vectors=V,
                width=W, templates=templates)


def exact_certificates():
    a, b, c, q = sp.symbols('a b c q', positive=True)
    S = a*a+b*b+c*c
    G = sp.Matrix([[a*a, -q, -q], [-q, b*b, -q], [-q, -q, c*c]])
    det_expected = a*a*b*b*c*c-S*q*q-2*q**3
    assert sp.expand(G.det()-det_expected) == 0
    z = sp.symbols('z')
    adjacency = sp.Matrix([[0,a,b],[a,0,c],[b,c,0]])
    assert sp.expand(adjacency.charpoly(z).as_expr()-(z**3-S*z-2*a*b*c)) == 0
    R = sp.symbols('R')
    polynomial = R**3-S*R-2*a*b*c
    # R_c^2-cR_c=a^2+b^2.
    assert sp.rem(polynomial-c*(a-b)**2, R**2-c*R-a*a-b*b, R) == 0
    # G_c^2=(a+b)^2+c^2.
    assert sp.rem(polynomial-2*a*b*(R-c), R**2-(a+b)**2-c*c, R) == 0

    u, v, A = sp.symbols('u v A', positive=True)
    h = A-v
    k2 = 4*u*u-h*h
    B2 = 4*u*u+v*v-(A-v)**2
    assert sp.expand(h*h+k2-4*u*u) == 0
    assert sp.expand(k2+v*v-B2) == 0
    assert sp.expand(h+v-A) == 0
    Q, x, y = sp.symbols('Q x y', positive=True)
    assert sp.expand((x*x-Q)+(y*y-Q)-(x*x+y*y-2*Q)) == 0

    # An exact, fully unequal certificate: rates (2,9,12), Perron root 16.
    vals = [sp.Integer(2), sp.Integer(9), sp.Integer(12)]
    rho0, q0 = sp.Integer(16), sp.Rational(27,2)
    G0 = sp.diag(*[v*v+q0 for v in vals])-q0*sp.ones(3)
    h0 = sp.Matrix([1/(v*v+q0) for v in vals])
    D0 = sum(h0[i]*h0[j] for i in range(3) for j in range(i+1,3))
    lam = [(1-h0[j]*h0[k]/D0)/2
           for i,j,k in [(0,1,2),(1,0,2),(2,0,1)]]
    V = sp.Matrix([[2,0],[-sp.Rational(27,4),9*sp.sqrt(7)/4],
                    [-sp.Rational(27,4),-15*sp.sqrt(7)/4]])
    assert sp.simplify(V*V.T-G0) == sp.zeros(3)
    assert G0*h0 == sp.zeros(3,1)
    assert G0.det() == 0 and G0.rank() == 2
    assert all(l > 0 for l in lam) and sum(lam) == 1
    signed = sp.ones(3,3)-2*sp.eye(3)
    assert all(sp.simplify((signed*V)[i,:].dot((signed*V)[i,:])) == 256
               for i in range(3))
    g12,g13,g23 = sp.symbols('g12 g13 g23')
    Gtest = sp.Matrix([[4,g12,g13],[g12,81,g23],[g13,g23,144]])
    p2 = [sp.expand((signed[i,:]*Gtest*signed[i,:].T)[0]) for i in range(3)]
    assert sp.simplify(sum(lam[i]*p2[i] for i in range(3))
                       -(256-(h0.T*Gtest*h0)[0]/D0)) == 0
    certificate = {
        'status': 'all exact symbolic assertions passed',
        'identities': ['Gram determinant', 'weighted-triangle characteristic polynomial',
                       'curved fusion polynomial residual', 'grouped fusion polynomial residual',
                       'three-type boundary energy identities', 'exact example primal certificate',
                       'exact example dual certificate'],
        'example': {'rates': [2,9,12], 'rho':16, 'q':str(q0),
                    'gram':[[str(x) for x in G0.row(i)] for i in range(3)],
                    'vectors':[[str(x) for x in V.row(i)] for i in range(3)],
                    'kernel': [str(x) for x in h0], 'dual_weights':[str(x) for x in lam],
                    'best_template': '1 + sqrt(226)',
                    'gap': 'sqrt(226) - 15'},
        'construction_plans': [
            {'name':'three allowed types', 'rates':[1,1,1],
             'preferred_budgets':['sqrt(11)/2','sqrt(11)/2','5/2'],
             'first_crossing_outputs':['3/2','sqrt(7)/2'],
             'first_shift':'1/4',
             'route_first_branch':'3/2 + 1 = 5/2 on type Gamma_3',
             'second_crossing_outputs':['sqrt(11)/2','sqrt(11)/2'],
             'ordinary_type':'absent'},
            {'name':'six wires, two classes', 'rates':[1]*6,
             'class_sizes':[16,16], 'budgets':['sqrt(7)','sqrt(5)'],
             'first_crossing_outputs':['sqrt(3)','1'],
             'remaining_fusions':'four levels of balanced fusion, doubling the cut types at each level',
             'final_squared_rates':[7,5]}],
        'scope':'Certificates check algebra and exponent plans; no full crossing arrays or Lean proof.'
    }
    return certificate


def numerical_diagnostics():
    rng = np.random.default_rng(20261201)
    max_primal_error, max_dual_error, max_violation = 0., 0., 0.
    samples = 200
    for _ in range(samples):
        rates = np.exp(rng.uniform(-1., 1., size=3))
        p = perron(*rates)
        V = p['vectors']
        primal = np.ones((3,3))-2*np.eye(3)
        max_primal_error = max(max_primal_error,
            float(np.max(np.abs(np.sum((primal@V)**2,axis=1)-p['rho']**2))))
        Z = rng.normal(size=(3,4))
        Z *= rates[:,None]/np.linalg.norm(Z,axis=1)[:,None]
        G = Z@Z.T
        P2 = np.einsum('ij,jk,ik->i',primal,G,primal)
        h = p['kernel']; D = h[0]*h[1]+h[0]*h[2]+h[1]*h[2]
        lhs = p['dual']@P2
        rhs = p['rho']**2-h@G@h/D
        max_dual_error=max(max_dual_error,abs(float(lhs-rhs)))
        max_violation=max(max_violation,float(min(P2)-p['rho']**2))
    assert max_primal_error < 1e-8 and max_dual_error < 1e-8
    assert max_violation < 1e-8
    return {'samples':samples, 'seed':20261201,
            'maximum_primal_residual':max_primal_error,
            'maximum_dual_residual':max_dual_error,
            'maximum_sampled_bound_violation':max_violation,
            'scope':'floating-point diagnostics, not a proof'}


def figures():
    plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
                         'axes.spines.top':False,'axes.spines.right':False,
                         'axes.labelcolor':NAVY,'text.color':NAVY,
                         'axes.edgecolor':'#667784','savefig.bbox':'tight'})
    fig, axes=plt.subplots(1,2,figsize=(10.7,4.0),constrained_layout=True)
    ax=axes[0]
    x=np.linspace(0,3.0,601)
    y=np.where(x<=1,math.sqrt(5),np.sqrt(5-(x-1)**2))
    ax.fill_between(x,y,3.05,color=TEAL,alpha=.12)
    ax.axvspan(3,3.3,color=TEAL,alpha=.12)
    ax.plot(x,y,color=TEAL,lw=2.3)
    ax.plot([3,3.3],[0,0],color=TEAL,lw=2.3)
    ax.plot(3,1,'o',mfc='white',mec=TEAL,ms=7)
    ax.plot(3,0,'o',color=TEAL,ms=6,clip_on=False)
    ax.plot(2,2,'o',color=ORANGE,ms=5)
    ax.annotate('known equal-budget point',(2,2),(1.2,2.65),
                arrowprops={'arrowstyle':'-','color':ORANGE},fontsize=8,color=ORANGE)
    ax.text(.20,2.32,'plateau',fontsize=9)
    ax.set(xlim=(0,3.3),ylim=(0,3.05),xlabel='Distinguished exponent a',
           ylabel='Minimum other exponent b',title='Three allowed types: u = v = 1')
    ax.grid(alpha=.15)
    ax=axes[1]
    T=math.sqrt(8)
    x=np.linspace(0,T,601)
    y=np.where(x<=2,T,np.sqrt(12-x*x))
    ax.fill_between(x,y,3.1,color=TEAL,alpha=.12)
    ax.axvspan(T,3.25,color=TEAL,alpha=.12)
    ax.plot(x,y,color=TEAL,lw=2.3)
    ax.plot([T,3.25],[0,0],color=TEAL,lw=2.3)
    ax.plot(T,2,'o',mfc='white',mec=TEAL,ms=7)
    ax.plot(T,0,'o',color=TEAL,ms=6,clip_on=False)
    ax.plot(math.sqrt(7),math.sqrt(5),'o',color=ORANGE,ms=5)
    ax.annotate(r'$(\sqrt{7},\sqrt{5})$',(math.sqrt(7),math.sqrt(5)),
                (1.15,1.65),arrowprops={'arrowstyle':'-','color':ORANGE},color=ORANGE)
    ax.set(xlim=(0,3.25),ylim=(0,3.1),xlabel='Agreeing-class exponent a',
           ylabel='Minimum disagreeing-class exponent b',
           title='Six wires: 16 types in each class')
    ax.grid(alpha=.15)
    fig.savefig(FIG/'allocation_frontiers.pdf')
    fig.savefig(FIG/'allocation_frontiers.png',dpi=180)
    plt.close(fig)

    p=perron(2,9,12)
    fig,axes=plt.subplots(1,2,figsize=(10.7,4.0),constrained_layout=True)
    ax=axes[0]
    V=p['vectors']; U=V/np.array([2,9,12])[:,None]
    P=np.vstack([U,-U]); P=P[np.argsort(np.arctan2(P[:,1],P[:,0]))]
    ax.fill(P[:,0],P[:,1],color=TEAL,alpha=.10)
    ax.plot(np.r_[P[:,0],P[0,0]],np.r_[P[:,1],P[0,1]],color=TEAL,lw=1)
    for i,(u,col) in enumerate(zip(U,[NAVY,TEAL,ORANGE])):
        ax.plot([-u[0],u[0]],[-u[1],u[1]],color=col,lw=1.6)
        ax.scatter([u[0],-u[0]],[u[1],-u[1]],color=col,s=25,zorder=3)
        ax.text(u[0]*1.12,u[1]*1.12,f'$x_{i+1}$',color=col,ha='center',va='center')
    ax.set_aspect('equal'); ax.set_xlim(-1.3,1.3);ax.set_ylim(-1.25,1.25)
    ax.axis('off');ax.set_title('Optimal terminals for rates (2, 9, 12)')
    ax.text(0,-1.24,r'Unique Gram geometry; exact bound $\rho=16$',ha='center',fontsize=9)
    ax=axes[1]
    data=perron(1,2,3)
    values=[data['rho']]+[t['best'] for t in data['templates']]
    labels=['Geometric optimum']+[f'Attach rate {int(t["attached_rate"])} last'
                                 for t in data['templates']]
    yy=np.arange(len(values))[::-1]
    for j,(val,y) in enumerate(zip(values,yy)):
        ax.plot(val,y,'o',color=TEAL if j==0 else ORANGE,ms=7)
        ax.annotate(f'{val:.6f}',(val,y),xytext=(5,5),textcoords='offset points',fontsize=8)
    ax.axvline(data['rho'],color=TEAL,ls=':',alpha=.7)
    ax.set_yticks(yy,labels)
    ax.set_xlim(min(values)-.012,max(values)+.035)
    ax.set_ylim(-.5,len(values)-.4)
    ax.set_xlabel('Common exponent (detail view)')
    ax.set_title('Unequal rates (1, 2, 3): a genuine open gap')
    ax.grid(axis='x',alpha=.15)
    fig.savefig(FIG/'perron_geometry.pdf')
    fig.savefig(FIG/'perron_geometry.png',dpi=180)
    plt.close(fig)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--no-figures',action='store_true')
    args=parser.parse_args()
    CERT.mkdir(parents=True,exist_ok=True); FIG.mkdir(parents=True,exist_ok=True)
    exact=exact_certificates()
    diagnostic=numerical_diagnostics()
    examples=[]
    for rates in [(1,1,1),(1,2,3),(2,9,12),(1,2,100)]:
        p=perron(*rates)
        examples.append({'rates':rates,'rho':p['rho'],'q':p['q'],'width':p['width'],
                         'gram':p['gram'].tolist(),'dual':p['dual'].tolist(),
                         'templates':p['templates']})
    (CERT/'exact_checks.json').write_text(json.dumps(exact,indent=2)+'\n')
    (CERT/'numerical_diagnostics.json').write_text(json.dumps(diagnostic,indent=2)+'\n')
    (CERT/'examples.json').write_text(json.dumps(examples,indent=2)+'\n')
    versions={'python':platform.python_version(),'numpy':np.__version__,
              'sympy':sp.__version__,'matplotlib':matplotlib.__version__}
    (CERT/'runtime_versions.json').write_text(json.dumps(versions,indent=2)+'\n')
    if not args.no_figures: figures()
    print(json.dumps({'exact_status':exact['status'],'diagnostics':diagnostic,
                      'figures_written':not args.no_figures},indent=2))


if __name__=='__main__': main()
