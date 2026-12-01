#!/usr/bin/env python3
"""Exact independent checks for the centered two-atom Brenier block.

Uses rational polygon clipping and polygon first moments, rather than
numerical quadrature. These checks verify the displayed formulas on rational
instances; they do not replace the symbolic proof in the paper.
"""
from fractions import Fraction as F
import json
import math
import random

SQUARE = [(F(-1),F(-1)),(F(1),F(-1)),(F(1),F(1)),(F(-1),F(1))]

def clip_halfplane(poly, nx, ny, threshold, inside=True):
    if not poly:
        return []
    def sign(pt):
        z=nx*pt[0]+ny*pt[1]-threshold
        return z if inside else -z
    out=[]
    for x,y in zip(poly,poly[1:]+poly[:1]):
        fx,fy=sign(x),sign(y)
        ix,iy=fx>=0,fy>=0
        if ix:
            out.append(x)
        if ix != iy:
            t=fx/(fx-fy)
            out.append((x[0]+t*(y[0]-x[0]),x[1]+t*(y[1]-x[1])))
    return out

def clip(poly, b, threshold, inside=True):
    return clip_halfplane(poly,F(1),b,threshold,inside)

def moments(poly):
    if not poly:
        return F(0),F(0),F(0)
    area=mx=my=F(0)
    for x,y in zip(poly,poly[1:]+poly[:1]):
        z=x[0]*y[1]-y[0]*x[1]
        area+=z
        mx+=(x[0]+y[0])*z
        my+=(x[1]+y[1])*z
    # Normalize by area of source square, 4.
    return area/8,mx/24,my/24

def cell(a,b):
    return clip(SQUARE,b,1-2*a)

def map_l2_squared(a,b,c):
    total=F(0)
    for ib in [False,True]:
        for ic in [False,True]:
            poly=clip(clip(SQUARE,b,1-2*a,ib),c,1-2*a,ic)
            mass,_,_=moments(poly)
            zb=F(int(ib))-a
            zc=F(int(ic))-a
            dx=zb-zc
            dy=b*zb-c*zc
            total+=mass*(dx*dx+dy*dy)
    return total

def transport_cost_squared(a,b,c):
    weights=(1-a,a)
    left=[(-a,-a*b),(1-a,(1-a)*b)]
    right=[(-a,-a*c),(1-a,(1-a)*c)]
    costs=[[sum((left[i][k]-right[j][k])**2 for k in range(2))
            for j in range(2)] for i in range(2)]
    def objective(t):
        plan=((weights[0]-t,t),(t,weights[1]-t))
        return sum(plan[i][j]*costs[i][j] for i in range(2) for j in range(2))
    return min(objective(F(0)),objective(min(weights)))

def regret(a,b,c):
    _,mxb,myb=moments(cell(a,b))
    _,mxc,myc=moments(cell(a,c))
    return 2*((mxb-mxc)+b*(myb-myc))

def check(a,b,c):
    assert 0<a<=F(1,16)
    assert 0<=b<=a and 0<=c<=a
    mass,mx,my=moments(cell(a,b))
    assert mass==a
    assert mx==a*(1-a)-b*b/12
    assert my==b/6
    computed=map_l2_squared(a,b,c)
    claimed=abs(b-c)*(1+b*c)/4+a*(1-a)*(b-c)**2
    assert computed==claimed, (a,b,c,computed,claimed)
    assert transport_cost_squared(a,b,c)==a*(1-a)*(b-c)**2
    assert regret(a,b,c)==(b-c)**2/6

def frontier_regions(a,tau):
    """Exact polygon decomposition of the clipped midpoint construction.

    On a horizontal strip h(y)=alpha*y+beta. Then
    A={x+alpha*y>1-2a-beta} and
    B={x+(a-alpha)*y>1-2a+beta}.
    """
    strips=[
        (F(-1),-tau,F(0),-a*tau/2),
        (-tau,tau,a/2,F(0)),
        (tau,F(1),F(0),a*tau/2),
    ]
    result=[]
    for low,high,alpha,beta in strips:
        if low==high:
            continue
        band=clip_halfplane(SQUARE,F(0),F(1),low)
        band=clip_halfplane(band,F(0),F(1),high,False)
        for ia in [False,True]:
            for ib in [False,True]:
                poly=clip(clip(band,alpha,1-2*a-beta,ia),
                          a-alpha,1-2*a+beta,ib)
                result.append((ia,ib,poly))
    return result

def verify_frontier(a,tau):
    assert F(0)<=tau<=F(1)
    mass_a=mass_b=mismatch=F(0)
    mxa=mya=mxb=myb=norm2=F(0)
    for ia,ib,poly in frontier_regions(a,tau):
        mass,mx,my=moments(poly)
        if ia:
            mass_a+=mass
            mxa+=mx
            mya+=my
        if ib:
            mass_b+=mass
            mxb+=mx
            myb+=my
        if ia != ib:
            mismatch+=mass
        # Endpoint output vectors: (I_A-a)e1, (I_B-a)(e1+a e2).
        dx=F(int(ia))-F(int(ib))
        dy=-a*(F(int(ib))-a)
        norm2+=mass*(dx*dx+dy*dy)
    assert mass_a==a and mass_b==a
    _,mx0,my0=moments(cell(a,F(0)))
    _,mx1,my1=moments(cell(a,a))
    excess_a=2*(mx0-mxa)
    excess_b=2*((mx1-mxb)+a*(my1-myb))
    claimed_excess=a*a*tau*tau*(3-2*tau)/24
    assert excess_a==claimed_excess
    assert excess_b==claimed_excess
    assert mismatch==a*(1-tau)**2/4
    assert norm2==mismatch+a**3*(1-a)
    return {
        "a":str(a),"tau":str(tau),
        "exact_excess_each_endpoint":str(excess_a),
        "normalized_budget_kappa":str(excess_a/(a*a)),
        "exact_mismatch":str(mismatch),
        "exact_map_distance_squared":str(norm2)
    }

def main():
    rng=random.Random(20261201)
    cases=[]
    for j in range(1,5):
        a=F(1,2**(2*j*j+4))
        for ib,ic in [(0,1),(1,0),(0,0),(1,1),(F(1,2),0),(F(1,3),F(2,3))]:
            b,c=a*ib,a*ic
            check(a,b,c)
            cases.append((a,b,c))
    for _ in range(100):
        a=F(rng.randint(1,16),256)
        b=a*F(rng.randint(0,32),32)
        c=a*F(rng.randint(0,32),32)
        check(a,b,c)
        cases.append((a,b,c))
    stages=[]
    duration_sum=F(0)
    action_sum=F(0)
    for j in range(1,9):
        a=F(1,2**(2*j*j+4))
        N=2**(3*j*j-2*j)
        root_a=F(1,2**(j*j+2))
        h=2**j*root_a
        ell=2**j*a*root_a
        duration=2*h+2*N*ell
        duration_sum+=duration
        action=F(6,5)*(1-a)*F(1,2**(2*j))*duration
        action_sum+=action
        jump2=a/4+a**3*(1-a)
        # Guaranteed marked-pulse contribution for p=2, an exact rational.
        lower_v2=2*N*a/4
        stages.append({
            "j":j,
            "a":str(a),
            "pulse_count":str(N),
            "duration":str(duration),
            "exact_sampler_action":str(action),
            "half_pulse_duration":str(ell),
            "exact_map_jump_squared":str(jump2),
            "exact_w2_jump_squared":str(a**3*(1-a)),
            "marked_v2_lower":str(lower_v2),
            "max_midcell_regret":str(a*a/24)
        })
    frontier_cases=[]
    for a in [F(1,64),F(1,32),F(1,16)]:
        for tau in [F(k,16) for k in range(17)]:
            frontier_cases.append(verify_frontier(a,tau))
    report={
        "status":"passed",
        "exact_rational_instances":len(cases),
        "verification":"polygon clipping, first moments, four-region map distance, two-endpoint 2x2 transport LP",
        "duration_sum_first_8":str(duration_sum),
        "duration_sum_first_8_decimal":float(duration_sum),
        "proved_total_duration_upper":"67/96",
        "action_sum_first_8":str(action_sum),
        "action_sum_first_8_decimal":float(action_sum),
        "proved_action_upper":"93/560 < 1/6",
        "sampler_speed_bound_in_stage_j":"(3/2)*2^(-j)",
        "frontier_exact_instances":len(frontier_cases),
        "frontier_scope":"Checks feasibility and displayed geometric formulas; optimality is proved analytically in the paper.",
        "frontier_examples":[frontier_cases[i] for i in [0,8,16]],
        "stages":stages,
        "scope":"Finite exact checks support, and do not replace, the general symbolic proof."
    }
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()

