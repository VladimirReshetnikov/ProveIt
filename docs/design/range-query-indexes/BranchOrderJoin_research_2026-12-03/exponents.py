"""Reproduce the conditional exponent calculations (no external packages)."""
import csv
import math
from pathlib import Path


def w_rect(x, y, z):
    x,y,z=sorted((x,y,z),reverse=True)
    if z==0:
        return x+y
    return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)


def full_shape(beta):
    if beta<=5/8:
        return beta+0.5, None
    sigma=(beta+0.5+math.sqrt((beta+0.5)**2-0.5))/4
    return 1+beta-sigma,sigma


def square(beta,omega):
    # A sufficient bound, attained by splitting the inner dimension into m-sized panels.
    threshold=(omega-1)/2
    if beta<=threshold:
        return beta+0.5, None
    sigma=(1+beta-(omega-1)/2)/2
    return 1+beta-sigma,sigma


def general(beta,rho,steps=20000):
    # min over admissible t exponent, plus the point-replay option.
    best=(beta+0.5,None)
    for i in range(steps+1):
        sigma=beta*i/steps
        cost=max(1+beta-sigma,w_rect(rho,sigma,0.5),rho+0.5)
        if cost<best[0]:
            best=cost,sigma
    return best


def main():
    print('Dense commit:')
    for name,w in [('classical',3),('Strassen',math.log2(7)),('published square benchmark',2.371177),('catalog square',2.25)]:
        v,s=square(1,w)
        print(f'  {name:28s} {v:.9f}')
    v,s=full_shape(1)
    print(f'  catalog rectangular           {v:.9f}, sigma={s:.9f}')
    print(f'  (13-sqrt(7))/8                {(13-math.sqrt(7))/8:.9f}')
    print(f'  retained table exponent       1.000000000')
    print(f'  rectangular scratch exponent {s+0.5:.9f}')
    assert abs(v-(13-math.sqrt(7))/8)<1e-12
    assert abs(full_shape(0.625)[0]-1.125)<1e-12
    rows=[]
    for beta in [0.5,0.625,0.7,0.75,0.8,0.9,1.0]:
        v,s=full_shape(beta)
        a,ss=square(beta,2.25)
        g,gs=general(beta,0.5)
        assert abs(v-g)<0.00015,(beta,v,g)
        rows.append([beta,beta+0.5,a,v,'' if s is None else s])
    path=Path(__file__).with_name('exponents.csv')
    with path.open('w',newline='') as f:
        wr=csv.writer(f);wr.writerow(['beta','replay','square_9_4','rectangular','inner_exponent']);wr.writerows(rows)
    v,s=general(0.75,0.25)
    print(f'Localized batch beta=.75, rho=.25: exponent {v:.9f}, sigma {s:.9f}')
    assert abs(v-1.125)<0.00015
    print('Exponent checks passed.')

if __name__=='__main__': main()
