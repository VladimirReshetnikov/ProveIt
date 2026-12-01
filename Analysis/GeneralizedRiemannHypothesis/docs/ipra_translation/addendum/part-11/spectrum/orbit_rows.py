"""Feed the squarefree derivative identity into the marked quotient rule."""
from itertools import permutations
from orbits import certificate, product_poly, add, divide, trim, require, x_power_minus_one

def derivative(a, p):
    return trim([i*x % p for i,x in enumerate(a)][1:])

def scale(a, c, p):
    return trim([c*x % p for x in a])

def bezout_from_complement(g, h, c, s, p):
    # The master polynomial is g*h*c = T^s-1. Invert only s modulo p.
    b = product_poly(h, c, p)
    t_over_s = (0, pow(s,-1,p))
    u = add(product_poly(t_over_s, derivative(b,p), p),scale(b,-1,p),p)
    v = product_poly(t_over_s,product_poly(derivative(g,p),c,p),p)
    check = lambda u,v: add(product_poly(u,g,p),product_poly(v,h,p),p)==(1,)
    require(check(u,v), 'Euler identity')
    q,u = divide(u,h,p)
    v = add(v,product_poly(q,g,p),p)
    require(check(u,v) and len(u)<len(h) and len(v)<len(g), 'short Bezout row')
    return u,v

def main():
    total=0
    for m,p in [(84,2),(26,3),(31,5),(65,2),(45,2),(10,7),(63,2)]:
        s,_,_,labels,_=certificate(m,p)
        master=x_power_minus_one(s,p)
        count=0
        for g,h in permutations(sorted(labels),2):
            c,r=divide(master,product_poly(g,h,p),p)
            require(not r,'master complement')
            bezout_from_complement(g,h,c,s,p)
            count+=1
        print(f'p={p}, m={m}, radical degree={s}, short rows={count}')
        total+=count
    print(f'{total} ordered pairs; every original and degree-reduced identity passed.')

if __name__=='__main__':
    main()
