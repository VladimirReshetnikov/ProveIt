from fractions import Fraction as F

def calc(beta, delta):
    gamma = min(beta, 1-beta/2)
    return gamma, max(1+beta,2-delta*gamma), beta, 2-beta

for name, d in [('Liu C11', F(8373,1000000)), ('AF-F11',F(7,12000))]:
    print(name, 'delta =',d)
    for label,b in [('fastest',F(2,3)),('faster queries',F(1,2)),('storage-oriented',1-d/2)]:
        g,u,q,s = calc(b,d)
        print(f'{label:18s} tile={float(g):.9f} update={float(u):.9f} query={float(q):.9f} words/version={float(s):.9f}')
    assert calc(F(2,3),d)[1]==2-2*d/3
    assert calc(1-d/2,d)[1]==2-d/2
    print('exact fastest update exponent:',calc(F(2,3),d)[1])
