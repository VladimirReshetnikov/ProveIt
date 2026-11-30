"""Exhaust the unit residues modulo p and p^2 in small unramified CM examples."""
def mul(x,y,m,c):
    a,b = x
    d,e = y
    return ((a*d-c*b*e)%m,(a*e+b*d+b*e)%m)


def power(x,j,m,c):
    r=(1,0)
    while j:
        if j%2:
            r=mul(r,x,m,c)
        x=mul(x,x,m,c)
        j//=2
    return r


def check_inert(p,c):
    residues=[(a,b) for a in range(p) for b in range(p) if a or b]
    assert not any((r*r-r+c)%p==0 for r in range(p))
    for j in range(1,2*p*p+3):
        def unit_difference(x,m):
            a,b=x
            a1,b1=power(x,j,m,c)
            return (a1-a*a-a*b-c*b*b)%m,b1%m
        resonance=(j-p-1)%(p*p-1)==0
        assert all(unit_difference(x,p)==(0,0) for x in residues)==resonance
        if resonance:
            assert any(unit_difference((1+p*a,p*b),p*p)!=(0,0) for a,b in residues)


def check_split(p,c):
    t1,t2=[i for i in range(p) if (i*i-i+c)%p==0]
    b=pow(t2-t1,-1,p)
    a=(1-b*t1)%p
    for j in range(1,2*p*p+3):
        z,zz=power((a,b),j,p,c)
        assert (z+t1*zz-a*a-a*b-c*b*b)%p==p-1


if __name__=='__main__':
    for d,p in [(7,3),(7,5),(11,7),(23,5)]:
        check_inert(p,(d+1)//4)
    for d,p in [(7,11),(11,3),(23,13)]:
        check_split(p,(d+1)//4)
    print('split and inert residue assertions checked in seven quadratic-field/prime pairs')
