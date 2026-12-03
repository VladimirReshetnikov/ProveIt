"""Deterministic differential/exhaustive and structural tests. Python 3.10+."""
import random
from orbitrope import Atlas,Rope,OrbitPatch


def atlas_tests():
    checks=0
    for D in range(1,9):
        rows=[[((i+2)*(t+1)**2+3*t+i)%12 for t in range(D)] for i in range(3)]
        for B in range(1,D+1):
            A=Atlas(rows,12,B)
            for i in range(3):
                for j in range(3):
                    for a in range(D):
                        for b in range(D):
                            for e in (-1,1):
                                for f in (-1,1):
                                    for n in range(D+1):
                                        expect=sum(rows[i][(a+e*t)%D]*rows[j][(b+f*t)%D] for t in range(n))%12
                                        assert A.product(i,a,e,j,b,f,n)==expect
                                        checks+=1
    print('exhaustive atlas products:',checks)


def rope_tests():
    rng=random.Random(20261203);checks=0;maxratio=0
    for D in (1,2,3,7,16,33,65):
        for m in (2,12,101):
            rows=[[rng.randrange(m) for _ in range(D)] for i in range(4)]
            A=Atlas(rows,m,max(1,D//4));R=Rope(A)
            V=[(R.base(i),r[:]) for i,r in enumerate(rows)]
            for t in range(450):
                x,x0=rng.choice(V);y,y0=rng.choice(V);l=rng.randrange(D+1);n=rng.randrange(D-l+1);r=rng.randrange(D-n+1)
                a,b=rng.randrange(m),rng.randrange(m);op=rng.randrange(7);v=x0[:];before=R.nodes
                if op==0:
                    p=rng.randrange(D);z=R.set(x,p,b);v[p]=b
                elif op==1:
                    i=rng.randrange(4);s=rng.randrange(D);e=rng.choice((-1,1));z=R.paint(x,l,n,i,s,e,a,b)
                    v[l:l+n]=[(a*rows[i][(s+e*t)%D]+b)%m for t in range(n)]
                elif op==2:
                    z=R.affine(x,l,n,a,b);v[l:l+n]=[(a*w+b)%m for w in v[l:l+n]]
                elif op==3:
                    z=R.reverse(x,l,n);v[l:l+n]=v[l:l+n][::-1]
                elif op==4:
                    rev=bool(rng.randrange(2));z=R.copy(x,l,y,r,n,rev);v[l:l+n]=y0[r:r+n][::-1] if rev else y0[r:r+n]
                elif op==5:
                    k=rng.randrange(D);z=R.rotate(x,k);v=v[k:]+v[:k]
                else:z=x
                fresh=R.nodes-before;maxratio=max(maxratio,fresh/max(1,D.bit_length()))
                assert z.n==D and R.flatten(z)==v
                assert R.flatten(x)==x0 and R.flatten(y)==y0
                R.check(z)
                V.append((z,v));checks+=1
                for _ in range(3):
                    w,w0=rng.choice(V);l=rng.randrange(D+1);n=rng.randrange(D-l+1);r=rng.randrange(D-n+1);rev=bool(rng.randrange(2))
                    rhs=w0[r:r+n][::-1] if rev else w0[r:r+n]
                    assert R.dot(z,l,w,r,n,rev)==sum(a*b for a,b in zip(v[l:l+n],rhs))%m
                    assert R.range_moments(z,l,n)==(sum(v[l:l+n])%m,sum(a*a for a in v[l:l+n])%m)
                    checks+=1
    print('branching rope update/query checks:',checks)
    print('max fresh core allocations / bit_length(D) in random updates:',round(maxratio,3))


def patch_tests():
    rng=random.Random(20261204);checks=0
    for D in (1,2,5,17,48,79):
        for m in (2,12,101):
            rows=[[rng.randrange(m) for _ in range(D)] for i in range(3)]
            A=Atlas(rows,m,D);R=Rope(A);P=OrbitPatch(R);V=[(P.base(i),r[:],set()) for i,r in enumerate(rows)]
            for t in range(350):
                x,x0,touch=rng.choice(V);v=x0[:];touch=touch.copy();op=rng.randrange(4)
                if op==0:
                    k=rng.randrange(D);a=rng.randrange(m);z=P.set(x,k,a);v[k]=a;touch.add(P.at(x,k))
                elif op==1:
                    a,b=rng.randrange(m),rng.randrange(m);z=P.affine(x,a,b);v=[(a*w+b)%m for w in v]
                elif op==2:
                    k=rng.randrange(D);z=P.rotate(x,k);v=v[k:]+v[:k]
                else:z=P.reverse(x);v=v[::-1]
                V.append((z,v,touch))
                assert [P.get(z,i) for i in range(D)]==v
                assert R.flatten(P.to_rope(z))==v
                ff=list(R.iter_frag(z.root,0,D));assert len(ff)<=2*len(touch)+1
                assert sum(f.touched for f in ff)==len(touch)
                R.check(z.root);checks+=1
                for _ in range(3):
                    y,y0,yt=rng.choice(V);l=rng.randrange(D+1);n=rng.randrange(D-l+1);r=rng.randrange(D-n+1)
                    ex=list(P.exceptions(z,l,n));assert [i for i,d in ex]==[i for i in range(n) if P.at(z,l+i) in touch]
                    assert all(d==(v[l+i]-P.anchor(z,l+i))%m for i,d in ex)
                    A.reset();ans=P.dot(z,l,y,r,n);assert ans==sum(a*b for a,b in zip(v[l:l+n],y0[r:r+n]))%m
                    if n==D: assert A.calls<=1 and A.scanned==0
                    checks+=1
    print('branching sparse orbit patch checks:',checks)


def long_text_tests():
    rng=random.Random(20261205);checks=0
    for D in (3,7,16,29):
        L=11*D+2;m=101
        xs=[[rng.randrange(2) for _ in range(L)] for _ in range(2)]
        rows=[];spec=[]
        for x in xs:
            sp=[]
            for l in range(0,L,D):
                b=x[l:l+D];sp.append((len(rows),len(b)));rows.append(b+[0]*(D-len(b)))
            spec.append(sp)
        A=Atlas(rows,max(m,L+1),max(1,D//3),explicit=False);R=Rope(A,max_length=L)
        V=[(R.text(sp),x) for sp,x in zip(spec,xs)]
        for _ in range(600):
            x,x0=rng.choice(V);y,y0=rng.choice(V);l=rng.randrange(L+1);n=rng.randrange(L-l+1);r=rng.randrange(L-n+1)
            z=R.copy(x,l,y,r,n,True);v=x0[:];v[l:l+n]=y0[r:r+n][::-1]
            assert R.flatten(z)==v;R.check(z);V.append((z,v))
            l=rng.randrange(L+1);n=rng.randrange(min(D,L-l)+1);r=rng.randrange(L-n+1)
            # Test bounded-length Hamming query on both ordinary texts and edited ropes.
            a,b=rng.choice(V);c,d=rng.choice(V)
            p=R.dot(a,l,c,r,n);sa,_=R.range_moments(a,l,n);sb,_=R.range_moments(c,r,n)
            assert (sa+sb-2*p)%A.mod==sum(u!=w for u,w in zip(b[l:l+n],d[r:r+n]))
            checks+=2
    print('long-text splice and bounded-length Hamming checks:',checks)


def scaling():
    print('D,height,point_new_cores,max_grid_calls,fringe_coordinates')
    for D in (32,64,128,256,512,1024,2048,4096):
        # Scanning prefix backend avoids constructing D^3 entries. Calls are logical.
        A=Atlas([[i%31 for i in range(D)],[(i*i+3)%31 for i in range(D)]],101,max(1,round(D**.434)),explicit=False)
        R=Rope(A);x=R.base(0);y=R.base(1)
        for i in range(0,D,2):x=R.set(x,i,i)
        before=R.nodes;x2=R.set(x,D//2,12);fresh=R.nodes-before
        A.reset();R.dot(R.base(0),1,y,0,D-2)
        assert A.calls<=4 and A.scanned<=4*A.B
        print(f'{D},{x2.h},{fresh},{A.calls},{A.scanned}')

if __name__=='__main__':
    atlas_tests();rope_tests();patch_tests();long_text_tests();scaling();print('ALL CHECKS PASSED')
