from reference import *
from random import Random
from math import lcm
r=Random(42)
mod_checks=exact_checks=profile_checks=0
for i in range(36):
    n=r.randrange(0,5)
    hard=[tuple(r.choice((-1,1))*(v+1) for v in r.sample(range(n),r.randrange(min(3,n)+1))) for _ in range(r.randrange(4))]
    if i%4==0: hard=[]
    fs=[]
    for _ in range(r.randrange(0,6)):
        sc=tuple(r.sample(range(n),r.randrange(min(3,n)+1)))
        fs.append((sc,tuple(r.randrange(-12,13) for _ in range(1<<len(sc)))))
    want=int(brute(n,hard,fs))
    for q in (2,5,9,16,23):
        for t in (1,None):
            assert residue(n,hard,fs,q,group_size=t)==want%q
            mod_checks+=1
    f2=[(sc,tuple(Fraction(x,r.randrange(1,8)) for x in tab)) for sc,tab in fs]
    assert weighted(n,hard,f2)==brute(n,hard,f2)
    exact_checks+=1
# Check entire profiles independently, not just residues.
for q in (5,9,17):
    n=3; hard=[(-1,2),(1,-3)]
    fs=[((0,1),(1,-4,5,9)),((2,),(2,7)),((0,2),(4,-2,3,8)),((),(5,))]
    ell=(q-1).bit_length()
    for t in (1,2,3):
        N,cs,out,K=compile_mod(n,hard,fs,q,t)
        expected=[0]*(K+1)
        for xs in product((0,1),repeat=n):
            if not all(any(xs[abs(l)-1]==int(l>0) for l in c) for c in hard):continue
            ds=[]
            for st in range(0,len(fs),t):
                w=prod(tab[index(xs[v] for v in sc)] for sc,tab in fs[st:st+t])%q
                ds.append([j for j in range(ell) if (w>>j)&1])
            for js in product(*ds): expected[sum(js)]+=1
        got=[slow_count(N,cs+tuple((v if z else -v,) for v,z in zip(out,bits(k,len(out))))) for k in range(K+1)]
        assert got==expected
        profile_checks+=len(got)
# Large signed rationals and free variables.
fs=[((0,),(Fraction(2**90+31,17),Fraction(-2**97+21,19))),((1,),(Fraction(7,3),Fraction(2**65-1,11)))]
assert weighted(3,[(-1,2)],fs)==brute(3,[(-1,2)],fs)
exact_checks+=1
# Interpolation example, one branching bit and a hard constraint: sum (1+i x)(2-3i).
fs=[((0,),((1,0),(1,1))),((),((2,-3),))]
assert complex_weighted(1,[],fs)==(7,-4)
assert complex_weighted(1,[(1,)],fs)==(5,-1)
# Double-path norm with projection x=1 of normalized rational real gate output (3/5,4/5).
f=[((0,),((Fraction(3,5),0),(Fraction(4,5),0))),((1,),((Fraction(3,5),0),(Fraction(4,5),0)))]
assert complex_weighted(2,[(-1,2),(1,-2),(1,)],f)==(Fraction(16,25),0)
for m in range(2,101):
    assert prod(prime_powers(m))==lcm(*range(1,m+1))
print(f'{mod_checks} modular comparisons, {exact_checks} rational comparisons, {profile_checks} individual histogram coefficients: PASS')
print('3 Gaussian-rational / double-path examples and 99 prime-power LCM checks: PASS')
print('Reference DPLL only; no test executes the assumed asymptotic #CNF machine.')
# F_9 = F_3[T]/(T^2+1). T(1+T)+(2+T)^2 = 2+2T.
fs=[((0,),((0,1),(2,1))),((0,),((1,1),(2,1)))]
assert extension_weighted(1,[],fs,3,(1,0,1))==(2,2)  # T+T^2 + 4+4T+T^2 = 2+2T
# Signed radix profile: weights 2,-3 times 5,7; local statistics -1,2 and 0,1.
fs=[((0,),(2,-3)),((1,),(5,7))]; stat=[(-1,2),(0,1)]
P=2; B=4*3*7; R=2*B+1
coded=[(sc,tuple(w*R**(c+P) for w,c in zip(tab,ss))) for (sc,tab),ss in zip(fs,stat)]
z=int(weighted(2,[],coded)); got=[]
for _ in range(2*2*P+1):
    a=z%R
    if a>B:a-=R
    got.append(a); z=(z-a)//R
want=[0]*9
for x,y in product((0,1),repeat=2):want[stat[0][x]+stat[1][y]+4]+=fs[0][1][x]*fs[1][1][y]
assert got==want and z==0
print('Finite-extension-field evaluation and signed radix profile: PASS')
