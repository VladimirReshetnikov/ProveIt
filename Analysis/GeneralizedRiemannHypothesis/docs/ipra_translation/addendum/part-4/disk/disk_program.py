"""Natural-number source for the Dirichlet disk predicate.

The compiler accepts straight-line bindings, natural arithmetic, conditionals
and bounded folds. The first few primitives have faster Python interpretations
and explicit primitive-recursive definitions in DiskCore.lean.
"""
from math import gcd, isqrt

def fold(count, initial, step):
    value = initial
    for i in range(count):
        value = step(i, value)
    return value

def div(a, b):
    return a // b if b else 0

def mod(a, b):
    return a % b if b else a

def sub(a, b):
    return max(a-b, 0)

def bits(a):
    return a.bit_length()

def pair(a, b):
    s = a+b
    return div(s*(s+1), 2)+b

def diagonal(t):
    return div(sub(isqrt(8*t+1), 1), 2)

def right(t):
    s = diagonal(t)
    return sub(t, div(s*(s+1), 2))

def left(t):
    return sub(diagonal(t), right(t))

# Zigzag signed integers: 0,-1,1,-2,2,... . Conditional subtraction is monus.
def mag(z):
    return div(z+1, 2)

def signed(m, negative):
    return sub(2*m, 1) if negative else 2*m

def negz(z):
    return signed(mag(z), mod(z, 2)==0)

def addz(x, y):
    p = mag(x)
    q = mag(y)
    a = mod(x,2)
    b = mod(y,2)
    return signed(p+q,a) if a==b else (signed(sub(p,q),a) if p>=q else signed(sub(q,p),b))

def mulz(x, y):
    return signed(mag(x)*mag(y), mod(mod(x,2)+mod(y,2),2))

# A rational is a reduced signed numerator and a positive denominator minus one.
# frac and inv totalize a zero denominator or zero reciprocal to zero.
def frac(z, d):
    g = gcd(mag(z),d)
    return pair(signed(div(mag(z),g),mod(z,2)),sub(div(d,g),1)) if d else 0

def integer(n):
    return frac(2*n,1)

def den(x):
    return right(x)+1

def rneg(x):
    return pair(negz(left(x)),right(x))

def radd(x,y):
    return frac(addz(mulz(left(x),2*den(y)),mulz(left(y),2*den(x))),den(x)*den(y))

def rsub(x,y):
    return radd(x,rneg(y))

def rmul(x,y):
    return frac(mulz(left(x),left(y)),den(x)*den(y))

def inv(x):
    return frac(signed(den(x),mod(left(x),2)),mag(left(x)))

def rdiv(x,y):
    return rmul(x,inv(y))

def rabs(x):
    return pair(2*mag(left(x)),right(x))

def rle(x,y):
    return mod(left(rsub(y,x)),2)==0

def rmax(x,y):
    return y if rle(x,y) else x

def ceilpos(x):
    return div(mag(left(x))+right(x),den(x)) if mod(left(x),2)==0 else 0

def rpow(x,n):
    return frac(signed(mag(left(x))**n,mod(left(x)*n,2)),den(x)**n)

def zadd(x,y):
    return pair(radd(left(x),left(y)),radd(right(x),right(y)))

def zsub(x,y):
    return pair(rsub(left(x),left(y)),rsub(right(x),right(y)))

def zmul(x,y):
    re = rsub(rmul(left(x),left(y)),rmul(right(x),right(y)))
    im = radd(rmul(left(x),right(y)),rmul(right(x),left(y)))
    return pair(re,im)

def scale(x,t):
    return pair(rmul(left(x),t),rmul(right(x),t))

def onec():
    return pair(integer(1),0)

def znorm(x):
    return radd(rabs(left(x)),rabs(right(x)))

def zmax(x):
    return rmax(rabs(left(x)),rabs(right(x)))

def zpow(x,n):
    return fold(n,onec(),lambda i,a: zmul(a,x))

def fact(k):
    return fold(k,1,lambda i,a: a*(i+1))

def series_terms(t,j,alternating):
    return fold(j,0,lambda i,a: radd(a,rmul(frac(signed(1,mod(i,2)*alternating),2*i+1),rpow(t,2*i+1))))

def precbits(x):
    return max(1,bits(ceilpos(x)))

def log_approx(n,eps):
    k = sub(bits(n),1)
    r = frac(2*n,2**k)
    t = rdiv(rsub(r,integer(1)),radd(r,integer(1)))
    j = precbits(rdiv(integer(k+1),eps))
    return rmul(integer(2),radd(rmul(integer(k),series_terms(frac(2,3),j,0)),series_terms(t,j,0)))

def pi_approx(eps):
    j = precbits(rdiv(integer(20),eps))
    return rsub(rmul(integer(16),series_terms(frac(2,5),j,1)),rmul(integer(4),series_terms(frac(2,239),j,1)))

def round_coord(x,d):
    n = mag(left(x))*d
    m = div(n+right(x),den(x)) if mod(left(x),2) else div(n,den(x))
    return frac(signed(m,mod(left(x),2)),d)

def round_complex(z,eps):
    d = 2**bits(ceilpos(rdiv(integer(2),eps)))
    return pair(round_coord(left(z),d),round_coord(right(z),d))

def good_stop(k,u,eps):
    # 2*u^(k+1)/(k+1)! <= eps/2 after degree k.
    return (k>=2*u) and rle(frac(4*u**(k+1),fact(k+1)),rmul(eps,frac(2,2)))

def exp_approx(z,eps):
    u = max(1,ceilpos(znorm(z)))
    cap = 2*u+bits(ceilpos(rdiv(integer(8*u**(2*u)),eps)))+2
    stop = fold(cap,0,lambda i,a: a if a else (i+1 if good_stop(i+1,u,eps) else 0))
    val = fold(stop+1,0,lambda i,a: zadd(a,scale(zpow(z,i),frac(2,fact(i)))))
    return round_complex(val,rmul(eps,frac(2,2)))

def negpow(n,s,t):
    m = rmax(integer(1),znorm(s))
    a = log_approx(n,rdiv(t,rmul(integer(2),m)))
    return exp_approx(scale(s,rneg(a)),rmul(t,frac(2,2)))

def unity(k,h,t):
    p = pi_approx(rmul(t,frac(2,4)))
    return exp_approx(pair(0,rmul(p,frac(4*k,h))),rmul(t,frac(2,2))) if k else onec()

# Remaining bits after stripping the sentinel. An invalid field consumes
# the remainder and is detected by validation. offset counts from the right.
def zeros(code,rem):
    return sub(rem,bits(mod(code,2**rem)))

def width(code,rem):
    return 2*zeros(code,rem)+1

def rest(code,rem):
    return sub(rem,width(code,rem))

def word(code,i):
    rem = fold(i,sub(bits(code),1),lambda j,a: rest(code,a))
    z = zeros(code,rem)
    return sub(mod(div(code,2**rest(code,rem)),2**(z+1)),1)

def exact_fields(code,count):
    # 1+r encodes a good remainder r; zero propagates a malformed field.
    state = fold(count,bits(code),lambda j,a: 1+rest(code,sub(a,1)) if a and width(code,sub(a,1))<a else 0)
    return state==1

def phi(q):
    return fold(q,0,lambda a,t: t+(gcd(a,q)==1))

def entry(code,a):
    return word(code,a+1)

def table_entry_ok(code,q,h,a):
    k = entry(code,a)
    return (mod(k,2)==0 and mag(k)<h) if gcd(a,q)==1 else k==1

def mult_entry_ok(code,q,h,a,b):
    x = entry(code,a)
    y = entry(code,b)
    return entry(code,mod(a*b,q))==2*mod(mag(x)+mag(y),h) if mod(x,2)==0 and mod(y,2)==0 else 1

def valid_table(code,q,h):
    rows = fold(q,1,lambda a,t: t and table_entry_ok(code,q,h,a))
    products = fold(q,1,lambda a,t: t and fold(q,1,lambda b,v: v and mult_entry_ok(code,q,h,a,b)))
    return rows and products and entry(code,mod(1,q))==0

def field(code,q,i):
    return frac(word(code,q+1+2*i),word(code,q+2+2*i)+1)

def size_at(s):
    return rmax(integer(1),rmax(znorm(s),znorm(zsub(s,onec()))))

def rotate(z,j):
    a = left(z)
    b = right(z)
    return z if j==0 else (pair(rneg(b),a) if j==1 else (pair(rneg(a),rneg(b)) if j==2 else pair(b,rneg(a))))

def node(j,k):
    i = mod(j,k)
    return rotate(pair(frac(2*sub(k*k,i*i),k*k+i*i),frac(4*i*k,k*k+i*i)),div(j,k))

def corner(c,r,j):
    return zadd(c,pair(r if mod(j,2) else rneg(r),r if j>=2 else rneg(r)))

def derv(q,c,r):
    m = fold(4,0,lambda j,a: rmax(a,size_at(corner(c,r,j))))
    return radd(integer(1),rmul(integer(8*q),radd(m,rmul(m,m))))

def summand(code,q,h,s,t,n):
    k = entry(code,mod(n,q))
    return zmul(unity(mag(k),h,t),negpow(n,s,t)) if mod(k,2)==0 else 0

def sample(code,q,h,pr,s,N,eta):
    m = size_at(s)
    t = rdiv(eta,rmul(integer(N),radd(rmul(integer(3),m),integer(1))))
    v = fold(N,0,lambda i,a: zadd(a,summand(code,q,h,s,t,i+1)))
    decay = frac(2,N if rle(integer(1),left(s)) else isqrt(N))
    ve = zadd(zmul(zsub(s,onec()),v),scale(negpow(N,s,t),frac(2*h*N,q))) if pr else v
    err = radd(eta,rmul(rmul(integer(4*q),decay),rmul(m,m) if pr else m))
    return pair(ve,err)

def panel(code,q,h,pr,c,r,A,order,k,N,eta,j,toll):
    w = node(j,k)
    v = sample(code,q,h,pr,zadd(c,scale(w,r)),N,eta)
    charge = radd(radd(znorm(zsub(left(v),zmul(A,zpow(w,order)))),right(v)),toll)
    return not rle(zmax(A),charge)

def parsed(code,q):
    c = pair(field(code,q,0),field(code,q,1))
    r = field(code,q,2)
    A = pair(field(code,q,3),field(code,q,4))
    order = word(code,q+11)
    k = word(code,q+12)
    N = word(code,q+13)
    h = phi(q)
    ok = order and k and N and mod(N,q)==0 and A and not rle(r,0) and not rle(rsub(left(c),r),frac(2,2)) and valid_table(code,q,h)
    pr = fold(q,1,lambda a,t: t and entry(code,a)<=1)
    toll = rmul(frac(4,k),radd(rmul(r,derv(q,c,r)),rmul(integer(order),znorm(A))))
    eta = frac(2,2**word(code,q+14))
    return fold(4*k,1,lambda j,t: t and panel(code,q,h,pr,c,r,A,order,k,N,eta,j,toll)) if ok else 0

def bad_disk(code):
    q = word(code,0)
    return parsed(code,q) if q and q+15<bits(code)+1 and exact_fields(code,q+15) else 0
