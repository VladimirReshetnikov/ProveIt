# Independent review of the cubic rational-equilibrium construction

## Scope and outcome

The cubic gate, the simplex boundary exclusion, the rational-point argument,
and the passage from a diagonal polynomial to a symmetric three-player team
game are valid under the hypotheses recorded here. This is an independent
mathematical audit and an exact algebraic check, not a Lean formalization.

Let there be `g >= 1` quadratic constraints `Q_i(x)`, with coefficient l1
norm at most `delta=1/(64k)`. Let `k=d+3g >= 5`. The `2k` game actions are
paired. Write `s_j=p_{j,+}+p_{j,-}` and `z_j=p_{j,+}-p_{j,-}`, and distribute
the difference coordinates as `(x,a_i,b_i,c_i)`. Thus `sum s_j=1` and
`|z_j|<=s_j<=1`. Define

    G = sum_i [-a_i^2/2 - c_i^2 + a_i b_i^2 + c_i a_i^2
               - b_i^2 + b_i Q_i(x)],
    F = G - 20k sum_j (s_j-1/k)^2.

All scaling factors used to normalize the Q_i must be positive rationals,
so their zero sets are preserved. Assume a sphere constraint proportional
to `||x||^2-r^2` is among them, with `0<r<=1/(4k)`. For a tolerance epsilon,
state explicitly `0<epsilon<=1`, or replace it by `min(epsilon,1)` before
setting `r=epsilon/(4k)`.

## 1. Uniform derivative bounds

On the full cube `|z_j|<=1`, a single gate has derivatives

    G_a = -a+b^2+2ac,
    G_b = 2ab-2b+Q(x),
    G_c = a^2-2c.

Their absolute values are at most 4, `4+delta`, and 3. A quadratic with
coefficient l1 norm delta has every partial derivative bounded in absolute
value by `2delta` on this cube. Hence every input derivative of G is at
most `2g delta = g/(32k) <= 1/96`, using `3g<=k`. Consequently
`||grad_z G||_infinity <=5`, uniformly and before any equilibrium argument.

## 2. Every pair has positive mass, and all masses are close to uniform

For the nonhomogeneous polynomial F on the simplex, equilibrium KKT
conditions use the action derivatives

    D_{j,+}=-2M(s_j-1/k)+G_{z_j},
    D_{j,-}=-2M(s_j-1/k)-G_{z_j},     M=20k.

They equal a common lambda for supported actions and are at most lambda
for unsupported actions. Some pair has mass at least `1/k`; a supported
action in that pair shows `lambda<=5`. If a pair had zero mass, its two
derivatives would have maximum at least `2M/k=40`, contradicting KKT.
Thus every pair has a supported action.

Choose the sign of one supported action in each pair. Summing its equation
over all k pairs and using `sum_j(s_j-1/k)=0` gives `|lambda|<=5`.
Then each equation gives

    |s_j-1/k| <= 10/(2M) = 1/(4k).

Put `ell=3/(4k)` and `h=5/(4k)`. Every pair mass lies in `[ell,h]`.
This conclusion applies to every real equilibrium, including equilibria
whose input-coordinate pairs are at the boundary.

## 3. Every gate pair is interior

At a positive boundary `z=s`, moving mass from the plus action to the minus
action preserves s and moves inward. KKT therefore requires `G_z>=0`.
At a negative boundary `z=-s`, KKT requires `G_z<=0`.

For `a=s_a`, the derivative obeys

    G_a <= -ell(1-2h)+h^2 = (55-12k)/(16k^2) <0.

For `a=-s_a`, it is strictly positive because `1-2c>=1-2h>0`.
For `c=s_c`, the derivative obeys

    G_c <= -2ell+h^2 = (25-24k)/(16k^2) <0;

for `c=-s_c`, it is positive. For `b=s_b`, use `|Q|<=delta` to obtain

    G_b <= -2(1-h)ell+delta = (120-95k)/(64k^2) <0;

for `b=-s_b`, the corresponding inward bound is the negative of this
quantity and is positive. All inequalities hold for every `k>=5`.
Thus both actions of every gate pair are present in every equilibrium,
and all three gate derivatives vanish.

## 4. Rationality switches off every gate

The polynomial identity

    G_a + a G_c = b^2+a^3-a

shows that an interior gate satisfies `b^2=a-a^3`; also `c=a^2/2`.
At a rational equilibrium, `(-a,b)` is a rational point on

    y^2=x^3-x.

Its only affine rational points are `(0,0),(1,0),(-1,0)`; a complete
elementary proof is below. Since `|a|<=h<1`, only `a=b=0` is possible.
Then `c=0`, and `G_b=0` reduces exactly to `Q_i(x)=0`.

The sphere constraint gives `||x||=r<=1/(4k)<ell`. Hence every input pair
is also interior. All input derivatives vanish because they are sums of
`b_i partial Q_i`; therefore the common action-gradient condition forces
`s_j=1/k` for every j.

Conversely, for every rational solution x of all the Q_i, setting every
gate variable to zero and every pair mass to `1/k` gives an interior
stationary point. This is a symmetric Nash equilibrium of the resulting
game. Thus the construction gives an exact affine bijection between the
input rational locus and all rational symmetric equilibria.

## 5. Fermat's descent: no rational right triangle has area one

Suppose such a triangle existed. Clearing denominators gives an integer
right triangle whose area is an integer square. Choose one with least
positive integer hypotenuse. It is primitive: dividing by a common factor
of the sides produces another integer right triangle whose area is a
rational square, hence an integer square, with smaller hypotenuse.

The primitive Pythagorean parametrization gives legs `2mn,m^2-n^2` and
hypotenuse `m^2+n^2`, where `m>n>0` are coprime and of opposite parity.
The area is `mn(m+n)(m-n)`. These four positive integers are pairwise
coprime: the only possible common factor of `m+n,m-n` divides 2, whereas
both numbers are odd. Since their product is a square, each is a square.
Write

    m=u^2, n=v^2, m+n=w^2, m-n=z^2.

Then w,z are odd and positive, with w>z. Put

    R=(w+z)/2, S=(w-z)/2.

These are positive integers and satisfy

    R^2+S^2 = (w^2+z^2)/2 = m = u^2,
    RS/2 = (w^2-z^2)/8 = n/4 = (v/2)^2.

The equation `2RS=v^2` makes v even. We have constructed another integer
right triangle with square area and hypotenuse `u=sqrt(m)`, strictly
smaller than `m^2+n^2`, a contradiction.

Now a rational point `(x,y)` on `y^2=x^3-x` with `y!=0` would give the
right triangle with sides

    |(x^2-1)/y|, |2x/y|, |(x^2+1)/y|.

The Pythagorean identity is immediate and the area is
`|x(x^2-1)/y^2|=1`. Thus y=0, and x is 0, 1, or -1. This establishes
the exact arithmetic fact needed by the gate without a rank computation,
a database lookup, or an unproved elliptic-curve assertion.

## 6. Homogenization and the three-player game

Decompose the degree-at-most-three polynomial F into homogeneous parts
`F_j`, and set `H(p)=sum_j (sum_i p_i)^(3-j) F_j(p)`. On the simplex H=F.
At a simplex point, the derivative correction

    partial_i H - partial_i F = sum_j (3-j)F_j

is independent of the action i. Therefore all KKT comparisons above are
unchanged by homogenization.

For each monomial of H, divide its coefficient by the number of ordered
triples with that multiset of indices, and assign this value to all of
those triples. This yields a rational symmetric payoff tensor u with
`H(p)=sum_{i,j,l}u(i,j,l)p_i p_j p_l`. Give every player this same payoff.
Then

    partial_i H(p) = 3 u(i,p,p).

The KKT conditions are precisely the condition that every supported
action is a best response to the other two players using p. Thus an
interior stationary point of H is a symmetric Nash equilibrium. It need
not be a local maximum of H under simultaneous variation of all players;
there is no contradiction if the constructed equilibrium is a saddle.

## Verification artifact

`check_gate.py` verifies the eliminant, the boundary signs with exact
parameter-uniform polynomial certificates, the mass constants, the
right-triangle identities, and a homogenization sanity check. It records
`exact_certificates.json`. The proof of the general statements is the
reasoning above, rather than the finite example in the homogenization
check. No claim is made that the script searches for or independently
solves arbitrary equilibria.
