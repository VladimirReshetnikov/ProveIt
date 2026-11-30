# Affine iteration in equal blocks

Run `python3 replay.py` with Python 3.10 or later. The submitted raw proof
uses five free variables, ordered `p,c,a,b,seed`, with an empty hypothesis
context. Write F(x) = px+c and let U(n,s) denote iterating F on s for n
steps. The checked equation is

    U(a*b,s) = iterate(b,s, x => U(a,x)).

Addition means iteration of successor on the first argument for the number
of steps given by the second. Multiplication by a means iteration of
adding a on seed 0. The outer induction on b unfolds a*(b+1) as a*b+a.
A separate internal induction proves U(u+v,s)=U(v,U(u,s)) for the symbolic
arguments required at each outer step. At c=0 the equation groups b identical
prime-exponent blocks of length a. The de Bruijn packet contains the nested
proofs and can be checked independently of the generator by running
`python3 raw_checker.py < affine_blocks.json`. Algebraic identification with
the specific Riemann packet's compiled multiplication, and the production of
the actual prime exponents, are separate tasks.

The 101,608-byte certificate has SHA-256
`0752812fe6240397da1150e5d9fea84c5510d29428f60458bebbab66bde394a7`.
Replay accepts the distributed goal. Changing a to a+1 on the right or
erasing all inner inductions causes rejection. The checker was taken
unchanged from the supplied research attachment. Its upstream source is
[ProveIt](https://github.com/VladimirReshetnikov/ProveIt/blob/dfb23ca4949d4f8768d5a2db872459e5a5c729ec/Logic/PrimitiveRecursiveArithmetic/ConciseIPRA/Artifacts/full_normalization/goal_checker/code/raw_checker.py).
Its SHA-256 is
`6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556`.
The accompanying license applies to the upstream checker.
