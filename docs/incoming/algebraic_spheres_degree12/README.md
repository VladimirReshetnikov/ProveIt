# Undecidability of the Hasse principle on smooth algebraic spheres

## Contents

- `paper.tex` — complete source for the eight-page mathematical note.
- `paper.pdf` — compiled note, including the proofs, dependencies, limitations, and references.
- `compiler.py` — exact symbolic implementation of the quadratic-system-to-hypersurface reduction, using SymPy.
- `demo.log` — captured output of two executed demonstration cases.

## Reproduction

Run `pdflatex paper.tex` twice. Run `python compiler.py --demo` with SymPy installed. The two demonstrations start from the equations `x=0` and `1=0`, respectively, in one variable, and both produce a degree-twelve hypersurface in twelve ambient coordinates. The compiler returns a factored representation of the equation; it need not expand the large integer coefficients.

For another example:

```python
import sympy as s
from compiler import compile_quadratics
x, b = s.symbols('x b')
out = compile_quadratics([x*x-2*b*b, b-1], (x,b))
print(out.factored_equation())
```

The quadratic interface accepts integer coefficients and at least one distinct input symbol; add an unused symbol for a constant-only input. Arbitrary polynomial inputs can first be converted to quadratic gate equations as described in the paper. The code is a total computable reduction in the mathematical model, not an efficient algorithm or a rational-solvability decider. Gröbner calculations can grow very rapidly.

### Critical-value elimination in the implementation

The manuscript proves smoothness using the ideal of the partial derivatives plus the candidate critical-value equation. The implementation computes an eliminant once instead, with two auxiliary variables U and W for the sums of four squares. In the notation of the paper the partials in the u coordinates are 4u_i(C-A), those in w are 4w_i C, and the r partial is 4r(B+C). It branches on U=0 or C=A, W=0 or C=0, and r=0 or B+C=0. Every true complex critical point maps into at least one branch. Conversely every branch solution lifts to a true complex critical point: when a zero-vector branch is used, take the corresponding four coordinates zero, otherwise use (sqrt(U),0,0,0) or (sqrt(W),0,0,0). The remaining derivatives are imposed explicitly, as is P-a=0. Since the critical-value set is finite, each branch has a nonzero elimination polynomial in a. Their product, made squarefree, vanishes on all critical values. Excluding common roots with 4 N^3 a^3 - 7^(3k) guarantees smoothness. The finite example tests check this exclusion exactly and check the uniform local argument at selected primes. They do not amount to a formal proof of the theorem.

## Scope

The main theorem assumes the stated OpenAI rational H10 result and its Turing-degree corollary; the fixed-dimensional strengthening additionally assumes Bhargava–Burungale arXiv:2611.16130v2. OpenAI's single-fold result is optional for the uniqueness of the decoded integer tuple. Anthropic's formal-math and AxiomMath's erh-totally-real README files were surveyed, but neither is a dependency. The proof is not Lean-verified and priority has not been established by an exhaustive literature search. The projective variant is a resolved double cover, not a claim of smoothness of the ordinary projective closure of the affine equation.
