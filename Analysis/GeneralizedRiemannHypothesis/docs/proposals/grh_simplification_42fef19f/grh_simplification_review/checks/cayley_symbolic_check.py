#!/usr/bin/env python3
"""Exact symbolic normalization checks for Bessel Cayley coordinates.

These are finite-dimensional algebra checks, not a Lean proof.  Both rho=2,
kappa=0 and rho=2,kappa=1 are checked, exercising genuine degree-4 terms and,
in the second case, the positive middle block and the -PP*/2 correction.
Run with --json PATH to record a machine-readable result.
"""
import argparse
import json
import time
from pathlib import Path
import sympy as sp

I = sp.I

def zero_matrix(M):
    return all(sp.expand(z) == 0 for z in M)

def check_case(kappa):
    ar, ai, vr1, vi1, vr0, vi0, q1, qr, qi, q0 = sp.symbols(
        'ar ai vr1 vi1 vr0 vi0 q1 qr qi q0', real=True)
    ps = {(a,k): sp.symbols(f'pr{a}_{k} pi{a}_{k}', real=True)
          for a in range(2) for k in range(kappa)}
    xs, grades = [ar,ai], [1,1]
    for k in range(kappa):
        xs.extend(ps[1,k]); grades.extend([1,1])
    xs.extend([vr1,vi1]); grades.extend([1,1])
    for k in range(kappa):
        xs.extend(ps[0,k]); grades.extend([2,2])
    xs.extend([vr0,vi0,q1,qr,qi,q0]); grades.extend([2,2,2,3,3,4])
    a, v0, v1, q = ar+I*ai, vr0+I*vi0, vr1+I*vi1, qr+I*qi
    size, z, d0, d1 = 5+kappa, 2+kappa, 3+kappa, 4+kappa
    J = sp.zeros(size)
    J[0,d0] = J[d0,0] = J[1,d1] = J[d1,1] = 1
    J[z,z] = -1
    for k in range(kappa): J[2+k,2+k] = 1
    X = sp.zeros(size)
    X[0,1] = a
    X[0,z], X[1,z] = v0, v1
    X[0,d0], X[1,d1], X[0,d1], X[1,d0] = I*q0, I*q1, q, -sp.conjugate(q)
    X[z,d0], X[z,d1] = sp.conjugate(v0), sp.conjugate(v1)
    X[d1,d0] = -sp.conjugate(a)
    P = sp.zeros(2,kappa)
    for aa in range(2):
        for k in range(kappa):
            pr, pi = ps[aa,k]
            P[aa,k] = pr+I*pi
            X[aa,2+k] = P[aa,k]
            X[2+k,d0+aa] = -sp.conjugate(P[aa,k])
    assert zero_matrix(X.conjugate().T*J+J*X)
    assert zero_matrix(X**5)
    C = sp.eye(size)
    for kk in range(1,5): C += X**kk / 2**(kk-1)
    assert zero_matrix(C.conjugate().T*J*C-J)
    assert zero_matrix((sp.eye(size)-X/2)*C-(sp.eye(size)+X/2))

    def free(M):
        entries = [(M[0,1],True)]
        entries += [(M[1,2+k],True) for k in range(kappa)]
        entries += [(M[1,z],True)]
        entries += [(M[0,2+k],True) for k in range(kappa)]
        entries += [(M[0,z],True),(M[1,d1],False),(M[0,d1],True),(M[0,d0],False)]
        vals = []
        for value, cplx in entries:
            value = sp.expand_complex(value).expand()
            if cplx: vals += [sp.expand(sp.re(value)),sp.expand(sp.im(value))]
            else: vals.append(sp.expand(sp.im(value)))
        return sp.Matrix(vals)

    assert free(X) == sp.Matrix(xs)
    def check_triangular(label, vals):
        jac = vals.jacobian(xs)
        for ii in range(len(xs)):
            assert sp.expand(jac[ii,ii]-1) == 0, (label,ii,'diagonal')
            for jj in range(len(xs)):
                if jj != ii and grades[jj] >= grades[ii]:
                    assert sp.expand(jac[ii,jj]) == 0, (label,ii,jj,'grading')
        assert sp.expand(jac.det()) == 1
        return {'graded_triangular':True,'exact_real_jacobian_determinant':1}

    cayley_result = check_triangular('Scaled Cayley',free(C))
    # Pinned definition: unipotentOf(P,b)*liftUnitriangular(A,v), where Q=skewOfReal(b).
    A = sp.Matrix([[1,a],[0,1]])
    v = sp.Matrix([v0,v1])
    Q = sp.Matrix([[I*q0,q],[-sp.conjugate(q),I*q1]])
    Ahinv = A.conjugate().T.inv()
    U = sp.eye(size)
    U[:2,:2] = A
    U[:2,z] = v
    U[:2,d0:d1+1] = (Q-P*P.conjugate().T/2+v*v.conjugate().T/2)*Ahinv
    U[z,d0:d1+1] = v.conjugate().T*Ahinv
    U[d0:d1+1,d0:d1+1] = Ahinv
    if kappa:
        U[:2,2:z] = P
        U[2:z,d0:d1+1] = -P.conjugate().T*Ahinv
    assert zero_matrix(U.conjugate().T*J*U-J)
    old_result = check_triangular('Current U0*lift parameterization',free(U))
    # Also verify that the block formula really is the product of the two old factors.
    U0 = sp.eye(size)
    U0[:2,d0:d1+1] = Q-P*P.conjugate().T/2
    if kappa:
        U0[:2,2:z] = P
        U0[2:z,d0:d1+1] = -P.conjugate().T
    L = sp.eye(size)
    L[:2,:2] = A; L[:2,z] = v
    L[:2,d0:d1+1] = v*v.conjugate().T*Ahinv/2
    L[z,d0:d1+1] = v.conjugate().T*Ahinv
    L[d0:d1+1,d0:d1+1] = Ahinv
    assert zero_matrix(U0*L-U)
    assert zero_matrix(U0.conjugate().T*J*U0-J)
    assert zero_matrix(L.conjugate().T*J*L-J)
    # The U0 chart is exactly the old expression because its Lie matrix cubes to zero.
    X0 = sp.zeros(size)
    X0[:2,d0:d1+1] = Q
    if kappa:
        X0[:2,2:z] = P; X0[2:z,d0:d1+1] = -P.conjugate().T
    assert zero_matrix(X0**3)
    assert zero_matrix(sp.eye(size)+X0+X0**2/2-U0)
    result = {'rho':2,'kappa':kappa,'real_coordinate_count':len(xs),
              'matrix_size':size,'skew_adjoint':True,'fifth_power_zero':True,
              'cayley_unitary':True,'cayley_equation':True,
              'cayley_free_coordinates':cayley_result,
              'old_parameter_free_coordinates':old_result,
              'old_factors_and_product_unitary':True,
              'old_factor_block_formula':True,'u0_exactly_scaled_cayley':True}
    print(f'rho=2, kappa={kappa}: all exact symbolic checks passed ({len(xs)} real coordinates).')
    return result

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--json',dest='json_path')
    args=parser.parse_args()
    started=time.monotonic()
    cases=[check_case(0),check_case(1)]
    S=sp.Matrix([[1,-1],[1,1]])/sp.sqrt(2)
    assert S.det()==1 and S.T*S==sp.eye(2)
    print('skewOfReal off-diagonal coordinate change: orthogonal, determinant=1.')
    result={'status':'passed','verification':'exact symbolic identities over rational complex polynomials',
            'scope':'finite examples; not a Lean proof or a proof for arbitrary rank',
            'sympy_version':sp.__version__,'cases':cases,
            'skewOfReal_off_diagonal_determinant':1,
            'elapsed_seconds':round(time.monotonic()-started,3)}
    if args.json_path:
        Path(args.json_path).write_text(json.dumps(result,indent=2)+'\n')
        print('JSON result written to '+args.json_path)

if __name__=='__main__': main()
