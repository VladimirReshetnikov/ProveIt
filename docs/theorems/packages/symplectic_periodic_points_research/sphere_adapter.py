"""Bridge to the upstream ProveIt degree-twelve sphere compiler.
Usage: python sphere_adapter.py /path/to/algebraic_spheres_degree12/compiler.py
The upstream module is not bundled. No network access is needed once supplied.
"""
import argparse
import importlib.util
import sys
import sympy as S
from quadratic_dynamics import quadratic_graph, compact_map, degree


def compile_spherical_dynamics(upstream, quadratics, variables, h=1):
    sphere = upstream.compile_quadratics(quadratics, variables)
    graph = quadratic_graph(sphere.factored_equation(), sphere.variables)
    return sphere, graph, compact_map(graph.variables,graph.residuals,h)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('upstream_compiler')
    args=p.parse_args()
    spec=importlib.util.spec_from_file_location('upstream_spheres',args.upstream_compiler)
    module=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    x=S.Symbol('x')
    for residual in (x,S.Integer(1)):
        sphere,graph,F=compile_spherical_dynamics(module,[residual],(x,))
        assert degree(F.forward,F.variables)==2
        assert degree(F.inverse,F.variables)==2
        print('Input:',residual,'sphere variables:',len(sphere.variables),'phase dimension:',len(F.variables),flush=True)
        if residual==x:
            # Exact rational point specified by the upstream compiler demo.
            vals=(1,0,1,0,0,0,1,2,1,0,0,0)
            pnt=F.lift(graph.lift(vals))
            assert F.apply(pnt)==pnt
            print('Explicit rational fixed point verified.',flush=True)
        else:
            print('No rational fixed point by upstream theorem and the transfer, not by numerical search.',flush=True)

if __name__=='__main__':
    main()
