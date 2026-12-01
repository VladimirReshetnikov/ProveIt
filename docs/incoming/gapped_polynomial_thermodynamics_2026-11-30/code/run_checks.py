"""Run tests and write reproducible toy artifacts and an exact verification log."""

from collections import Counter
from pathlib import Path
import json
import platform
import sys
import unittest

from activated_diophantine import toy_all_indices,toy_square_indices,toy_sublevel


def main() -> int:
    root = Path(__file__).resolve().parent
    suite = unittest.defaultTestLoader.discover(str(root), pattern="test_activated_diophantine.py")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    out = root / "verification"
    out.mkdir(exist_ok=True)
    report = {"python":platform.python_version(),"tests_run":result.testsRun,
              "failures":len(result.failures),"errors":len(result.errors),
              "skipped":len(result.skipped),"universal_polynomial_instantiated":False,
              "toy_examples":[]}
    for name,circuit in (("all_indices",toy_all_indices()),("square_indices",toy_square_indices())):
        (out/f"{name}_circuit.json").write_text(json.dumps(circuit.description(),indent=2)+"\n")
        spectrum=Counter(e for z,r,e in toy_sublevel(circuit,25))
        item={"name":name,"z_dimension":circuit.dimension,"total_modes":circuit.dimension+1,
              "exact_spectrum_through_energy_25":{str(e):n for e,n in sorted(spectrum.items())}}
        try:
            import sympy as sp
            symbols,residuals,q,h=circuit.symbolic()
            item["q_total_degree"]=sp.Poly(q,*symbols).total_degree()
            item["h_total_degree"]=sp.Poly(h,*symbols).total_degree()
            lines=["# Exact symbolic toy model: "+name,
                   "# This is a decidable test case, not the universal halting instance.",
                   "z = "+", ".join(circuit.variables),
                   "residuals = "+str(residuals),"Q = "+str(q),"H = "+str(h),
                   "H_expanded = "+str(sp.expand(h))]
            (out/f"{name}_formula.txt").write_text("\n".join(lines)+"\n")
        except ImportError:
            item["symbolic_export"]="not run: SymPy not installed"
        report["toy_examples"].append(item)
    (out/"verification_report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__=="__main__":
    sys.exit(main())
