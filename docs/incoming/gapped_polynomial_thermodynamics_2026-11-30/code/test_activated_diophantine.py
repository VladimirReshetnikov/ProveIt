"""Exact finite checks of the generic compiler; not a proof of undecidability."""

from itertools import product
import unittest

from activated_diophantine import ActivatedCircuit, toy_all_indices, toy_square_indices, toy_sublevel


class ActivatedCircuitTests(unittest.TestCase):
    def test_canonical_dormancy_including_nonzero_constant_gates(self):
        circuit = ActivatedCircuit({(1, 2): 3, (0, 1): -5, (0, 0): 7}, 1)
        dormant = circuit.assignment(0, [0], selector=0)
        self.assertEqual(dormant, (0,) * circuit.dimension)
        self.assertEqual(circuit.q_value(dormant), 0)
        self.assertEqual(circuit.energy(dormant), 0)

    def test_circuit_evaluates_signed_polynomial(self):
        circuit = ActivatedCircuit({(1, 2): 3, (0, 1): -5, (0, 0): 7}, 1)
        for a, x in product(range(6), repeat=2):
            state = circuit.assignment(a, [x])
            residuals = circuit.residuals(state)
            self.assertTrue(all(v == 0 for v in residuals[:-1]))
            self.assertEqual(residuals[-1], 3*a*x*x - 5*x + 7)

    def test_zero_polynomial_and_empty_output_side(self):
        for terms in ({}, {(0, 2): 1}, {(0, 2): -1}):
            circuit = ActivatedCircuit(terms, 1)
            self.assertEqual(circuit.q_value((0,) * circuit.dimension), 0)
            for a, x in product(range(3), repeat=2):
                state = circuit.assignment(a, [x])
                self.assertEqual(circuit.residuals(state)[-1], circuit.polynomial_value(a, [x]))

    def test_quadratic_zero_locus_exactly_matches_activation_in_small_boxes(self):
        for circuit in (toy_all_indices(), toy_square_indices()):
            for state in product(range(5), repeat=circuit.dimension):
                values = dict(zip(circuit.variables, state))
                a, s = values["a"], values["s"]
                witness = [values[f"x{i}"] for i in range(circuit.witnesses)]
                expected = state == (0,) * circuit.dimension
                expected = expected or (s == 1 and circuit.polynomial_value(a, witness) == 0
                                        and state == circuit.assignment(a, witness))
                self.assertEqual(circuit.q_value(state) == 0, expected)

    def test_invalid_assignments_have_coercive_energy_lower_bound(self):
        for circuit in (toy_all_indices(), toy_square_indices()):
            for state in product(range(4), repeat=circuit.dimension):
                if circuit.q_value(state) != 0:
                    for r in (0, 1, 3):
                        self.assertGreaterEqual(circuit.energy(state, r),
                                                2*(1+sum(v*v for v in state))+r*r)
                        self.assertGreaterEqual(circuit.energy(state, r), 4)

    def test_exact_gap_and_simple_first_excitation(self):
        for circuit in (toy_all_indices(), toy_square_indices()):
            states = toy_sublevel(circuit, 10)
            ground = [(z,r) for z,r,e in states if e == 0]
            first = [(z,r) for z,r,e in states if e == 1]
            vacuum = (0,) * circuit.dimension
            self.assertEqual(ground, [(vacuum, 0)])
            self.assertEqual(first, [(vacuum, 1)])
            self.assertFalse(any(e in (2,3) for _,_,e in states))

    def test_active_energy_encodes_index_only(self):
        for a in range(12):
            circuit = toy_all_indices()
            z = circuit.assignment(a, [a])
            self.assertEqual(circuit.q_value(z), 0)
            for r in range(4):
                self.assertEqual(circuit.energy(z, r), (a+2)**2+r*r)
        circuit = toy_square_indices()
        for x in range(8):
            a=x*x
            z=circuit.assignment(a,[x])
            self.assertEqual(circuit.q_value(z),0)
            self.assertEqual(circuit.energy(z),(a+2)**2)

    def test_symbolic_degrees(self):
        try:
            import sympy as sp
        except ImportError:
            self.skipTest("optional SymPy package is unavailable")
        inputs = [toy_all_indices(),toy_square_indices(),
                  ActivatedCircuit({(2,3):11,(0,2):-7,(0,0):5},1)]
        for circuit in inputs:
            symbols,residuals,q,h=circuit.symbolic()
            self.assertTrue(all(sp.Poly(v,*symbols).total_degree()<=2 for v in residuals))
            self.assertLessEqual(sp.Poly(q,*symbols).total_degree(),4)
            self.assertLessEqual(sp.Poly(h,*symbols).total_degree(),6)
            z, r = symbols[:-1], symbols[-1]
            a, s = z[:2]
            sos = 2*sum(v*v for v in residuals)
            sos += 2*sum((zi*v)**2 for zi in z for v in residuals)
            sos += (a+2*s)**2+r*r
            self.assertEqual(sp.expand(h-sos), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
