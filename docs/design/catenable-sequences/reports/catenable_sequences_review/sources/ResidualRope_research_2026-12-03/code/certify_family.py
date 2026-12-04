#!/usr/bin/env python3
"""Certify the finite algebra of ResidualRope's five-action parity family.

This checks defining tables, not a bounded sample of input words. The local
composition equations imply composition on every finite word by induction.
The model is the sequential extension of these transitions, starting with an
empty output and with no terminal output. Payloads are uninterpreted atoms:
the implementation distinguishes only the marker singleton from a payload.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

from residual_rope import MARK, PARITY_FAMILY


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def certify() -> dict[str, Any]:
    family = PARITY_FAMILY
    names = tuple(family.names)
    q = len(names)
    identity = int(family.identity)
    require(q == 5, "This certificate is specific to the five-action family.")
    require(names == ("I", "Z", "A", "O", "H"), "Unexpected action names.")
    require(0 <= identity < q, "Invalid identity index.")

    # The fresh object supplies a payload with no character interpretation.
    # The two classes exhaust the implementation's `token is MARK` branch.
    payload = object()
    symbols = (("marker", MARK), ("payload", payload))

    def encode(word: tuple[Any, ...]) -> list[str]:
        result: list[str] = []
        for token in word:
            if token is MARK:
                result.append("marker")
            elif token is payload:
                result.append("payload")
            else:
                raise AssertionError("A transition invented an unknown output atom.")
        return result

    def step(action: int, symbol: Any) -> tuple[tuple[Any, ...], int]:
        output, residual = family.step(action, symbol)
        output = tuple(output)
        require(len(output) <= 1, "A transition expanded its input symbol.")
        require(isinstance(residual, int) and 0 <= residual < q,
                "A transition left the finite state set.")
        encode(output)
        return output, int(residual)

    def compose(outer: int, inner: int) -> int:
        result = family.compose(outer, inner)
        require(isinstance(result, int) and 0 <= result < q,
                "Composition left the finite state set.")
        return int(result)

    def run(initial: int, word: tuple[Any, ...]) -> tuple[tuple[Any, ...], int]:
        output: list[Any] = []
        state = initial
        for token in word:
            emitted, state = step(state, token)
            output.extend(emitted)
        return tuple(output), state

    # Table checks are deliberately expressed independently of the rope code.
    composition = [[compose(f, g) for g in range(q)] for f in range(q)]
    for f in range(q):
        require(compose(identity, f) == f, f"Left identity failed at {names[f]}.")
        require(compose(f, identity) == f, f"Right identity failed at {names[f]}.")
    associativity_cases = 0
    for f in range(q):
        for g in range(q):
            for h in range(q):
                require(compose(compose(f, g), h) == compose(f, compose(g, h)),
                        f"Associativity failed at {(names[f], names[g], names[h])}.")
                associativity_cases += 1

    transitions: list[dict[str, Any]] = []
    residual_permutations: dict[str, list[str]] = {}
    for symbol_name, symbol in symbols:
        residues: list[int] = []
        for f in range(q):
            output, residual = step(f, symbol)
            transitions.append({"action": names[f], "input": symbol_name,
                                "output": encode(output), "residual": names[residual]})
            residues.append(residual)
        require(sorted(residues) == list(range(q)),
                f"The {symbol_name} residual map is not a permutation.")
        residual_permutations[symbol_name] = [names[r] for r in residues]
        identity_output, identity_residual = step(identity, symbol)
        require(len(identity_output) == 1 and identity_output[0] is symbol,
                "The identity action changed a symbol.")
        require(identity_residual == identity, "The identity residual changed.")

    # For outer f, inner g, and one input a, write
    # step(g,a)=(v,g_a), run(f,v)=(u,f_v).
    # The two defining composition equations are:
    # output(f o g,a)=u; residual(f o g,a)=f_v o g_a.
    local_laws: list[dict[str, Any]] = []
    for f in range(q):
        for g in range(q):
            for symbol_name, symbol in symbols:
                inner_output, inner_residual = step(g, symbol)
                composed_output, outer_residual = run(f, inner_output)
                direct_output, direct_residual = step(compose(f, g), symbol)
                require(len(direct_output) == len(composed_output)
                        and all(x is y for x, y in zip(direct_output, composed_output)),
                        f"Local output law failed for {(names[f], names[g], symbol_name)}.")
                expected_residual = compose(outer_residual, inner_residual)
                require(direct_residual == expected_residual,
                        f"Local derivative law failed for {(names[f], names[g], symbol_name)}.")
                local_laws.append({
                    "outer": names[f], "inner": names[g], "input": symbol_name,
                    "composite": names[compose(f, g)],
                    "inner_output": encode(inner_output),
                    "inner_residual": names[inner_residual],
                    "outer_residual_after_inner_output": names[outer_residual],
                    "output_both_sides": encode(direct_output),
                    "residual_both_sides": names[direct_residual],
                    "passed": True,
                })

    source = Path(__file__).with_name("residual_rope.py")
    return {
        "certificate_version": 1,
        "passed": True,
        "family": "ResidualRope five-action parity family",
        "implementation": {
            "module": "code/residual_rope.py",
            "export": "PARITY_FAMILY",
            "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        },
        "actions_in_table_order": list(names),
        "identity": names[identity],
        "composition_convention": "row outer after column inner",
        "composition_table": [[names[f] for f in row] for row in composition],
        "alphabet_classes": {
            "marker": "The distinguished MARK singleton.",
            "payload": "Any other atomic object, preserved by identity when emitted.",
        },
        "transition_table": transitions,
        "residual_permutations_in_action_order": residual_permutations,
        "checks": {
            "composition_entries_in_range": q * q,
            "left_identity_equations": q,
            "right_identity_equations": q,
            "associativity_triples": associativity_cases,
            "transition_entries_nonexpanding_and_closed": q * len(symbols),
            "symbol_residual_permutations": len(symbols),
            "identity_symbol_outputs_and_residuals": len(symbols),
            "local_composition_cases": len(local_laws),
            "local_output_equations": len(local_laws),
            "local_derivative_equations": len(local_laws),
        },
        "local_composition_laws": local_laws,
        "semantic_model": {
            "empty_input_output": "epsilon for every action",
            "terminal_output": "none; this is part of the sequential-extension model",
            "payload_parametricity": (
                "ParityFamily.step branches only on token is MARK. Its emitted token is "
                "the input token itself. Thus one uninterpreted payload class suffices."
            ),
        },
        "proof_schema": [
            "Define each word transformation by iterating its transition table, with empty initial output and no terminal output.",
            "Induction on input length gives the sequential residual concatenation identity.",
            "The local output and derivative composition equations imply equality of composed transformations on every word by induction on input length.",
            "The empty-input base case holds because every initial output and terminal output is empty.",
            "Compositions of the certified symbol permutations are permutations, so every prefix has an invertible residual action.",
            "The per-transition output-length bound gives nonexpansion on every word.",
            "This is a finite defining-table certificate, not a proof by checking finitely many test words.",
        ],
    }


def main() -> None:
    default = Path(__file__).resolve().parents[1] / "results" / "parity_family_certificate.json"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=default)
    args = parser.parse_args()
    result = certify()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("Parity family certificate passed: 125 associative triples, 2 residual "
          "permutations, 50 local output/derivative composition cases.")
    print(f"Certificate: {args.output}")


if __name__ == "__main__":
    main()
