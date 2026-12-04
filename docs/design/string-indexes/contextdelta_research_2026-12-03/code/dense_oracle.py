"""Independent left-to-right execution and Hamming oracle.

This file deliberately does not import ContextDelta or use its summaries.
It takes raw transition/output tables and plain token sequences.
"""

from typing import Hashable, Sequence


def run(transitions: Sequence[Sequence[int]],
        outputs: Sequence[Sequence[Hashable]],
        tokens: Sequence[int], initial_state: int = 0
        ) -> tuple[list[Hashable], int]:
    state = initial_state
    emitted: list[Hashable] = []
    for token in tokens:
        emitted.append(outputs[state][token])
        state = transitions[state][token]
    return emitted, state


def compare(transitions: Sequence[Sequence[int]],
            outputs: Sequence[Sequence[Hashable]],
            left: Sequence[int], right: Sequence[int],
            left_state: int = 0, right_state: int = 0
            ) -> tuple[list[int], int, int]:
    if len(left) != len(right):
        raise ValueError("equal-length sources are required")
    a, final_a = run(transitions, outputs, left, left_state)
    b, final_b = run(transitions, outputs, right, right_state)
    return ([i for i, (x, y) in enumerate(zip(a, b)) if x != y],
            final_a, final_b)
