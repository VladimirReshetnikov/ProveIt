"""Noncommuting four-mode example and independent suffix-image verification.

Run from anywhere with ``python3 /path/to/code/demo_modes.py``. The script writes
``results/permutation_modes.json`` beside the package's other verification data.
The accepting modes are {0, 1}; one control cycles 0->1->2->3->0, while another
swaps 0 and 1. These controls do not commute. They disappear from all filtered
images, and every ordinary payload leaves the mode unchanged.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import json
import random
from typing import Any, Iterable

from residual_rope import Arena


@dataclass(frozen=True, slots=True, eq=False)
class _Control:
    name: str

    def __repr__(self) -> str:
        return self.name


CYCLE = _Control("CYCLE")
SWAP = _Control("SWAP")


class PermutationModeFamily:
    """I, Z, A, and four selectors with distinct starting modes."""

    names = ("I", "Z", "A", "E0", "E1", "E2", "E3")
    identity = 0

    def compose(self, outer: int, inner: int) -> int:
        if outer == 0:
            return inner
        if outer == 1:
            return 1
        if inner == 0:
            return outer
        if outer == 2:
            return inner
        # A nonidentity inner image contains no controls. Its payloads are
        # either all accepted or all rejected by the outer starting mode.
        return inner if outer in (3, 4) else 1

    def step(self, action: int, token: Any) -> tuple[tuple[Any, ...], int]:
        is_control = token is CYCLE or token is SWAP
        if action == 0:
            return (token,), action
        if action == 1:
            return (), action
        if action == 2:
            return (() if is_control else (token,)), action
        state = action - 3
        if token is CYCLE:
            return (), 3 + ((state + 1) % 4)
        if token is SWAP:
            return (), 3 + (1 - state if state < 2 else state)
        return ((token,) if state < 2 else ()), action


def direct(tokens: Iterable[Any], action: int) -> list[Any]:
    """Independent flat oracle; does not invoke family.step or compose."""
    word = list(tokens)
    if action == 0:
        return word
    if action == 1:
        return []
    if action == 2:
        return [t for t in word if t is not CYCLE and t is not SWAP]
    mode = action - 3
    result = []
    for token in word:
        if token is CYCLE:
            mode = (1, 2, 3, 0)[mode]
        elif token is SWAP:
            mode = (1, 0, 2, 3)[mode]
        elif mode in {0, 1}:
            result.append(token)
    return result


def display(tokens: Iterable[Any]) -> str:
    return "".join("<C>" if t is CYCLE else "<S>" if t is SWAP else str(t)
                   for t in tokens)


def verify() -> dict[str, int | bool]:
    family = PermutationModeFamily()
    arena = Arena(family)
    rng = random.Random(240107)
    suffix_checks = 0
    prefix_checks = 0
    composition_checks = 0
    current_image_checks = 0
    split_cases = 0
    # This witness distinguishes the controls' order using actual output.
    cs = (CYCLE, SWAP, "x")
    sc = (SWAP, CYCLE, "x")
    assert direct(cs, 3) == ["x"] and direct(sc, 3) == []
    assert arena.from_tokens(cs).transform(3).to_list() == ["x"]
    assert arena.from_tokens(sc).transform(3).to_list() == []

    for _ in range(200):
        word = [rng.choice(("a", "b", "c", CYCLE, SWAP))
                for _ in range(rng.randrange(33))]
        source = arena.from_tokens(word)
        source.validate()
        for action in range(7):
            current = source.transform(action)
            current_word = direct(word, action)
            assert current.to_list() == current_word
            current_image_checks += 1
            # All action pairs verify the orbit edges against sequential
            # evaluation. The oracle does not inspect the composition table.
            for after in range(7):
                assert current.transform(after).to_list() == direct(current_word, after)
                composition_checks += 1
            cuts = {0, len(current_word), rng.randrange(len(current_word) + 1)}
            for cut in sorted(cuts):
                left, right = current.split(cut)
                assert left.to_list() == current_word[:cut]
                assert right.to_list() == current_word[cut:]
                for state in range(7):
                    assert left.transform(state).to_list() == direct(current_word[:cut], state)
                    assert right.transform(state).to_list() == direct(current_word[cut:], state)
                    prefix_checks += 1
                    suffix_checks += 1
                assert left.concat(right).to_list() == current_word
                right.validate()
                split_cases += 1
        # Prepending a control changes context without editing stored images
        # token by token. Check both noncommuting controls on every trial.
        for control in (CYCLE, SWAP):
            edited = source.insert(0, (control,))
            for state in range(7):
                assert edited.transform(state).to_list() == direct([control] + word, state)
                current_image_checks += 1

    return {"random_strings": 200, "seed": 240107, "mode_states": 4,
            "registered_actions": 7, "noncommuting_controls": True,
            "current_image_checks": current_image_checks,
            "composition_checks": composition_checks, "split_cases": split_cases,
            "prefix_image_checks": prefix_checks, "suffix_image_checks": suffix_checks}


def demonstration() -> dict[str, Any]:
    family = PermutationModeFamily()
    arena = Arena(family)
    tokens = ("a", CYCLE, "b", SWAP, "c", CYCLE, "d", SWAP, "e")
    source = arena.from_tokens(tokens)
    images = {f"E{mode}": display(source.transform(3 + mode)) for mode in range(4)}
    assert images == {"E0": "abcde", "E1": "a", "E2": "de", "E3": "bc"}

    prefix_edited = source.insert(0, (SWAP,))
    prefix_images = {f"E{mode}": display(prefix_edited.transform(3 + mode))
                     for mode in range(4)}
    assert prefix_images == {"E0": "a", "E1": "abcde", "E2": "de", "E3": "bc"}

    # Position 3 is immediately before the first SWAP control.
    left, right = source.split(3)
    suffix_images = {f"E{mode}": display(right.transform(3 + mode))
                     for mode in range(4)}
    for mode in range(4):
        assert right.transform(3 + mode).to_list() == direct(tokens[3:], 3 + mode)

    selected = source.transform(3)
    output_edit = selected.insert(1, (SWAP, "X", CYCLE))
    filtered_edit = output_edit.transform(3)
    assert display(filtered_edit) == "aX"
    assert source.to_list() == list(tokens)

    return {"source": display(source), "all_starting_modes": images,
            "prepend_swap": display(prefix_edited), "after_prepend_swap": prefix_images,
            "split_position": 3, "prefix": display(left), "suffix": display(right),
            "suffix_fresh_starting_modes": suffix_images,
            "selected_current_output": display(selected),
            "edited_current_output": display(output_edit),
            "filtered_edited_output_E0": display(filtered_edit),
            "retained_source": display(source),
            "noncommuting_witness": {"C_then_S_then_x_E0": "x", "S_then_C_then_x_E0": ""}}


def main() -> None:
    result = {"status": "passed", "family": "four noncommuting permutation modes",
              "verification": verify(), "demonstration": demonstration()}
    destination = Path(__file__).resolve().parent.parent / "results" / "permutation_modes.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
