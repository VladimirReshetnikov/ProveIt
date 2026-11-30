"""Produce scalar ConciseIPRA proofs for the weighted positive-part budget."""
from pathlib import Path
import json

from build_packet import add, chain, cong, interchange, leaf, mul, packet, right_add


def make(weight_witnesses=False):
    scope = ["r", "s", "a", "b", "u", "v"]
    r, s, a, b, u, v = scope
    if weight_witnesses:
        scope.extend(["U", "V"])
    first = right_add(r, a, u, scope)
    second = right_add(s, b, v, scope)
    fact = chain(
        scope,
        cong(first, lambda z: add(z, second.left), scope),
        cong(second, lambda z: add(first.right, z), scope),
        interchange(mul(r, a), mul(r, u), mul(s, b), mul(s, v), scope),
    )
    if not weight_witnesses:
        return packet(scope, [], fact)

    # Input slacks represent a ≤ U and b ≤ V by a + u = U, b + v = V.
    u_fact = leaf(add(a, u), "U", scope)
    v_fact = leaf(add(b, v), "V", scope)
    witness = chain(
        scope, fact.flip(),
        cong(u_fact, lambda z: add(mul(r, z), mul(s, add(b, v))), scope),
        cong(v_fact, lambda z: add(mul(r, "U"), mul(s, z)), scope),
    )
    return packet(scope, [(u_fact.left, u_fact.right), (v_fact.left, v_fact.right)], witness)


if __name__ == "__main__":
    for name, witnessed in (("weighted_identity", False), ("weighted_slack", True)):
        data = json.dumps(make(witnessed), separators=(",", ":")) + "\n"
        Path(__file__).with_name(name + ".json").write_text(data, encoding="ascii")
