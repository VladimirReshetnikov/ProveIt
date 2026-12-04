"""Run with: python3 src/demo.py (from the GaugeChain directory)."""

from gauge_chain import Context, GaugeChain


def main() -> None:
    ctx = Context(m=3, r=1, modulus=101)
    factors = [
        [[1, 2, 0], [0, 0, 0], [3, 1, 4]],  # Singular factors are allowed.
        [[2, 0, 1], [1, 3, 0], [0, 2, 1]],
        [[1, 1, 0], [0, 1, 1], [0, 0, 1]],
    ]
    original = GaugeChain.from_matrices(ctx, factors)
    frame = ctx.gauge({(0, 1): (2, 1), (1, 2): (1, 3), (0, 2): (4, 0, 2)})

    ctx.reset_stats()
    transformed = original.gauge(frame)
    whole_action_cost = ctx.stats.snapshot()

    print("Original ordered product:", original.product)
    print("Transformed ordered product:", transformed.product)
    print("Whole-chain action counters:", whole_action_cost)
    print("Original version retained:", original.to_list() == [ctx.matrix(a) for a in factors])

    left, right = transformed.split(1)
    rebuilt = left.concat(right)
    assert rebuilt.to_list() == transformed.to_list()
    rebuilt.validate()

    branch = transformed.range_gauge(1, 3, frame.inverse())
    branch.validate()
    print("A separate branch's last two factors:", branch.to_list()[1:])

    repeated = original
    for _ in range(20):
        repeated = repeated.concat(repeated)
    repeated.validate()
    print("Self-concatenation storage:", repeated.storage_stats())


if __name__ == "__main__":
    main()
