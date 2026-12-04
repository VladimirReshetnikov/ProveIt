"""Exact eight-bin example used in the accompanying paper."""

from fractions import Fraction as Q

from prefix_transport import PrefixTransport, verify_dual_certificate


def main() -> None:
    index = PrefixTransport(range(8))
    a = index.build((2, 2, 1, 1, 1, 1, 2, 2))
    b = index.build((1, 1, 2, 2, 2, 2, 1, 1))
    assert a.total == b.total == 12
    result = index.compare(a, b)
    assert result.w1 == Q(2, 3)
    assert result.ks == Q(1, 6)
    assert result.cdf_l2 == Q(1, 12)
    assert result.energy_squared == Q(1, 6)
    assert result.signed_cdf_integral == 0
    assert verify_dual_certificate(index, a, b, result) == Q(2, 3)
    for name in ("w1", "ks", "cdf_l2", "energy_squared", "signed_cdf_integral"):
        print(f"{name}: {getattr(result, name)}")
    print("dual potential slopes:", result.certificate)
    print("All exact eight-bin assertions passed.")


if __name__ == "__main__":
    main()
