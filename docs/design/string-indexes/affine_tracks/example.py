"""Find two bad correspondences and preserve the uncorrupted trajectory."""
from affine_rope import AffineRope
from frozen_consensus import FrozenConsensus


def main():
    p = 101
    points = [(i, i*i % p) for i in range(16)]
    original = AffineRope(points, d=2, p=p)
    transformed = original.transform(0, len(original), ((2, 1), (1, 3)), (8, 1))
    corrupted = transformed
    for i in (3, 12):
        a, b = transformed.subrope(i, i+1).points()[0]
        replacement = AffineRope([((a+1) % p, b)], d=2, p=p)
        corrupted = corrupted.replace(i, i+1, replacement)

    index = FrozenConsensus([original.points(), transformed.points(), corrupted.points()],
                            d=2, p=p)
    assert index.index.affine_lce(0, 0, 1, 0) == 16
    assert index.index.affine_lce(0, 0, 2, 0) == 3
    assert index.matching_except(0, 0, 2, 0, 16, 1) is None
    found = index.matching_except(0, 0, 2, 0, 16, 2)
    assert found == (3, 12)
    print("Exact affine prefix before and after corruption: 16 and 3")
    print("Corrupted correspondences:", found)


if __name__ == "__main__":
    main()
