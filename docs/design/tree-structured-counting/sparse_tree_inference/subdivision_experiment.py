"""Count actual contraction work on the same transaction under edge subdivision."""
import csv
import sys
from unittest.mock import patch
from inference import TreeBase
import online_overlay as online


def series(length):
    # Subdivide each edge of a 31-site complete binary tree into length edges.
    parents = [-1]
    site = [0]
    identity = [[1, 0], [0, 1]]
    kernel = [None]
    for v in range(1, 31):
        par = site[(v - 1) // 2]
        for j in range(length):
            parents.append(par)
            par = len(parents) - 1
            kernel.append([[1, 2], [1, 2]] if j == length - 1 and v % 3 == 0 else identity)
        site.append(par)
    base = TreeBase(parents, [[1, 1]] * len(parents), kernel, 101)
    overlay = online.OnlineOverlay(base)
    calls = dict(pulls=0, rotates=0, legs=0)
    maximum = [1]
    original = (online._PathNode.pull, online._rotate, base.leg)

    def pull(node):
        calls['pulls'] += 1
        original[0](node)

    def rotate(node):
        calls['rotates'] += 1
        original[1](node)

    def leg(v, w):
        calls['legs'] += 1
        maximum[0] = max(maximum[0], len(overlay.nodes))
        return original[2](v, w)

    checksum = 0
    with patch.object(online._PathNode, 'pull', pull), patch.object(online, '_rotate', rotate), patch.object(base, 'leg', leg):
        for i, v in enumerate([15, 27, 18, 30, 21, 16, 24, 29]):
            overlay.set_unary(site[v], [1, i + 2])
            checksum = (checksum + overlay.marginal(site[30 - i])[1]) % 101
        for v in [27, 24, 15, 21, 30, 29, 16, 18]:
            overlay.reset(site[v])
            checksum = (checksum + overlay.partition()) % 101
    return len(parents), 8, maximum[0], calls['legs'], calls['pulls'], calls['rotates'], checksum


if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['base_sites', 'peak_factor_edits', 'peak_virtual_sites', 'leg_queries', 'pulls', 'rotations', 'checksum_mod_101'])
    rows = [series(length) for length in [1, 4, 16, 64, 256]]
    assert all(row[1:] == rows[0][1:] for row in rows)
    out.writerows(rows)
