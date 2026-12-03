"""Deterministic differential checks for the variable-length window index.

Run from the archive root with: python3 -B code/verify.py
All expected query results are computed directly from characters.
"""
from collections import Counter
from itertools import product
from random import Random

from range_index import _SparseGram
from timeline import build_timeline, suffix_array_lcp
from window_matches import WindowMatches


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def binary_strings(max_length):
    for length in range(max_length + 1):
        for letters in product("ab", repeat=length):
            yield "".join(letters)


def direct_lcp(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def check_timeline(text, totals):
    n = len(text)
    order, lcps = suffix_array_lcp(text)
    wanted_order = sorted(range(n), key=lambda p: text[p:])
    require(order == wanted_order, "suffix ordering", text)
    wanted_lcp = [direct_lcp(text[i:], text[j:]) for i, j in zip(order, order[1:])]
    require(lcps == wanted_lcp, "adjacent LCP", text)

    # Expand each returned run; all overlaps and gaps are failures.
    state = [[None] * n for _ in range(n + 1)]
    records = build_timeline(text)
    for p, lo, hi, label, previous in records:
        require(0 <= p < n and 1 <= lo <= hi <= n, "timeline endpoints", text)
        for length in range(lo, hi + 1):
            require(state[length][p] is None, "overlapping records", text, length, p)
            state[length][p] = (label, previous)
    for length in range(1, n + 1):
        last = {}
        prefixes = [text[p:p + length] if p + length <= n else ("short", p)
                    for p in range(n)]
        for p, prefix in enumerate(prefixes):
            cell = state[length][p]
            require(cell is not None, "timeline gap", text, length, p)
            require(cell[1] == last.get(prefix, -1), "predecessor", text, length, p)
            last[prefix] = p
            totals["position-length predecessor checks"] += 1
            for q in range(p + 1):
                require((state[length][q][0] == cell[0]) == (prefixes[q] == prefix),
                        "class equivalence", text, length, p, q)
                totals["label equivalence checks"] += 1
    # The small-to-large count includes one initialization per position.
    bound = n * (1 + 2 * (max(1, n).bit_length() - 1))
    require(len(records) <= bound, "record count bound", text, len(records), bound)
    totals["timeline texts"] += 1
    totals["timeline records expanded"] += len(records)


def check_query(index, text, first, second, exhaustive, rng, totals):
    a, b = first
    c, d = second
    pair_extensions = sorted(
        (direct_lcp(text[i:b], text[j:d]) for i in range(a, b) for j in range(c, d)),
        reverse=True,
    )
    max_length = max(b - a, d - c)
    if exhaustive:
        lengths = range(1, max_length + 2)
        ranks = range(len(pair_extensions) + 2)
    else:
        lengths = sorted({1, max_length + 1, max(1, min(b - a, d - c)),
                          rng.randint(1, max_length + 1)})
        last = len(pair_extensions)
        ranks = sorted({0, 1, (last + 1) // 2, last, last + 1, rng.randint(1, last + 1)})

    for length in lengths:
        words1 = [text[p:p + length] for p in range(a, b - length + 1)]
        words2 = [text[p:p + length] for p in range(c, d - length + 1)]
        left_freq, right_freq = Counter(words1), Counter(words2)
        common = sorted(left_freq.keys() & right_freq.keys())
        occurrences = sum(left_freq[word] * right_freq[word] for word in common)
        require(index.count(first, second, length) == occurrences, "pair count",
                text, first, second, length)
        require(index.count(first, second, length, distinct=True) == len(common),
                "distinct count", text, first, second, length)
        totals["occurrence-pair counts"] += 1
        totals["distinct-word counts"] += 1
        for k in range(len(common) + 2):
            result = index.select_word(first, second, length, k)
            expected = (a + words1.index(common[k - 1]), length) if 1 <= k <= len(common) else None
            require(result == expected, "lexicographic selection", text, first, second,
                    length, k, expected, result)
            totals["lexicographic selections"] += 1
    for k in ranks:
        expected = pair_extensions[k - 1] if 1 <= k <= len(pair_extensions) else None
        require(index.extension_quantile(first, second, k) == expected,
                "clipped extension quantile", text, first, second, k, expected)
        totals["clipped extension quantiles"] += 1

    longest = pair_extensions[0] if pair_extensions else 0
    result = index.longest_common(first, second)
    if longest:
        first_words = [text[p:p + longest] for p in range(a, b - longest + 1)]
        second_words = [text[p:p + longest] for p in range(c, d - longest + 1)]
        witness = min(set(first_words) & set(second_words))
        expected = (longest, a + first_words.index(witness), c + second_words.index(witness))
    else:
        expected = (0, None, None)
    require(result == expected, "longest witness", text, first, second, result, expected)
    totals["longest witness triples"] += 1
    totals["ordered window pairs"] += 1


def check_sparse_backend():
    # The first two rows share both a frequent label and a rare label.
    rows = [{"dense": 2, "rare": 3}, {"dense": 5, "rare": 7},
            {"dense": 11}, {"single": 13}, {}]
    index = _SparseGram(rows, row_cutoff=1, column_cutoff=2)
    require(index.dot(0, 1) == 31, "mixed rare and dense contributions")
    for i, row in enumerate(rows):
        for j, other in enumerate(rows):
            expected = sum(weight * other.get(label, 0) for label, weight in row.items())
            require(index.dot(i, j) == expected, "weighted sparse backend", i, j)
    required = ("light_row_queries", "heavy_pair_queries", "rare_nonzero_queries", "dense_core_queries")
    for key in required:
        require(index.stats[key] > 0, "backend path not exercised", key)
    return {key: index.stats[key] for key in required}


def check_explicit_label_bound():
    cycle = "0000100110101111"
    order = 4
    text = cycle + cycle[:order - 1]
    starts = range(len(cycle))
    require(len({text[i:i + order] for i in starts}) == 2 ** order,
            "invalid de Bruijn test input")
    labels = {}
    for pos, lo, hi, label, _ in build_timeline(text):
        if pos < len(cycle):
            for length in range(lo, min(order, hi) + 1):
                labels[pos, length] = label
    changes = []
    for length in range(1, order):
        switched = sum(labels[p, length] != labels[p, length + 1] for p in starts)
        require(switched >= len(cycle) // 2, "de Bruijn label changes", length, switched)
        changes.append(switched)
    return changes


def check_materialized_backend():
    # Keep this experiment independent of the thin-oracle stand-in's RNG
    # and counters. The default chooses its cutoff from incidence mass.
    rng = Random(89172)
    totals = Counter()
    for cutoff in (None, 1):
        for text in ("", "aaaa", "abab", "abba", "banana", "aabacab"):
            index = WindowMatches(text, row_cutoff=cutoff, backend="materialized")
            n = len(text)
            if n <= 4:
                windows = [(l, r) for l in range(n + 1) for r in range(l, n + 1)]
                pairs = product(windows, repeat=2)
            else:
                pairs = [((0, n), (0, n)), ((1, n), (0, n - 1)), ((0, 0), (0, n))]
                for _ in range(15):
                    ends = [rng.randrange(n + 1) for _ in range(4)]
                    pairs.append((tuple(sorted(ends[:2])), tuple(sorted(ends[2:]))))
            for first, second in pairs:
                check_query(index, text, first, second, True, rng, totals)
            totals["index instances"] += 1
            stats = index.index.stats
            for key in ("light_row_queries", "heavy_pair_queries"):
                totals[key] += stats[key]
            if cutoff == 1 and text == "abab":
                require(stats["heavy_pair_queries"] > 0,
                        "forced materialized heavy pairs were not queried")
    require(totals["light_row_queries"] > 0, "elementary light rows not queried")
    return totals


def run():
    seed = 731426
    rng = Random(seed)
    raw, exhaustive, seeded = Counter(), Counter(), Counter()
    special = ["aaaaaaa", "ababababa", "mississippi", "banana", "abracadabra",
               "abcabcabcabc", "αβα🍎αβα", "\x00a\x00a", "abcdefghi"]
    for text in binary_strings(9):
        check_timeline(text, raw)
    for text in special:
        check_timeline(text, raw)

    paths = Counter()
    def accumulate(index):
        for key in ("light_row_queries", "heavy_pair_queries", "dense_core_queries",
                    "rare_nonzero_queries"):
            paths[key] += index.index.stats[key]

    for text in binary_strings(4):
        index = WindowMatches(text, row_cutoff=1, column_cutoff=12)
        windows = [(a, b) for a in range(len(text) + 1) for b in range(a, len(text) + 1)]
        for first in windows:
            for second in windows:
                check_query(index, text, first, second, True, rng, exhaustive)
        exhaustive["texts"] += 1
        accumulate(index)

    random_texts = ["".join(rng.choice("abca") for _ in range(rng.randint(6, 16)))
                    for _ in range(16)]
    for text in special + random_texts:
        n = len(text)
        index = WindowMatches(text, row_cutoff=1, column_cutoff=12)
        full = (0, n)
        queries = [(full, full), ((0, 0), full), (full, (n, n)),
                   ((0, n // 2), (n // 2, n)), ((0, n - 1), (1, n))]
        for _ in range(24):
            ends = [rng.randrange(n + 1) for _ in range(4)]
            queries.append((tuple(sorted(ends[:2])), tuple(sorted(ends[2:]))))
        for first, second in queries:
            check_query(index, text, first, second, False, rng, seeded)
        seeded["texts"] += 1
        accumulate(index)

    backend = check_sparse_backend()
    materialized = check_materialized_backend()
    print("Command: python3 -B code/verify.py")
    print("Reference backend: exact ordinary dense dot for frequent labels.")
    print("Oracle: direct character comparisons, substring slices, and explicit multisets.")
    print("Deterministic random seed:", seed)
    for name, counters in [
        ("Raw timeline: every binary text through length 9, plus 9 edge cases", raw),
        ("Exhaustive end-to-end: every binary text through length 4; all ordered window pairs",
         exhaustive),
        ("Seeded and targeted end-to-end: longer, repeated, overlapping, empty, Unicode/NUL",
         seeded),
        ("Row-product path counters across the end-to-end queries", paths),
        ("Independent weighted backend fixture: 26 probes, including mixed frequent/rare", backend),
    ]:
        print("\n" + name)
        for key, value in sorted(counters.items()):
            print("  {}: {:,}".format(key, value))
    print("\nElementary materialized backend: automatic and forced cutoffs; seed 89172")
    for key, value in sorted(materialized.items()):
        print("  {}: {:,}".format(key, value))
    changes = check_explicit_label_bound()
    print("\nBinary de Bruijn cycle of order 4, linearized with 16 core starts")
    print("  Label changes at length transitions 2/1, 3/2 and 4/3:", *changes)
    print("  Required minimum per transition: 8")
    print("\nPASS")


if __name__ == "__main__":
    run()
