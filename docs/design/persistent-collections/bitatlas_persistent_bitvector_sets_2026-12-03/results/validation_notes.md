# Validation notes

The C++20 tests use independent `std::set` models and exact content comparisons.
They test mathematical set behavior, persistence, canonical IDs, key lengths,
word padding, ownership guards, sparse edit counters, and zero payload work
during operations on registered set handles.

## Runs

- `set_tests.json`: optimized set-layer suite, 826,560 assertions, 12,000
  randomized branching operations, exhaustive pairs of all subsets of seven
  registered atoms under two seed pairs.
- `set_tests_forced_collisions.json`: the same suite with all node and priority
  hash functions returning zero. Exact equality checks still produce the same
  correct canonical identities.
- `set_tests_sanitized.json`: the same suite with AddressSanitizer and
  UndefinedBehaviorSanitizer.
- `bitatlas_tests.json`: whole-structure suite, 542,654 assertions and 8,000
  randomized branching operations; all binary strings through length eight,
  boundary lengths, all pairs of seven-key subset families, and exact sparse
  batch path counts for eight dyadic sizes.
- `bitatlas_tests_forced_collisions.json`: whole-structure suite with every
  key, block, node, and priority hash returning zero. It retains exhaustive
  checks and runs 800 randomized branching operations to limit quadratic
  collision-mode test cost.
- `bitatlas_tests_sanitized.json`: whole-structure suite with AddressSanitizer
  and UndefinedBehaviorSanitizer.

Both optimized builds use `-Wall -Wextra -Wpedantic -Werror`.

LeakSanitizer could not run in the instrumented execution environment: it reports
that it does not work under ptrace. Sanitizer executions therefore use
`ASAN_OPTIONS=detect_leaks=0`; these are address/undefined-behavior checks, not
leak checks. The arena intentionally retains all canonical records until its
destructor.

## Review change

The word-block registry now inserts its exact map entry before appending the
corresponding vector record, and erases the entry if vector allocation fails.
This avoids an unindexed orphan block if an allocation fails during interning.
The existing set-node and atom-registration layers use corresponding rollback
ordering. No allocation-fault injection campaign was performed.

These checks provide implementation evidence. The mathematical complexity
proofs and the stated random-priority model are separate claims.
