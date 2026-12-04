# Claim ledger

The paper's mathematical results are unconditional within its explicitly
stated word-cost, fixed-machine, fixed-alignment, and dictionary model. No
unproved recent complexity conjecture or imported ProveIt theorem is needed.

| Claim | Status | Evidence / boundary |
|---|---|---|
| Pair-state composition is associative and correct | Proved | Paper, Summary correctness and associativity |
| Exact source identities recognize semantic equality | Proved; implemented | Unique table uses exact source keys; cancellation, independent-build, collision tests |
| Persistent substitutions cost expected amortized `O(s² log(n+1))` | Proved under exact expected-constant dictionary operations | Summary work is deterministic; Python dict is the reference dictionary, not an adversarial worst-case implementation |
| Arbitrary version comparison costs `O(1+k log(1+n/k))` | Proved; implemented | Semantic source-frontier lemma and measured pair-visit counters |
| `k=0` comparison uses one node pair even with unequal entry states | Proved; implemented | Equal-root shortcut; dense opposite-context benchmark |
| Prepared mismatch rank/select is `O(log(n+1))` | Proved; implemented | One conceptual root-to-leaf descent; differential oracle and per-query counters |
| Maximal mismatch interval reporting costs `O(1+t log(1+n/t))` after preparation | Proved; implemented | Mixed nodes are charged to mismatch boundaries; `runs()` |
| Ordinary event totals determine output disagreement | False in general | Paper gives equal transition/count summaries but different disagreement matrices |
| One source edit can change linearly many outputs while preparation is logarithmic | Proved; executed | Quote/context example; equal-output-total M/Q example |
| Exactness survives dictionary collisions | Implemented and tested | Deliberately colliding unique-table keys; equality remains exact |
| Generic fixed-size monoid comparisons | Proved extension | Paper equation for `G_XY`; not implemented in the Hamming prototype |
| Comparing two fixed scanner policies | Proved extension | Rectangular state-pair table; not implemented |
| Fresh-context comparison of aligned intervals | Derived extension | Canonical interval blocks and the same recursion; not a public prototype method |
| Historical priority of the full ADT | Not established | Bounded primary-source search found no exact matching interface |
| Optimality among all dynamic data structures | Not claimed | Dynamic membership and specialized parity indexes can have other/faster bounds |
| Improved general lexer update bound | Not claimed | Existing logarithmic incremental lexing is cited; model here is narrower |
| Fixed alignment under arbitrary insert/delete/catenate | Not provided | Would require an additional alignment/backend theorem |
| Arbitrary machine replacement without rebuild | Not provided | Machine is fixed by arena; public rebinding is rejected |
| Production Durable7 implementation in nine languages | Not provided | Standalone Python research prototype; integration guidance only |
| Mechanically checked proof | Not provided | Human-readable mathematical proofs plus executable differential verification |

## Costs that must not be omitted

The initial build costs `O(s²n)` expected time; per-node storage is quadratic
in the state count. The default arena retains all interned nodes over its
lifetime. A prepared view costs its full source-frontier size, and every
retained view adds its own storage. Reporting individual positions must pay
for those positions. A compressed changed interval is a different output
format, and its faster reporting does not contradict that requirement.

The deterministic ordered-dictionary alternative has
`O((s²+log(H+1)) log(n+1))` substitution time, assuming constant-time total
ordering of the exact constant-size keys. Query bounds remain deterministic
and unchanged. Symbols and labels must have stable semantics throughout the
arena lifetime.
