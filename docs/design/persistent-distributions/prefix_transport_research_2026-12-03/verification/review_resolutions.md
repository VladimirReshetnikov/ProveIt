# Final review resolutions

The proof and implementation were reviewed independently while the paper
and executable were being prepared. Both reviewers found the main line
construction and sharp edit-sensitive theorem sound under their stated
model. The following clarifications were incorporated before release.

| Finding | Resolution |
|---|---|
| `crossing_profiles` excludes direct leaves with different cores | The paper defines Z as proportional shared/zero-side profile terminals; direct leaves are charged in F. |
| Prefix/range mass promised in the interface | Implemented `prefix_mass` and `range_mass`; 4,881 independent mass-query checks pass. |
| Storage bound assumes one build | Qualified as one build plus updates; each independent build has O(n) extra cost. |
| Generic polynomial loss may not vanish at zero | Its domain is explicitly the bounded support window, not all of R. |
| Breakpoint equality/zero plateaus could require extra treatment | Explicit value convention; direct constant-at-breakpoint evaluation; at most two monotone boundary searches. |
| Pooled moments explained only on shared nonzero blocks | Added mixture multiplier beta and separate zero-side, both-zero, and unequal-core leaf evaluation. |
| Standard energy terminology differs across sources | Exact output named `energy_squared = 2*cdf_l2`; the metric square root is not returned. |
| A dual certificate can choose nonzero slope where D=0 | The required condition is slope*D=-abs(D), checked exactly; no unnecessary zero-plateau expansion. |
| Arbitrary copy could import an unrelated profile | Explicitly excluded from the one-edit k-history claim; general frontier guarantee retained. |
| Structural counts might be read as timings | Experiment tables define both counters and exclude construction and verification; no wall-clock speedup is asserted. |
| A point-update witness has simpler special-case formulas | Main dense experiment uses three broad range edits on two branches with independent normalization; all bins change. |

No proof-assistant verification is claimed. The mathematical evidence is the
complete argument in the paper plus the independent proof reviews. The
execution evidence is the exact test suite, independent scans, dual checks,
and reproducible structural experiments. The final PDF is visually reviewed
after compilation, and the archive is checked before delivery.
