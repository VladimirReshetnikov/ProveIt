# Independent review and resolutions

The implementation and proof were reviewed independently from the authors of
the two executable components. Review found no substantive correctness defect
in the final construction or code. The following precision issues were
resolved before delivery:

1. The generic compiler's time and retained-space formulas include a constant
   for handle creation, including zero-step programs.
2. Arithmetic cost explicitly includes initializing and writing new payload
   cells; dictionary copies share immutable matrix pointers.
3. Logical addresses are opaque, and word size covers every issued address,
   including discarded temporary query branches.
4. Total-storage summation covers all performed edits, including ancestors
   whose own handles are no longer retained. Only online time and per-edit
   allocation are independent of other retained scenarios.
5. The singular-safe static index may invert known-invertible component
   products. It never inverts a potentially singular path or divides by a
   message.
6. Interval-copy bounds include both input supports, even if the output has
   few or zero patches. Both inputs use the same immutable baseline and
   absolute coordinates.
7. Range folds allocate no persistent AVL nodes; temporary monoid values and
   summary objects are still allowed.
8. Bulk update bounds separate construction from reclaiming discarded
   historical versions.
9. The tree semantic checker now explicitly asserts that every interior
   vertex of a compressed leg, including the first interior vertex, has no
   changed unary factor.

The final integrated reproduction run passed all three suites. The complete
arbitrary-tree worst-case top-tree adapter remains a proved construction,
not an executable claimed by this package. The complete tested data
structure executable is the path specialization; the generic persistence
compiler is also complete and tested.
