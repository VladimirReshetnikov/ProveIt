# Final review resolutions

The admitted fixed-reference API and main mathematical proof were reviewed
independently. No remaining mathematical or semantic gap was identified.
The following concrete points were corrected or made explicit before delivery:

1. Whole paint is constant-time only with a prepared baseline-specific literal
   (or direct dense-ID lookup). Raw sorted-palette lookup is charged.
2. Dense palette declaration can contain unused IDs. Its size S is charged as
   O(n+S); the ordinary palette has at most n labels.
3. History space counts ordinary edits inside one baseline family. Rebuilding
   a new reference is charged again and does not have O(1) checkpoint semantics.
4. Empty references have zero template boundaries; the 2(q-1) identity is stated
   for nonempty references. Alternating n/2 witnesses explicitly use even n.
5. Equal mismatch masks are not payload equality. Both value roots and mask
   roots are copied, and tests distinguish two absent literals.
6. Materialization uses an explicit DFS stack, replacing recursive yield-from
   delegation that could add height-many steps per emitted scalar.
7. The diagnostic validator now uses mask-tree validation plus an independent
   linear run oracle, avoiding one rank lookup per coordinate.
8. Counter labels explicitly exclude constant-size wrappers and reclamation.
9. Standard lazy range painting, persistent rank/select, and interval indexing
   are credited; asymptotic comparisons are scoped to named interfaces and
   representations. Global historical priority is not asserted.

The reproduction log and validation_summary.json were generated from the final
code after these changes. The manuscript and figures were visually inspected.

