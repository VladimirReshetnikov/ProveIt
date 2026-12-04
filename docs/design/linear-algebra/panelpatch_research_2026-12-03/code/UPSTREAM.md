# Upstream backend

`branchwood.py` is copied, without algorithmic changes, from

https://github.com/VladimirReshetnikov/ProveIt/blob/f4dbaf5eec9db18771d7d238a7f645de3ee6fb0b/docs/design/linear-algebra/branchwood_persistent_matrix_inverse/branchwood.py

as retrieved for this research on 3 December 2026, at Git blob
`62d386ee04eecc6204cf7e2cfa7770da2ec902f8`. This is the
BranchWood reference implementation, credited to its upstream authors.

The new panel, patch-certificate, and support-sandbox interfaces are in
`panelpatch.py`. All supplied numerical kernels use elementary prime-field
arithmetic. The implementation validates algebra and persistence; it does not
implement the assumed fast rectangular multiplication algorithms.
