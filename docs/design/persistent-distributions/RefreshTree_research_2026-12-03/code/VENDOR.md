# Third-party source provenance

`ratio_bridge.py` is an unmodified copy of
`ratio_bridge/code/ratio_bridge.py` inside
`docs/design/RatioBridge_2026-12-03.zip` from
VladimirReshetnikov/ProveIt.

- Repository snapshot: `0798ded600282085b8aa3df6e00bdca9f4d20da2`.
- Archive Git blob: `a0e78b5b9d47b3dc1c9d112dec82594b3cdac872`.
- Vendored source SHA-256: `3130933eb4e647166be05ce608e1adf67b361702385dfc08445816975dd5f01e`.
- Source URL: <https://github.com/VladimirReshetnikov/ProveIt/blob/0798ded600282085b8aa3df6e00bdca9f4d20da2/docs/design/RatioBridge_2026-12-03.zip>.
- License: MIT No Attribution, copyright 2026 ProveIt Contributors.
- Exact repository license is copied as `LICENSE.third-party`.
- License Git blob: `9ba84db3ce7197b149cadca52befe271bda64d8b`.

The module supplies the persistent weight tree, proportional-run extraction,
and exact common/residual sampling. RefreshTree adds the labelled sample-pool
representation and batch refresh algorithm in a separate module. The original
RatioBridge paper explicitly lists output-sensitive batch refresh as future
work. No ScaleSampleTree code is vendored: its floating-point BTPE sampler is
not used by the exact-rational implementation.
