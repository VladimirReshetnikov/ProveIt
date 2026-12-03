# Source ledger

Retrieved through GitHub on 2026-12-02. Repository: `VladimirReshetnikov/ProveIt`, ref `main`. Blob identifiers refer to retrieved files; the upstream source manuscripts are pinned to the OpenAI snapshot `3344da59991ed94f9ba711217b29c1d760badfa6` as catalogued in `web/README.md`.

| Source file under `docs/theorems/` | Blob SHA | Role |
|---|---|---|
| `README.md` | `123c68ad4a35b49324b9fd1e2d44631d88462370` | main theorem index, scanned for nearby results |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | web catalog coverage and pinned upstream sources |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | section-level scope check |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | candidate selection; not a proof dependency |
| `web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | candidate selection; not a proof dependency |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md` | `9fe17b4108f523032e234f928483f233a8d5b1f3` | candidate selection; not a proof dependency |
| `web/openai/theoretical-computer-science/126-exponential-semidefinite-complexity/126.1-exponential-psd-rank-of-positively.md` | `0f2f60a393dbde08a7f7ba16a881620f5c0c12da` | **assumed theorem:** exponential shifted matching PSD rank |
| `web/openai/theoretical-computer-science/126-exponential-semidefinite-complexity/lean.md` | `a5e5a33cb0019141c28d5f10f99f509033d5f484` | formalization scope: superpolynomial unshifted statements only |
| `web/openai/theoretical-computer-science/131-rapid-mixing-of-graph-switches/131.1-polynomial-mixing-of-the-switch-chain.md` | `ecbf2f812fece70dbea4c40bbe9119409fcd73e9` | **assumed theorem:** mixing and exact sampler |
| `web/openai/theoretical-computer-science/131-rapid-mixing-of-graph-switches/lean.md` | `f4a3a2da210348357f23075e90f3123505450499` | exact sampler outside selected formalized chain bounds |

Also read the OpenAI theoretical-computer-science family index and individual family README files (126, 131, 103, 140, 120, 113). See https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science . The entire 1.3 MB local result inventory and all individual web manuscripts were not exhaustively read.

## Upstream manuscripts

- [OpenAI 126, Exponential PSD rank of positively shifted matching matrices](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026), main theorem `thm:main`. For fixed 0<rho<1, exponential real PSD rank for the matrix whose entries are odd-cut crossing counts minus 1 plus rho. The statement is used as a black box, not independently verified.
- [OpenAI 131, Polynomial Mixing of the Switch Chain for Every Graphical Degree Sequence](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026), main theorem and exact sampling corollary. Used as a black box.

## Other references and related work

- Alexander Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003, Chapter 33, Corollary 33.2a. Standard simple b-factor polytope description; needed only to identify R(0) with the exact polytope. The lower bound and upper bound for R(rho) do not require this identification.
- Sebastian Pokutta, [SDP hardness of approximation via shifted matching reductions](https://lemmata.iol.berlin/sdp-hardness-in-p), November 27, 2026. Related transfer to matching, joins, and odd cut, not a dependency. A targeted web search was performed; not a comprehensive literature review.
