# Source inventory and dependency ledger

Accessed 1 December 2026 using the GitHub connector. Paths are relative to https://github.com/VladimirReshetnikov/ProveIt/blob/main/ unless otherwise stated. Blob identifiers are SHA-1 content identifiers returned by GitHub; the branch may change after this work.

| Path | Blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `8a9c4b84b53ee170be4884ce77315c18c4b4fe55` | Package inventory, screened for related work |
| `docs/theorems/web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web catalog scope and pins |
| `docs/theorems/web/openai/README.md` | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` | Web family index |
| `docs/theorems/web/openai/number-theory/020-squarefree-quartics-and-power-free/README.md` | `b2383f25febb95ae442881c9f5d45cd911629f16` | Squarefree quartic synopsis |
| `docs/theorems/web/openai/number-theory/020-squarefree-quartics-and-power-free/020.1-squarefree-values-of-quartics-and-power.md` | `bdaf5f9547295cccbe5b4a103f3057abd114683f` | Theorem `thm:density`; fixed-polynomial scope |
| `docs/theorems/web/axiommath/number-theory/erh-totally-real/README.md` | `861646f012da08d78d2ab1bbbc26e28137765104` | Three external literature axioms and proof-status caveat |
| `docs/theorems/web/axiommath/number-theory/erh-totally-real/statements.md` | `d7c4fbb591cdb1854df9816a0811032c7eef871e` | AX-2, totally real pole-removed Dedekind zeta nonvanishing |
| `docs/theorems/packages/number-theory/prime_splitting_gumbel_research/prime_splitting.tex` | `41d0ab9b1e8bf820622dd57994916fe9cfb1dba2` | Arithmetic sampling and limiting local law, vertical Chebotarev lemma (including sup q_I<1), full-word comparison; imported premise (A) |
| `docs/theorems/packages/number-theory/prime_splitting_transition/paper.tex` | `e8e135682e665b8cf0a840eb2d8474e405d48a93` | Comparison: repeated full-pattern Gaussian–Gumbel theorem |
| `docs/theorems/packages/number-theory/prime_fingerprints/paper.tex` | `e9ef60c55018ad884cc5454bc2bea84239b6029c` | Screened: effective prime tests, not used |
| `Analysis/GeneralizedRiemannHypothesis/README.md` | `6e142fd434789b145cb89dfd8af05a4178993d33` | Surveyed; not needed |

Web catalog pins: OpenAI/math `3344da59991ed94f9ba711217b29c1d760badfa6`; AxiomMath/erh-totally-real `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`. No independent build or verification of these sources was performed. The `web` directory itself was inspected, as were the two directly relevant statement files.

## Classical probability and related literature

- R. Arratia, L. Goldstein, L. Gordon, *Two moments suffice for Poisson approximations: the Chen–Stein method*, Ann. Probab. 17 (1989), 9–25. https://doi.org/10.1214/aop/1176991491. Dependency graph bound used.
- A. P. Godbole, D. E. Skipper, R. A. Sunley, *t-Covering arrays: upper bounds and Poisson approximations*, Combin. Probab. Comput. 5 (1996), 105–117. https://doi.org/10.1017/S0963548300001905. Retrieved in targeted web search for random covering arrays; classical related work on uniform alphabets and fixed strength.
- A. P. Godbole, S. Janson, *Random covering designs*, J. Combin. Theory Ser. A 75 (1996), 85–98. https://doi.org/10.1006/jcta.1996.0065. Retrieved in same search; distinct model.

The prior-art check was targeted, not exhaustive. We did not read every theorem or every report in ProveIt, nor attempt a search of all published and unpublished covering-array results. The paper states the exact new probability argument so priority and correctness can be assessed separately.
