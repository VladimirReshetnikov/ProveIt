# Source and novelty audit

Reviewed December 3, 2026. Only primary research, author sources, and the
specified repositories are relied on for comparisons.

## Repository snapshots

- Durable7: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`
  - https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c
  - README, data-structure catalog, field-guide sources, and research proposals
    informed the baseline survey. Persistent collections themselves do not
    provide the sample-law migration implemented here.
- ProveIt: `2ecaebad05609d98301325ada751e364b54c0ebe`
  - https://github.com/VladimirReshetnikov/ProveIt/blob/2ecaebad05609d98301325ada751e364b54c0ebe/docs/design/README.md
  - Closest reviewed design family: `docs/design/persistent-distributions/`.
  - Rank-Transport Reservoirs paper:
    https://github.com/VladimirReshetnikov/ProveIt/blob/2ecaebad05609d98301325ada751e364b54c0ebe/docs/design/persistent-distributions/rank_transport_reservoirs/paper/paper.tex
  - Main distinction: nonuniform fixed-cardinality law, changing quota and
    cohort odds, rather than uniform subsets under population changes.

## Closest prior work

| Source | Relevant result | What QuotaBridge proposes beyond that reviewed statement |
| --- | --- | --- |
| Chen and Liu, Statistica Sinica 7 (1997), 875–892, §4 Procedure 2 and Table 4 | Open-market sampling already supplies nested conditional-Bernoulli growth | Compiled persistent local updates and change-sensitive work |
| Tarlow et al., UAI 2012 | Exact recursive-cardinality inference and sampling on trees | Coupled reuse of an already realized sample |
| Vieira, *Conditional Poisson Sampling*, October 28, 2026 | Product-tree split sampler, fresh O(k log n) sampling | Additional all-quota CDF tables and O(d log(1+n/d)) local resizing |
| Adamczak and Polaczyk, ALEA 20 (2023), Lemma 7.1 | Explicit adjacent-cardinality covering kernel | A tree kernel requiring no fresh full sample |
| Grafström and Matei, JOS 31(4) (2015), 649–672 | Conditional-Poisson sample coordination | Exact local work and both optima for one fixed-cohort tilt |
| Pemantle and Peres, arXiv:1108.0687v3, Proposition 2.3 | Covering between consecutive cardinality conditionals of strong Rayleigh measures | The data-structure bound; existence is not claimed as new |

Primary URLs:

- https://www3.stat.sinica.edu.tw/statistica/oldpdf/A7n44.pdf
- https://proceedings.mlr.press/r10/tarlow12a.html
- https://timvieira.github.io/conditional-poisson-sampling/conditional-poisson-sampling/
- https://alea.impa.br/articles/v20/20-48.pdf
- https://journals.sagepub.com/doi/10.1515/jos-2015-0039
- https://arxiv.org/pdf/1108.0687

Application context: Meister, Amini, Vieira, and Cotterell, *Conditional
Poisson Stochastic Beam Search*, EMNLP 2021, 664–681:
https://aclanthology.org/2021.emnlp-main.52/

## Claims deliberately kept separate

- QuotaBridge does not invent nested sampling or product-tree sampling.
- Its O(nR) metadata is more expensive than the reviewed fast polynomial
  preprocessing; this is a preparation-versus-update tradeoff.
- The asymptotic advantage is relative to named fresh-sampling/list-sequential
  approaches and the full-output interface, not a universal lower bound.
- Cohort repair is exact and doubly optimal for one fixed bipartition tilt.
  Arbitrary simultaneous reweightings and changing groups are not covered.
- The hierarchical extension requires positive log-concave quota potentials
  and uses a modified coefficient recurrence. Its top-cohort claim does not
  automatically apply to a deeper group with crossing ancestor potentials.
- The reference API and independent finite verifiers have different roles.
  The latter enumerate distributions and do not implement the fast bound.

## Evidence

The mathematical proofs were separately reviewed for interlacing, marginal
induction, tree-frontier cost, exact integer boundaries, and cohort
optimality. The review led to explicit rational-input, fixed-tree, version-
binding, and pointer-model qualifications. This was a reasoning review,
not a machine-checked formal proof or external peer review.

Exact test logs and operation-count CSV are included under `results/`.
The finite checks support the proofs and do not establish novelty. Targeted
literature searches found no matching local persistent resize bound; a
broader independent literature review remains appropriate before publication.
