# Sources and review scope

Review date: **December 3, 2026** (America/Los_Angeles).

This inventory records the sources used to position DriftTree and choose its
comparison baselines. It distinguishes repository documentation from code and
targeted reading from a complete audit. Repository and literature claims were
used as descriptions of prior interfaces; this project did not independently
verify all their proofs or run their test suites. The DriftTree bounds are
proved in the accompanying paper without importing the recent conditional
algebraic results in ProveIt's theorem catalog.

## 1. Repository snapshots

| Repository | Snapshot used | Scope |
| --- | --- | --- |
| [VladimirReshetnikov/Durable7](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c) | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | README, catalog and selected proposals; partial inspection of two Python implementation files. |
| [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt/tree/6998f3dd7e99c11b3be1ec948302001123aee1ee) | `6998f3dd7e99c11b3be1ec948302001123aee1ee` | Design directory and catalog; retrieved AffineMerge and BoundaryPatch LaTeX sources with targeted reading of their representation, interfaces and comparison sections. |

### Durable7 paths inspected

All paths below are relative to the Durable7 snapshot above. The review did
not inspect every file, every language port, or the full implementation of
either selected Python structure.

| Path | Actual inspection |
| --- | --- |
| `README.md` | Full README. Blob: `a8e25464f331843ffff78c4a2b03df86ef592d43`. |
| `docs/reference/data-structure-catalog.md` | Retrieved catalog; displayed portions used for orientation. |
| `docs/proposals/new-data-structures-2026-07-09.md` | First approximately 15,000 characters. |
| `docs/proposals/benchmark-independent-next-structures-2026-07-14.md` | First approximately 15,000 characters. |
| `docs/proposals/persistent-run-delta-vector-2026-07-29.md` | First approximately 15,000 characters, including the proposed interface and scope. |
| `docs/proposals/persistent-delta-map-2026-07-25.md` | First approximately 15,000 characters. |
| `src/Python/src/durable7/finger_tree/range_update_sequence.py` | First approximately 16,000 characters, including the implicit AVL representation and raw node construction. |
| `src/Python/src/durable7/finger_tree/persistent_run_delta_vector.py` | First approximately 16,000 characters, including interface documentation and private helpers. |

The range-update code examined constructs immutable AVL nodes. The inspected
raw-node construction path allocates a node rather than interning it. This
observation concerns that path; it is not a claim that Durable7 contains no
canonical structures elsewhere. The run-delta interface documents a checkpoint
and exact dirty-run reporting, and excludes several bulk operations from that
particular interface. These are scoped comparators, not a full performance
evaluation of Durable7.

### ProveIt paths inspected

All paths below are relative to the ProveIt snapshot above.

| Path | Actual inspection |
| --- | --- |
| `docs/design/` | Directory listing and family organization. |
| `docs/design/README.md` | Full catalog retrieved and saved for review. Blob: `02afdd22b2b1ce6e70eab0427bafba0fcc719ad3`. |
| `docs/design/persistent-collections/AffineMerge_research_2026-12-03/paper.tex` | Full LaTeX source retrieved; abstract, model, affine-in-reference-value descriptors, three-way semantics, and related-work sections examined. |
| `docs/design/persistent-collections/BoundaryPatch_research_2026-12-03/paper/paper.tex` | Full LaTeX source retrieved; reference-relative mismatch model, supported operations, claimed bounds, and prior-art positioning examined. |
| `docs/design/persistent-distributions/cdfmerge_research_2026-12-03/` | Catalog entry only. Its full paper and implementation were not independently audited. |

The catalog was also used to identify nearby families, including canonical
ropes, affine and projective sequence comparisons, ContextDelta, distribution
bridges, and sparse-deviation indexes. Mention of these families does not imply
that every underlying manuscript or code artifact was read.

The quadratic descriptor separation in DriftTree is a proof about the explicitly
stated affine-in-reference-value-plus-exceptions model. It is not an empirical
benchmark of AffineMerge or a lower bound for every extension of its interface.

## 2. Primary literature

The sources below were opened or retrieved through their author, publisher,
conference, or preprint pages. The review examined the relevant abstracts,
definitions, and/or methodological passages rather than rechecking every proof
and experiment. The bibliography keys are those used by `paper/drifttree.tex`.

| Key | Primary source | Use and inspected scope |
| --- | --- | --- |
| `filliatre2006` | Jean-Christophe Filliâtre and Sylvain Conchon, *Type-Safe Modular Hash-Consing*, ML 2006. [Author PDF](https://usr.lmf.cnrs.fr/~jcf/ftp/publis/hash-consing2.pdf) | Smart constructors, maximal sharing, exact identifiers, full-key equality and memory-management qualifications. Relevant introductory and implementation passages read. |
| `liljenzin2013` | Olle Liljenzin, *Confluently Persistent Sets and Maps*, 2013. [arXiv](https://arxiv.org/abs/1301.3388) | Canonical treaps, hash-consing, skipping equal subtrees and conflict-detecting melding. Abstract and stated operation bounds inspected. |
| `lai1996` | Y.-T. Lai, M. Pedram and S. B. K. Vrudhula, *Formal Verification Using Edge-Valued Binary Decision Diagrams*, IEEE Transactions on Computers 45(2), 247–255, 1996. [DOI](https://doi.org/10.1109/12.485378), [author-hosted preprint](https://mpedram.com/Papers/evbdd_tcomp.pdf) | Canonical numerical decision diagrams and additive structure. Relevant definitions and operation discussion read; the author-hosted preprint has different pagination from the journal article. |
| `sanner2005` | Scott Sanner and David A. McAllester, *Affine Algebraic Decision Diagrams (AADDs) and their Application to Structured Probabilistic Inference*, IJCAI 2005, 1384–1389. [Conference page and full-text extraction](https://ijcai.org/proceedings/2005/181) | Affine normalization and canonicity; additive and multiplicative compression. Relevant definitions and canonicity statements inspected. |
| `bryant1995` | Randal E. Bryant and Yirng-An Chen, *Verification of Arithmetic Circuits with Binary Moment Diagrams*, DAC 1995. [Author PDF](https://www.cs.cmu.edu/~bryant/pubdir/dac95a.pdf) | Canonical arithmetic representations through moment decompositions. Introductory representation and decomposition sections inspected. |
| `gawrychowski2018` | Paweł Gawrychowski, Adam Karczmarz, Tomasz Kociumaka, Jakub Łącki and Piotr Sankowski, *Optimal Dynamic Strings*, SODA 2018; preprint 2015/2016. [arXiv](https://arxiv.org/abs/1511.02612) | Existing split, concatenation, comparison and LCP guarantees. Preprint abstract and stated interface inspected. No new lower bound is inferred for DriftTree from this paper. |
| `hinze2006` | Ralf Hinze and Ross Paterson, *Finger Trees: A Simple General-Purpose Data Structure*, Journal of Functional Programming 16(2), 197–217, 2006. [Author page](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html) | Persistent measured sequences and the different scope of general sequence operations. Author summary, representation and correction notes inspected. |

## 3. Additional primary sources consulted

These informed the novelty assessment but are not separate dependencies of the
DriftTree theorems and need not all appear in the paper's bibliography.

- Pierre Roux and Radu Siminiceanu, *Model-Checking with Edge-Valued Decision
  Diagrams*, NFM 2010. [NASA record](https://ntrs.nasa.gov/citations/20100024139),
  [proceedings](https://shemesh.larc.nasa.gov/NFM2010/proceedings/NASA-CP-2010-216215.pdf),
  [author report](https://perso.ens-lyon.fr/pierre.roux/media/reportM1.pdf).
  The group-valued representation and canonical root-value/node form were inspected.
- *Taylor Expansion Diagrams: A Compact, Canonical Representation with
  Applications to Symbolic Verification*.
  [Author PDF](https://www.ecs.umass.edu/ece/labs/vlsicad/papers/ted-date02.pdf).
  The derivative-based decomposition and canonicity discussion were inspected.
- Hélène Fargier, Pierre Marquis and Nicolas Schmidt, *Semiring Labelled
  Decision Diagrams, Revisited: Canonicity and Spatial Efficiency Issues*,
  IJCAI 2013.
  [Author PDF](https://www.cril.univ-artois.fr/~marquis/fargier-marquis-schmidt-ijcai13.pdf).
  Relevant discussion of numerical decision-diagram families was consulted.

## 4. What this review establishes

The sources establish that finite differences, persistence, hash-consing,
canonical numerical diagrams, sparse difference traversal and confluent merge
are established ingredients. DriftTree is proposed as their particular
integration around current adjacent-curvature disagreement and exact numerical
selection. Searches included combinations of canonical difference arrays,
persistent arrays, affine merging, edge-valued decision diagrams, binary moment
diagrams and finite-difference representations. A targeted search does not
establish worldwide historical priority.

The proof and experiments support the specified operation bounds and comparator
separations. They do not establish universal optimality, production speedups,
absence of equivalent unpublished work, proof-assistant verification, or
complete correctness of every supplied repository design.
