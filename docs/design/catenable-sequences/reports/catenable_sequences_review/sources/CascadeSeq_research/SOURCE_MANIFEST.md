# Source manifest

Review date: 2026-12-03 (America/Los_Angeles).

GitHub connector read-only retrieval, primary-source web research, and local text review. No repository changes.

## Repositories

### VladimirReshetnikov/ProveIt

Observed main commit: `6b7d45bcbdb627e157ccb140e7a5ea60baadcc60`.

Catalog: `docs/design/README.md`; blob `4ac7a5a7728aeca5033d6fb4984812d3e061a8aa`. All eleven catenable-sequence catalog entries reviewed; unrelated sections not proof-audited.

- [docs/design/catenable-sequences/spine_finger_tree/spine_finger_tree.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/spine_finger_tree/spine_finger_tree.tex): observed blob `88bd46b98214fc55b625838411868171687d8daf`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/fusion_spine_deque/fusion_spine_deque.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/fusion_spine_deque/fusion_spine_deque.tex): observed blob `539becfd7d370a322bd7210039c0d9d48c947675`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/acted_fusion_spine_deque/acted_fusion_spine_deque.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/acted_fusion_spine_deque/acted_fusion_spine_deque.tex): observed blob `9d641b33661f4b65657c96e97dd858e63628eaeb`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/loglog_fusion_deque/loglog_fusion_deque.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/loglog_fusion_deque/loglog_fusion_deque.tex): observed blob `e78ab73b77e976b4f077df843e2a66728f3f1cf9`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/SeamDeque_research_2026-12-03/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/SeamDeque_research_2026-12-03/paper.tex): observed blob `0e0a3a8220d69f315b36c78da55f2e63ce41e8df`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/FrameDeque_research/paper/pcd_paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/FrameDeque_research/paper/pcd_paper.tex): observed blob `11f6a455e0405e10de5bcd0ff0b286456d4c96c8`. Full text retrieved; relevant mechanism and claim boundary inspected.
- [docs/design/catenable-sequences/ResidualRope_research_2026-12-03/paper/residual_rope.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/6b7d45bcbdb627e157ccb140e7a5ea60baadcc60/docs/design/catenable-sequences/ResidualRope_research_2026-12-03/paper/residual_rope.tex): observed blob `55e1bec9c62bf1d007d43ac862397c638c0def04`. Full text retrieved; relevant mechanism and claim boundary inspected.

### VladimirReshetnikov/Durable7

Observed main commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

- [src/Python/src/durable7/finger_tree/range_update_sequence.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/range_update_sequence.py): observed blob `d7dadde1fa411d2ec9155a14e66e9e558fbc113c`. Full text retrieved at pinned commit; algebra contract and relevant implementation inspected.
- [src/Python/src/durable7/finger_tree/contextual_rank_sequence.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/contextual_rank_sequence.py): observed blob `e57899b522d92a183fe376df2449c29581203ce1`. Full text retrieved at pinned commit; algebra contract and relevant implementation inspected.

## Primary literature

- [Hinze and Paterson 2006; erratum](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html)
- [Kaplan and Tarjan 1999](https://collaborate.princeton.edu/en/publications/purely-functional-real-time-deques-with-catenation/)
- [Brodal, Makris, Tsichlas 2006](https://cs.au.dk/~gerth/papers/esa06trees.pdf)
- [AtCoder Lazy Segtree contract](https://atcoder.github.io/ac-library/production/document_en/lazysegtree.html)
- [Laaksonen, polynomial updates](https://cses.fi/book/book.pdf)
- [Blelloch, Prefix Sums and Their Applications](https://www.cs.cmu.edu/afs/cs.cmu.edu/project/scandal/public/papers/CMU-CS-90-190.html)
- [Elliott, Scan and FFT, DOI 10.1145/3110251](https://conal.net/papers/generic-parallel-functional/)
- [containers-0.8.1 accumulating scan source](https://downloads.haskell.org/~ghc/10.0.0.20261109/docs/libraries/containers-0.8.1/src/Data.Sequence.Internal.html)

## Scope

Original proposed combination with proved specialized operation bounds; targeted prior-art search, not an exhaustive historical priority determination. No claimed correctness of outside research is required by the construction.

Original implementation and paper. Retrieved third-party/repository texts are not bundled as copied sources.

Repository identifiers record the retrieved source context. The full directory listing and main-ref observation were separate read-only calls; the observed blob IDs are the precise file identifiers.
