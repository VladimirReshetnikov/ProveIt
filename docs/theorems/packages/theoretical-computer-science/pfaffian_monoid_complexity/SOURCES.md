# Sources and provenance

Retrieved via the GitHub connector, ProveIt main branch, December 2, 2026. Blob SHAs identify the inspected files; the vendor snapshots are taken from the web README. The repository was read-only for this task.

| File under docs/theorems | Blob SHA | Use |
|---|---|---|
| README.md | 123c68ad4a35b49324b9fd1e2d44631d88462370 | Main catalog and TCS package screening (99 listed TCS packages) |
| web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 | Web structure, source snapshots, coverage |
| web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e | C01, C02, C09 and other complexity profiles |
| packages/theoretical-computer-science/pit-from-permanent-hardness/README.md | 22473a2c91c42e3c85af10e595d2a3d1b7b86173 | Prior results and scope |
| packages/theoretical-computer-science/pit-from-permanent-hardness/paper/paper.tex | 4ad90d673e438497d5cb800c3927ec47634685a2 | Exact hitting-set assumptions (main theorem and weaker theorem) |
| web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md | 9fe17b4108f523032e234f928483f233a8d5b1f3 | AF-V01, AF-V02 and arithmetic complexity context |
| web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md | a96dc83692307ec16a3f01b75e42f55440d3d06b | Upstream stronger lower-bound context (targeted statement inspection) |

Repository prefix: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/

Vendor commits: anthropics/formal-math `487d55985d80f85f6b749248c513ec43eae38336`; openai/math `3344da59991ed94f9ba711217b29c1d760badfa6`. AxiomMath was noted in the web index but is not used in the proof.

The exact imported assumption is the hitting-set theorem from the local PIT package (explicit integer points, universal degree/variable/circuit-size bound N, uniform generation time). The note does not need the border extension or the conditional ports hypothesis, and does not independently check the hardness-to-randomness argument. The weaker bound is stated separately.

## External overlap check

- Koana and Wahlström, Faster Algorithms on Linear Delta-Matroids, STACS 2025: https://doi.org/10.4230/LIPIcs.STACS.2025.62
- FPT Algorithms over Linear Delta-Matroids with Applications, ESA 2026: https://doi.org/10.4230/LIPIcs.ESA.2026.89
- Kazda, Kolmogorov and Rolínek, Even Delta-Matroids and the Complexity of Planar Boolean CSPs, SODA 2017: https://doi.org/10.1137/1.9781611974782.20
- Eisenbrand, Rohwedder and Węgrzycki, Sensitivity, Proximity and FPT Algorithms for Exact Matroid Problems: https://arxiv.org/abs/2404.03747
- Pfaffian Pairs and Parities: Counting on Linear Matroid Intersection and Parity Problems: https://doi.org/10.1137/21M1421751

These sources establish relevant prior Pfaffian representations, randomized algorithms and edge-CSP work. We do not claim those prior ideas as new. The proposed contribution is the network compiler with arbitrary commutative monoid labels, exact support transfer, large-state quantitative regime, and the structural boundaries. No exhaustive novelty certification is claimed.
