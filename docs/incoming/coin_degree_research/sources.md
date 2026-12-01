# Source and verification record

Accessed via the GitHub connector on November 30, 2026:

- [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md), blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`. Survey only.
- [openai/math README](https://github.com/openai/math/blob/main/README.md), blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`. Survey only.
- [openai/math CONTENTS](https://github.com/openai/math/blob/main/CONTENTS.md), manuscript catalogue. Survey only, family 192 chosen.
- [OpenAI, Unbounded Violations of the Square-Root Degree Bound (26 September 2026)](https://github.com/openai/math/tree/main/preprints/Unbounded-Violations-of-the-Square-Root-Degree-Bound-September-26-2026). Theorem 1.1 is the sole new research theorem imported.
- [Family 192 formalization scope](https://github.com/openai/math/blob/main/lean/docs/192.md).
- [Comparator statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SquareRootDegree.lean), blob `ff65933e4d424357a4c233ad4a215049a80f0757`. Checked statement text; it uses real Fourier degree and Boolean signs. The `sorry` is the comparator challenge placeholder, not a claim that a proof was replayed.
- [Lean proof entry point](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/BooleanFunctions/Main.lean), blob `d84d3a69c248573fbb19fdd42789918e77ac8424`.
- [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md), blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. Survey only.

Public literature/background consulted:

- [Plectis Atlas HTML transcription of OpenAI's manuscript](https://wcook04.github.io/plectis-atlas/papers/Unbounded-Violations-of-the-Square-Root-Degree-Bound-September-26-2026.html): introduction and original observation-based amplification context; not an independent proof check.
- [Brody and Verbin, The Coin Problem, and Pseudorandomness for Branching Programs](https://www.cs.swarthmore.edu/~brody/papers/CoinProblemFullVersion.pdf): abstract/background on biased coin testing and sample-count benchmark. Not used as a proof premise.

A targeted search for exact Boolean degree in coin discrimination and bias amplification did not establish priority. The underlying complex-dynamical linearization is classical in spirit; the manuscript proves the needed version directly. All mathematical dependencies other than the explicitly imported family-192 theorem are standard results with the key transfer and asymptotic arguments proved in the note.
