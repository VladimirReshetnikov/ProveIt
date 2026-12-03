# Proof audit

- [x] All path labels include arrow identities; parallel arrows are not merged.
- [x] Weighted P/S recurrences prove heavy chains and at most 1+2 floor(log2 D) runs per path; singleton runs and chain re-entry are permitted.
- [x] Balanced pair rectangles partition ordered pairs; intersections partition cut triples.
- [x] Output routes correspond to actual paths, not fictitious endpoint pairs. Every formal monomial is counted once.
- [x] Grouping by two node depths makes input coordinates disjoint. Mixed monomials cannot occur because a common cut vertex uniquely determines both rectangles at their fixed depths.
- [x] Output collisions: a fixed run appears at most once in a depth group; a path cannot meet the same nonempty cut interval twice in a DAG. Thus each output gets at most g block entries.
- [x] Binary mask proof works over every field: a dimension-r subspace intersects the binary cube in at most 2^r points; conditional rank increment probability is at least one half. The union bound requires at most D output sets per group, not the number of monomials.
- [x] The reverse reduction is a linear restriction of a direct sum of independent copies; sharing inputs between copies is a permitted linear map. Decoding uses no nonlinear operations.
- [x] Ordinary and asymptotic rank monotonicity and direct-sum *upper* bound for repeated copies suffice; no unproved general rank additivity is used.
- [x] Heterogeneous blocks are binned by all three dimensions. A common maximizer is invoked only within each padded base-shape bin.
- [x] Uniform rectangular circuit bound uses a finite rational exponent grid and arbitrary fixed slack, not an unproved uniform bound over varying real shapes.
- [x] All coordinate accumulation fits the sum of output flattening ranks; the unit proves the global rank floor D.
- [x] Compact shape counts use weighted dynamic programming, not path enumeration; explicit arrow lists give a polynomial bound on the bit lengths of path counts. The factor-16 integer certificate combines factor-eight padding and factor-two exponent rounding.
- [x] Hourglass lower restriction uses distinct source-to-chain and chain-to-sink input coordinates; upper algorithm handles source/sink endpoint cuts once and central cuts by a rectangular product.
- [x] Finite exact verification executed; proof does not depend on the random regression inputs.

Limits: no independent upstream validation; no machine-formalized new proof; no bit bound for actual field operations or full circuit generation; no exact finite-size gate-count approximation; no per-instance inversion lower bound; no global novelty certification. Mask existence is nonuniform for the lower bound and does not require an algorithm that finds masks quickly.
