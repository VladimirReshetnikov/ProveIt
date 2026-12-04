# Final review and verification disposition

## Outcome

The manuscript, implementation, tests, and recorded experiments describe the
same construction. The main sampler is `series_random.bounded_geometric`;
the independently implemented `exact_random` sampler remains available as a
slower alternate. All 25 final tests passed, including the default-sampler
integration test. The full transcript is in `artifacts/test_results.txt`.

## Disposition of independent review comments

1. **Power-coin random-bit claim:** corrected. The paper describes the
   implementation's conditional finite-denominator fallback, including the
   exponent-one direct rational coin. Its claim is expected constant
   arithmetic work/uniform-integer draws, with `O(B+1)` expected power-coin
   bits and explicit bit-size qualifications.
2. **Random work versus realized output:** corrected. The deterministic
   number of gap calls is at most `r+K`; aggregate expected random work is
   `O(r+E[K])`. The paper does not claim worst-case time for every bitstream.
3. **Rare denominator growth:** corrected. The sampler avoids eager
   denominator exponentiation and an obligatory linear scan. Rare paths can
   reach the final polynomial term; their temporary space is charged
   separately from persistent pool nodes.
4. **Positive pool size:** stated for formulas involving `1/M` and sample
   means. Empty pools have a separate constant-time refresh path.
5. **Default backend:** switched to the series sampler before the final
   integrated suite and experiments; the relevant source hashes in the
   benchmark metadata match the files included in this archive.

## Mathematical checks

- Constant run likelihood ratios use separately normalized P and Q masses.
- Both-zero gaps, removed support, revived support, and disjoint supports are
  handled without invalid ratios or residual sampling at zero mass.
- Rank and selection always read the frozen source occurrence root, while
  repairs create a different root.
- Rejected source and residual target supports are disjoint. Therefore every
  reported update actually changes the sample's key.
- The product-law theorem is conditional on a valid iid source law given the
  selected pair. Adaptive target or parent selection from observed samples
  is explicitly not covered automatically.
- The unconditional change count is binomial; the conditional count for a
  fixed realized source pool is generally Poisson-binomial.
- Expected Hamming optimality is distinguished from whole-vector maximal
  coupling and from a universal data-structure runtime lower bound.
- The lower bound on report cost applies because changed labels are explicit
  output, rather than an implicit lazy remapping.

## Experimental and source accounting

The 708 benchmark trials and 74,145 actual replacements are reproducible from
the archived seeds and code. The size experiment reuses one initially iid
source per size and correctly records its conditional expected replacements.
The scan baseline counts M necessary inspections; no timing measurement for
an unimplemented competing library is claimed. Dense changes are reported
as well as sparse ones. Initial pool work, retained O(M) storage, and
geometric-only random-bit counters are identified explicitly.

The unchanged RatioBridge backend is attributed and licensed. The paper
credits prior maximal coupling, conditional particle-resampling, reservoirs,
subset sampling, exact geometric generation, and the earlier proposal to
study bulk RatioBridge refresh. Novelty is limited to the proposed complete
indexed persistent interface and its combined bound, not certified worldwide
priority. This is written-proof and executable validation, not Lean/Rocq
formalization.

## Document review

The compiled PDF was rendered and all pages were visually inspected using
contact sheets, with the plot also inspected at full resolution. No clipped
equations, overlapping text, unresolved references, or overfull boxes remain.
One harmless underfull paragraph warning is present in TeX's log. All source
tables and figures needed for compilation are included.
