# CascadeSeq

## Catenable persistent sequences with constant-time cumulative transforms

Research package prepared for Vladimir Reshetnikov, December 3, 2026.

The principal files are **cascadeseq.pdf** and its complete source,
**cascadeseq.tex**. The paper gives the representation, complete algebraic
proofs, the structural complexity argument, prior-art comparisons, examples,
limitations, and further research questions.

### Result

CascadeSeq makes supported whole-sequence cumulative transformations into
constant-time root operations, with logarithmic indexed access, editing,
splitting, concatenation, and interval transforms. All bounds are worst case
for fixed policy parameters and remain valid under branching and shared
self-concatenation.

Two action families are implemented:

1. **Semilattice scans.** Inclusive prefix/suffix minimum, maximum, fixed-width
   bitwise AND/OR, or another fixed commutative idempotent operation. A tag has
   one of five modes and one clamp/constant value.
2. **Graded numerical scans.** Records have a fixed number of ordered channels.
   A source channel can contribute a prefix sum or permitted higher integral
   to a higher channel. Lower-triangular affine actions, destination resets,
   positional binomial-polynomial drifts, and reversal remain in a closed
   bounded-size algebra.

The new mechanism is a contextual tag restriction: the action on one child
can depend on the other child's original summary. Normalized composition
prevents the number of preceding scans from appearing in later operation
bounds.

### Exact scope

The improvement is over explicitly computing supported scan results in an
ordinary sequence representation. It is **not** a claim of faster generic
concatenation or of domination over every existing specialized data structure.
The reference core is an AVL rope: endpoint updates cost logarithmic time,
whereas finger trees have constant amortized endpoints.

Whole transforms return editable implicit sequences. Explicit enumeration is
linear. Numerical bounds count ring operations for fixed channel dimension;
Python integer bit costs are additional. Repeated in-place scalar integration
is not a supported operation. Positive-order numerical scans must respect
the channel grading.

Operations have snapshot semantics. After computing a prefix field, a later
source edit does not retroactively recompute that field. A new scan can
refresh it. An interval scan starts at that interval's own zero/identity
boundary, while splitting an already scanned result preserves its old carry.

The novelty claim is a proposed new integration with proved specialized
bounds. A targeted search did not find this exact combination, but historical
priority is not established exhaustively. No unverified theorem from ProveIt's
other research proposals is assumed.

## Contents

| Path | Content |
| --- | --- |
| cascadeseq.pdf | Compiled paper |
| cascadeseq.tex | Complete editable LaTeX source |
| code/context_rope.py | Immutable contextual AVL sequence |
| code/semilattice_actions.py | Semilattice scan policy |
| code/jet_actions.py | Numerical scan algebra and boundary formulas |
| code/demo.py | Checked examples |
| code/test_*.py | Algebra, persistence, and independent integration tests |
| code/experiments.py | Reproducible structural-operation probes |
| code/make_figures.py | Regenerates figures from recorded CSV data |
| results/ | Test output, validation JSON, exact counts and LaTeX table |
| figures/ | PDF and PNG of the paper's count plots |
| CLAIMS.md | Supported claims and boundaries |
| PROOF_AUDIT.md | Proof and implementation review notes |
| SOURCE_MANIFEST.md | Sources and inspected repository paths |
| source_manifest.json | Machine-readable source identifiers |
| reproduce.py | Test, experiment, figure, and PDF build driver |
| SHA256SUMS | Archive-content checksums |

## Try the examples

Python 3.10 or later is required. Core code and tests need no third-party
packages.

    python3 code/demo.py

For the numerical policy, use JetActions.element to make immutable canonical
tuples, especially for modular arithmetic:

    from context_rope import Rope
    from jet_actions import JetActions

    p = JetActions(q=2)
    x = Rope.from_values(p, [p.element((u, 0, 0)) for u in (2, 3, 1, 4)])
    y = x.apply(p.replace_with_scan(dst=1, src=0))
    z = y.apply(p.replace_with_scan(dst=2, src=1))
    assert z.get(3) == (4, 10, 23)
    assert z.slice(2, 4).to_list() == [(1, 6, 13), (4, 10, 23)]
    assert x.get(3) == (4, 0, 0)

Put code/ on Python's module search path when using the modules from another
directory. The demo script does this naturally by residing beside the modules.
Ropes joined together must share the same policy object. Values and policy
parameters must remain immutable after construction.

## Reproduce

Run individual stages:

    python3 reproduce.py --tests
    python3 reproduce.py --experiments
    python3 reproduce.py --figures
    python3 reproduce.py --paper

Or run all stages:

    python3 reproduce.py --all

Tests run sequentially. Figures require matplotlib; the supplied figures
already suffice to rebuild the paper. The driver prefers Tectonic when
available, then a functioning pdflatex installation. This delivery was built
with Tectonic 0.17.0 using cached TeX resources.

The direct test command is:

    python3 -m unittest discover -s code -p 'test_*.py' -v

## Observed validation

All 15 unit-test groups passed. The checks include:

- 81,675 exhaustive semilattice composition cases.
- 900 randomized numerical algebra cases, including moduli 2, 12, and 101.
- 6,000 mixed numerical operations under branching persistence.
- 9,140 complete expanded-value comparisons, 9,140 independent summary
  comparisons, and 9,140 structural audits.
- 216 every-cut checks after a singular scan and reversal, plus 84 cuts
  through aliased repeated blocks.
- A 10,000-transform numerical history with sixteen tag-coefficient positions
  and six summary-coefficient positions throughout.

The numerical integration tests also cover composite rings modulo 6 and 8.
Expected values use explicit scans and direct polynomial evaluation, not the
tested normalization or boundary formulas.

The scaling data are **structural operation counts**, not wall-clock speed
claims. The largest logical sequence in that probe has 1,048,576 elements,
represented by a shared concatenation DAG. Its prefix scan allocates one
node and pushes no tag. Materialization remains linear in logical output.

The code is a research reference implementation. The paper has mathematical
proofs and executable checks, but it has not been formally verified in Lean
or Rocq and has not been externally peer reviewed.
