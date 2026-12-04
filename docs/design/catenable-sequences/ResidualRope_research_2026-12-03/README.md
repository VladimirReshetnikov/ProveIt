# ResidualRope

**Editable persistent outputs of finite stateful erasing transformations.**

ResidualRope stores the images of a word under a fixed finite family of
transformations. Applying a registered transformation follows one precomputed
pointer. Its output is immediately an ordinary persistent sequence: indexing,
splitting, concatenation, and subsequent edits use positions in that output.
Old versions remain valid.

The concrete example uses explicit toggle markers. One filter retains payloads
outside marked regions; another retains payloads inside them. Inserting one
marker can change which of an arbitrarily long suffix belongs to each filter.
The representation updates its images through balanced joins and splits.

## What is in this package

| File | Purpose |
| --- | --- |
| `paper/residual_rope.tex` and `paper/residual_rope.pdf` | Mathematical paper, algorithms, proofs, comparisons, and limitations |
| `code/residual_rope.py` | Original standard-library Python reference implementation |
| `code/test_residual_rope.py` | Independent flat-model tests, retained-branch histories, family extension, and reachability checks |
| `code/certify_family.py` | Finite algebra certificate, including all local composition and residual laws |
| `code/experiment_residual_rope.py` | Reproducible structural-work experiments |
| `code/demo.py` | Small executable marker-filtering example |
| `code/demo_modes.py` | Four-mode, seven-action example with noncommuting controls and independent checks |
| `results/` | Recorded verification and experimental outputs |
| `SOURCE_AUDIT.md` | Primary sources, repository comparisons, and the scope of the novelty claim |
| `LICENSE` | MIT-0 license for the original code |

This is a research proposal and tested reference implementation. The claimed
improvement is the precise operation contract in the paper, including a
constant-time replacement by a registered transformed output. The source audit
does not establish historical priority or universal superiority over every
possible augmentation of a sequence data structure.

In particular, phase-annotated Prism sequences can match the small parity
example after suitable suffix relabeling. The paper acknowledges this matching
specialization. The contribution is the general residual-family construction,
its complete split rule, explicit polynomial parameter cost, and current-output
space guarantee.

## Representation and the split rule

Let the family contain `q` functions, including identity. Every function is a
sequential transduction that emits zero or one symbol per input symbol, with no
final output. The family is closed under composition and residuals. For every
input word `P`, the residual map `f -> residual_P(f)` permutes the family.

A plain immutable AVL rope stores one actual word. Each node caches, for every
registered action, its output length and residual state. These are numeric
summaries; a plain node never stores image-rope pointers or a source version.

For a word `w`, a finite control graph has one record `V_f` for each image
`f(w)`. Its outgoing edge for action `g` reaches `V_(g compose f)`.
Transformation follows this edge without allocating a rope node or a new control
record. The construction arrays are discarded: records do not retain an array
of all original roots.

Splitting relies on

```
f(P S) = f(P) residual_P(f)(S).
```

After the identity image is split, the prefix summaries give every cut length
`|f(P)|` and every residual. Splitting each image at its cut length yields the
prefix images and permuted suffix images. Inverting the residual permutation
recovers the complete suffix family. This avoids rescanning or reconstructing a
discarded input.

## Operation bounds

These are worst-case structural-work bounds with constant-time transition,
composition, token-reference, and metadata-integer operations. Let `n` be the
current input length for one-word operations, and the sum of the two current
input lengths for concatenation. The family is compiled in advance.

| Operation | Work | Fresh structural storage |
| --- | ---: | ---: |
| Build from `n` supplied tokens | `O(q^2 (n+1))` | `O(q^2 (n+1))` |
| Read length | `O(1)` | `O(1)` |
| Apply one registered action | `O(1)` | None |
| Retain/fork a version handle | `O(1)` | `O(1)` |
| Index in the current output | `O(log(n+2))` | `O(1)` |
| Split or concatenate | `O(q^2 log(n+2))` | `O(q^2 log(n+2))` |
| Single-token insertion, deletion, replacement | `O(q^2 log(n+2))` | `O(q^2 log(n+2))` |
| Delete or transform one interval | `O(q^2 log(n+2))` | `O(q^2 log(n+2))` |
| Enumerate the current output | `O(n+1)` | `O(log(n+2))` iterator stack |

Inserting `m` newly supplied tokens additionally costs `O(q^2 m)` to build
them; splicing an already-built rope uses the concatenation bound. Scalar
summaries account for the second factor of `q`: there are `q` image ropes, and
each touched plain node maintains `q` summaries. Control-graph construction
uses `q^2` links. For a fixed family these are ordinary logarithmic edit bounds.

From a transformed record for `h(w)`, the reachable control records represent
only images `g(h(w))`. Nonexpansion bounds each of their lengths by the current
output length. A single current handle therefore reaches
`O(q^2 (n+1))` words, even after severe erasure. Deliberately retained historical
versions and garbage awaiting collection have separate storage costs.

## Python API

Run from the package directory or add `code/` to the Python import path:

```python
from residual_rope import Arena, Action, MARK, tokenize, render_tokens

arena = Arena()
source = arena.from_tokens(tokenize("alpha|secret|omega"))
public = source.transform(Action.O)
private = source.transform(Action.H)

assert render_tokens(public) == "alphaomega"
assert render_tokens(private) == "secret"

# All positions below address the current output.
edited = public.insert(5, tokenize("+|draft|+"))
assert render_tokens(edited.transform(Action.O)) == "alpha++omega"
assert render_tokens(source) == "alpha|secret|omega"

prefix, suffix = source.split(6)
assert render_tokens(suffix) == "secret|omega"
assert render_tokens(suffix.transform(Action.O)) == "secret"

# An ordinary object can be a payload. Only MARK itself is a control marker.
payload = object()
objects = arena.from_tokens((payload, MARK, "hidden"))
assert objects.transform(Action.O).get(0) is payload
```

The five actions are:

| Action | Effect |
| --- | --- |
| `I` | Retain every token, including markers |
| `Z` | Return the empty word |
| `A` | Remove markers and retain every payload |
| `O` | Remove markers and retain payloads preceded by an even number of markers |
| `H` | Remove markers and retain payloads preceded by an odd number of markers |

`MARK` is classified by object identity. Payload equality and hashing are not
used. `tokenize` converts the display character `|` to this singleton.

Other methods include `get(i)`, `replace(i, token)`, `delete(start, stop)`,
`range_transform(start, stop, action)`, `concat(other)`, `to_list()`, and
iteration. Positions are nonnegative; ranges are half-open. A range transform
starts its registered action in its own initial state on the selected interval.
Use `.length` for conceptual shared words too large for Python's built-in
`len()` result. Concatenation requires the same stable family object; sharing an
`Arena` also combines diagnostic counts.

`arena.stats.snapshot()` and `reset()` expose structural counters, including
rope allocations, summary entries, joins, splits, indexing steps, family
callbacks, and control records. `validate()` checks the reachable graph and AVL
summaries. It cannot prove a user-supplied family's semantic laws.

## Reproduction

Python 3.10 or newer is sufficient for the implementation and tests; no external
Python packages are required by the core. Run:

```sh
make demo
make test
make experiment
make pdf
```

The PDF target uses Tectonic when available, or runs `pdflatex` twice on
`paper/residual_rope.tex`. Explicit `make pdf-tectonic` and `make pdf-pdflatex`
targets are also available. Tectonic may download TeX resources on its first run.
Plot regeneration uses Matplotlib; `python3 code/experiment_residual_rope.py --no-plot`
regenerates the raw measurements and paper tables without that dependency.
The independent
test runner records `results/verification.json`. The experiment script records
its outputs in `results/`. The recorded experiments measure operation counts,
not a promised wall-clock speedup for production workloads.

## Limits

The action family is finite, fixed, composition-closed, and residual-closed;
its residual maps must be permutations. General parsers, resetting automata,
arbitrary filtering callbacks, and transformations supplied at query time are
outside the theorem. The basic implementation does not support expanding
outputs or final-state output strings.

The bounds count structural operations. Python integer bit complexity,
callback costs, allocator costs, and garbage collection are additional costs.
The control graph can contain cycles, requiring tracing or cycle-aware
reclamation. Constant-time transformation does not promise immediate
constant-time destruction of discarded historical data. Integer/enum action
lookup is the constant-time primitive; string action names are a dictionary
lookup convenience.

The original implementation is licensed under MIT-0. Consult the paper and
`SOURCE_AUDIT.md` for established ingredients and the proposed contribution.
