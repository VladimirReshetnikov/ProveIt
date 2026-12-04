# Intuitionistic PRA proof-existence target

For the shared arithmetic and cross-framework work used by this project,
see the [iPRA unification plan](https://github.com/VladimirReshetnikov/RH/blob/main/Logic/PrimitiveRecursiveArithmetic/UNIFICATION-PLAN.md). This document tracks the exact equation endpoints
and their replay evidence.

The active objective is a Lean proof that the chosen literal equation's
no-positive-solution sentence is equivalent to the chosen formal `Con(ZFC)`
sentence in **intuitionistic** primitive recursive arithmetic. This is a
proof-existence statement, not a request to print a proof and not a proof of
either side separately. Literal iPRA endpoint theorems have passed matching
fixed-snapshot replays. The identified project-object mismatch has since been
repaired on that snapshot, and the 14-variable endpoint rechecked on the
repaired parent; source-current and inherited external-ancestry qualifications
remain as described below.

## Proof size and scope estimate

For the existing 14-variable endpoint, no further Lean lines are required for
the checked core derivability statement under the repository's selected iPRA
and mapped ZFC-refutation definitions. `IPRACurrentNativeZFC.lean` is 24
physical lines but imports extensive shared development. As a footprint, the
1,000 project sources in the manifest for the fresh standard-endpoint closure
have 198,838 physical lines at their pinned hashes. This includes shared code,
comments and definitions, is not a minimal proof size, and excludes external
Foundation and other library sources. The closure is documented in
[`current14-standard-fresh-rebuild-preflight`](research/current14-standard-fresh-rebuild-preflight/README.md).

The [normalized prefix-token transcription](research/current14-seed-readable-prefix-staged-check/README.md)
of the 22 named abbreviations and final equation now has a Lean-checked
standard-iPRA derivability endpoint at the numeral-derived ports. Its tokens
were independently compared with `equation.tex` outside Lean. For that
specified Lean transcription, no further Lean lines are needed to state the
checked endpoint. This supersedes the earlier 500–2,000-line guess for a
formula-to-syntax bridge; it does not prove that TeX or PDF bytes render the
tokens. Fully formal document parsing/rendering remains a separate,
unspecified scope. Replaying all ancestry is not principally a Lean-line
count. These figures do not bound an explicit iPRA proof certificate, which
the derivability theorem does not print.

The [quoted transcription to translated consistency join](research/current14-quoted-translated-endpoint-check/README.md)
also passes [independent terminal audit](reviews/current14-quoted-translated-endpoint-terminal-independent/README.md):
standard iPRA derives its equivalence to Foundation's ZFC consistency sentence
after language mapping and Gödel–Gentzen translation. This is a derivability
statement; it proves neither side, and raw TeX/PDF semantics and complete
source-to-object provenance of the later clients remain separate.
An independently reviewed [coherent-extension preflight](research/current14-coherent-extension-preflight/README.md)
maps a 490-module observed extension of the earlier 1,000-module base. It
found no source/hash conflict in the captured paths, but is not a build:
seven successful stages came from failed parent runs, package and dynamic
ancestry remain partly inherited, and sampled disk headroom was narrow.
The subsequent [guarded incremental rebuild attempt](research/current14-coherent-extension-runner/README.md)
passed six stages and stopped at stage 7: Lean reported excessive kernel memory
under the configured limit. The [independent failure audit](reviews/current14-coherent-extension-runner-failure-independent/README.md)
confirms there is no completed rebuild. A split proof is a possible source
refactor, not a byte-identical replay. The [split K215 check and proof-refactored
module](research/current14-k215-wf-compatibility-check/README.md) have since
compiled under the same limits and passed [independent audit](reviews/current14-k215-wf-compatibility-terminal-independent/README.md);
a coherent extension using this refactor passed 34 stages before another
kernel-memory failure at `FwdCheck09`. A [split proof of that check](research/current14-k215-fwd09-split-retry01-check/README.md)
has since passed [independent audit](reviews/current14-k215-fwd09-split-retry01-terminal-independent/README.md).
A fresh coherent extension using both proof refactors remains a separate build.
The [eight-refactor rebuild attempt](research/current14-coherent-extension-refactor-retry02-runner/README.md)
passed 124 stages, then Lean exhausted its kernel memory limit in
`SplitGeometry59`; its [failure audit](reviews/current14-coherent-extension-refactor-retry02-failure-independent/README.md)
confirms the monitor did not trigger the stop. A proposed 22-way split has
since [compiled in a fresh prefix](research/current14-splitgeometry59-quadratic-partition-check/README.md)
and passed [independent terminal audit](reviews/current14-splitgeometry59-quadratic-partition-terminal-independent/README.md).
The complete coherent extension using this ninth proof refactor remains open.
That extension passed 417 stages and stopped on a kernel-memory failure in
`CurrentAuxiliaryOrder2011`. A generic-cast proof refactor has subsequently
[compiled against individually verified prefix objects](research/current14-auxiliary-order-generic-cast-check/README.md)
and passed [independent audit](reviews/current14-auxiliary-order-generic-cast-terminal-independent/README.md).
The prefix belongs to a failed parent attempt, so this is a feasibility
result rather than a completed coherent build.
A later coherent attempt passed 398 stages before a Lean interpreter memory
exception in `WangTiles942Core`. Separating its two target-count decisions
produced a [successful point-provider feasibility run](research/current14-wang942core-count-split-check/README.md)
with an [independent audit](reviews/current14-wang942core-count-split-terminal-independent/README.md).
That run revalidated successful children of a failed parent; it is not a full
coherent rebuild, and the source/module split is disclosed.
The subsequent [eleven-refactor coherent run](research/current14-coherent-extension-refactor-retry05-runner/README.md)
passed 239 stages before the disk-floor guard stopped it before stage 240.
Its [independent stop audit](reviews/current14-coherent-extension-refactor-retry05-failure-independent/README.md)
confirms that the endpoint and postflight did not run.
The independently reviewed [Carrier65 resumption audit](research/current14-carrier65-retry05-resumption-audit/README.md)
records that this runner requires a fresh output and has no resume path. It
distinguishes the earlier checked normalized-quote standard-iPRA endpoint from
the incomplete coherent replay and the external raw TeX/PDF association.
The independently reviewed [prefix feasibility audit](research/current14-carrier65-retry05-prefix-feasibility/README.md)
checks retained outputs, direct-route records, guard slots and pending output
names. Those non-atomic observations do not establish safe reuse, provider
closure or a continuation runner.
The independently reviewed [continuation design](research/current14-carrier65-retry05-continuation-design/README.md)
projects the recorded prefix into a hypothetical separate root and identifies
the new search-path, immutable-input, companion and postflight obligations.
It is not an executable build or proof that the retained objects can be reused.
The independently reviewed [external-frontier audit](research/current14-carrier65-external-frontier-audit/README.md)
follows recorded prefix and base routes to 65 Mathlib modules, three Foundation
modules and `Init`, and checks bounded retained evidence. Compiled-import,
source-to-object and runtime closure, as well as actual Lean resolution,
remain unverified.
The independently reviewed [external source-frontier expansion](research/current14-carrier65-external-frontier-source-audit/README.md)
records one generation of available source headers from a broader recorded
seed set, including `import all` and `meta import` observations. It leaves
764 names unexpanded and does not establish compiled-object or runtime closure.

The [65-gate graph-to-expression theorem](research/current14-carrier65-dag-expression-retry-check/README.md)
now checks an explicit live circuit for the maintained Lean expression, with
16 additions, 12 subtractions and 37 multiplications, for arbitrary integer
ports and commutative-ring inputs. This is an upper bound under the stated
binary-circuit metric, not a minimality result. The count provider consists
of successful children of an earlier failed outer run, and historical direct
objects remain point-pinned. The comparison with TeX/PDF is external. The
actual norm factor Q now has
an independently audited [degree upper bound of 18](research/current14-carrier65-q-actual-retry-check/README.md)
for arbitrary integer ports, using a checked cancellation identity. The
actual factors Δ, P, U, W and Z have independently audited upper bounds
12, 22, 62, 2 and 46, respectively, in the [non-Q fields
client](research/current14-carrier65-other-fields-check/README.md). A generic
[diagonal degree-transport theorem](research/current14-carrier65-diagonal-degree-retry02-check/README.md)
is also checked. The [whole polynomial has total degree at most 150](research/current14-carrier65-degree-upper-check/README.md)
for arbitrary integer ports; this has passed an [independent terminal audit](reviews/current14-carrier65-degree-upper-terminal-independent/README.md).
The [actual all-equal diagonal has degree 150](research/current14-carrier65-diagonal-whole-check/README.md)
when the first port is nonzero. The [direct polynomial transport](research/current14-carrier65-degree-direct-retry-check/README.md)
now proves exact total degree 150 for every integer-port tuple satisfying that
condition; it passed an [independent terminal audit](reviews/current14-carrier65-degree-direct-retry-terminal-independent/README.md).
The [current-port specialization](research/current14-carrier65-degree-current-check/README.md)
also proves exact degree 150 and passed [independent audit](reviews/current14-carrier65-degree-current-terminal-independent/README.md).
The [maintained in-Lean expression at those ports](research/current14-carrier65-degree-expression-current-check/README.md)
also has exact total degree 150, with an [independent terminal audit](reviews/current14-carrier65-degree-expression-current-terminal-independent/README.md).
The comparison to TeX/PDF remains external. The actual all-equal diagonal
also has an independently audited
[rank bound of 4](research/current14-carrier65-diagonal-rank-check/README.md)
and an [exact W degree of 2](research/current14-carrier65-diagonal-w-retry02-check/README.md)
for arbitrary integer ports. The diagonal c, a, H and Δ degrees 5, 6, 6 and
12 are [checked under nonzero first port](research/current14-carrier65-diagonal-core-binding-retry-check/README.md).

Two independently reviewed external searches examine reductions of this
65-operation integer-leaf graph. A [bounded local rewrite screen](research/current14-carrier65-local-rewrite-search/README.md)
found no improvement within its enumerated one- and two-gate replacement
families. An [unscaled-tail search](research/current14-carrier65-unscaled-tail-search/README.md)
checks a same-positive-zero degree-138 alternative with 66 operations and a
restricted multiplication-sharing lower bound. Neither search establishes
global minimality, and neither is a Lean theorem.

A [conditional 64-operation integer-leaf proposal](research/current14-carrier64-transport-proposal/README.md)
retains fourteen positive inputs. Its forward zero map and circuit identity
have passed external review, but its reverse zero map is open. A subsequent
[symbolic positive zero at the actual ports](research/current14-carrier64-current-full-zero/README.md)
has passed an [independent external audit](reviews/current14-carrier64-current-full-zero-independent/README.md).
The enormous witness is not expanded or Lean-checked, and its existence does
not determine whether the maintained equation has a zero. The proposal is not
a proved replacement.
The distinct [free-`q−F` 64-operation proposal](research/current14-carrier64-free-qminusf-zero/README.md)
also has an externally reviewed symbolic positive zero at the actual ports.
Its direct inverse has a negative coordinate; this does not rule out a
different old witness or settle existential equivalence.
The distinct [free-`Y` 63-operation proposal](research/current14-carrier63-free-y-zero/README.md)
likewise has an independently reviewed symbolic positive zero at the current
ports whose eliminated `q³` divisibility fails. These zero constructions are
external mathematical checks, not new Lean proofs.
An independent [free-`k,c` 63-operation proposal](research/current14-carrier63-free-kc-zero/README.md)
also has a reviewed symbolic positive zero at the current ports; its direct
inverse violates the original positive-coordinate interval. None of these
examples settles unrestricted existential equivalence.
An externally reviewed [positive-zero lemma](research/current14-carrier65-positive-v/README.md)
establishes `V > 0` for the maintained equation using its transport factor.
A related [free-Pell-gap proposal](research/current14-carrier64-free-pell-gap-toy-zero/README.md)
has reviewed toy-port and [actual-port symbolic positive zeros](research/current14-free-gap-current-full-zero/README.md)
that obstruct its natural same-coordinate reverse map. The unrestricted
existential-equivalence question remains open.
An independently reviewed [seed characterization](research/free-pell-gap-seed-characterization/README.md)
reduces ordinary positive-zero existence for that proposal to its first, main
and transport factors being simultaneously 1; it does not establish
equivalence with the maintained equation. The actual-port zero is an external
symbolic construction, not a Lean or PDF theorem.

## Sign14 proof transfer and fixed-constant work

The 93-gate sign14 symbolic expression now has checked native, standard and
Gödel–Gentzen-translated iPRA derivability endpoints. Its [endpoint run](research/nine-sharing-sign14-93gate-endpoint-check/README.md)
and [independent terminal review](reviews/nine-sharing-sign14-93gate-endpoint-terminal-independent/README.md)
use the previously audited all-model bridge. Its exact degree 124 is checked
for the current symbolic ports. This is a fourteen-natural-coordinate
expression; the 93-gate count and correspondence to the external candidate
remain external checks, and it is not the maintained 14-positive-variable
PDF equation. Inherited provider ancestry and the external-file boundary
remain as described in the review.

The [92-gate seed evaluation equality](research/nine-sharing-sign14-92gate-lean-check/README.md)
has independently reviewed Lean evidence over an arbitrary commutative
ring. The [fixed-input expression and polynomial equalities](research/nine-sharing-sign14-92gate-expression-check/README.md),
[model-level zero equivalence](research/nine-sharing-sign14-92gate-model-check/README.md)
and [exact symbolic degree 124](research/nine-sharing-sign14-92gate-degree-check/README.md)
are also checked. The [all-model bridge](research/nine-sharing-sign14-92gate-bridge-check/README.md)
and [native, standard and translated iPRA endpoints](research/nine-sharing-sign14-92gate-endpoint-check/README.md)
also passed independent terminal review. The gate count and candidate AST
comparison are external; PDF and fixed-port byte binding remain separate.
The further [86-gate AST](research/nine-sharing-sign14-86gate-candidate/README.md)
has an independently audited external rewrite and gate count; its structural
correspondence to the Lean expression remains an external check. Its count is
an upper bound under exact ordered subtree sharing, not a minimality result.
The intermediate [90-gate seed](research/nine-sharing-sign14-90gate-lean-retry01-check/README.md)
now has a checked generic evaluation equality with the 92-gate seed. A
[direct 86-gate seed evaluation equality](research/nine-sharing-sign14-86gate-lean-check/README.md)
and its [fixed-input expression and polynomial equalities to 90 gates](research/nine-sharing-sign14-86gate-expression-check/README.md)
have also passed Lean and independent terminal review. Their [explicit
composition through 92 gates](research/nine-sharing-sign14-86gate-to92-expression-check/README.md)
is checked. The [model-zero equivalence](research/nine-sharing-sign14-86gate-model-check/README.md),
[exact symbolic degree 124](research/nine-sharing-sign14-86gate-degree-check/README.md)
and [all-model polynomial bridge](research/nine-sharing-sign14-86gate-bridge-check/README.md)
have also passed independent terminal reviews. The [native, standard and
translated iPRA endpoints](research/nine-sharing-sign14-86gate-endpoint-check/README.md)
now pass independent terminal review for the symbolic expression too. The
operation count and external AST comparison remain external checks; file,
PDF and fixed-port byte correspondence remain separate.

An independently audited [74-gate positive-coordinate candidate](research/nine-sharing-sign14-positive74-candidate/README.md)
substitutes `vᵢ = uᵢ - 1` for fourteen strictly positive inputs and cancels
shifts in the external 86-gate AST. Its input convention differs from the
86-gate natural-coordinate circuit, so those gate counts are not a
same-interface comparison. External-file binding remains open. The positive
candidate's [staged
Lean syntax](research/nine-sharing-sign14-positive74-syntax-check/README.md)
has compiled and passed independent terminal review; that is not yet a
complete coordinate-transport theorem. Three base-node identities and the
[transport residual](research/nine-sharing-sign14-positive74-row02-check/README.md)
and [two outer residuals](research/nine-sharing-sign14-positive74-rows-outer-retry01-check/README.md)
and [two inner residuals](research/nine-sharing-sign14-positive74-rows-inner-check/README.md)
have since passed Lean and independent terminal review. All five residuals
are covered individually, and their [whole-expression coordinate identity](research/nine-sharing-sign14-positive74-expression-bridge-check/README.md)
is checked. The [pointwise and existential model-zero equivalences](research/nine-sharing-sign14-positive74-model-check/README.md)
are checked in the `positiveShift` formulation; an [explicitly positive-witness
model equivalence](research/nine-sharing-sign14-positive74-positive-witness-check/README.md)
is checked separately. A [native sentence equivalence](research/nine-sharing-sign14-positive74-object-sentence-iff-check/README.md)
now relates guarded positive inputs to shifted inputs, and its [concrete
explicit-positive-coordinate endpoint](research/nine-sharing-sign14-positive74-object-endpoint-check/README.md)
has passed an [independent terminal audit](reviews/nine-sharing-sign14-positive74-object-endpoint-terminal-independent/README.md).
It establishes native and standard iPRA equivalence with the selected mapped
refutation negation, and the translated-standard endpoint. Its current-port
in-Lean expression has [exact total degree 124](research/nine-sharing-sign14-positive74-degree-exact-retry01-check/README.md),
with an [independent terminal audit](reviews/nine-sharing-sign14-positive74-degree-exact-retry01-terminal-independent/README.md).
Lean also checks a [74-live-operation circuit](research/nine-sharing-sign14-positive74-circuit-retry01-check/README.md)
with 18 additions, 18 subtractions and 38 multiplications; its [output
equals the expression over every commutative ring](research/nine-sharing-sign14-positive74-circuit-output-check/README.md),
as confirmed by an [independent terminal audit](reviews/nine-sharing-sign14-positive74-circuit-output-terminal-independent/README.md).
An independently reviewed [local rewrite search](research/nine-sharing-sign14-positive74-local-search/README.md)
found no smaller circuit in its tested one- and two-gate families, including
31 residual-sign variants. A separate [triple-quadratic screen](research/nine-sharing-sign14-positive74-triple-quadratic-search/README.md)
also found no reduction in its tested positive-definite forms. Neither search
establishes minimality.
The [all-model
polynomial bridge](research/nine-sharing-sign14-positive74-ipra-bridge-check/README.md)
and the [native, standard and translated iPRA endpoints](research/nine-sharing-sign14-positive74-ipra-endpoint-check/README.md)
for the shifted expression have passed Lean and independent terminal audit.

For fixed-constant work, the [generic radix stream theorem](research/nine-sharing-sign17-k-radix-stream-retry-check/README.md)
and its [symbolic K specialization](research/nine-sharing-sign17-k-radix-stream-current-check/README.md)
have successful Lean runs and independent terminal reviews. They equate K
to an in-Lean digit-stream value. A [conditional digit bound and 90 concrete
coefficient checks](research/nine-sharing-sign17-k-digit-bound-probe-retry-check/README.md)
also passed independent review. The [remaining 896 coefficient bounds](research/nine-sharing-sign17-k-digit-bound-blocks-check/README.md)
have now passed 14 separately audited Lean stages. Their [unconditional
all-coefficient and stream-bound assembly](research/nine-sharing-sign17-k-digit-bound-assembly-check/README.md)
has also passed independent terminal audit. Lean now also identifies that
stream as [K's canonical radix digits](research/nine-sharing-sign17-k-canonical-digits-retry02-check/README.md).
Those digits have an [explicit in-Lean stream](research/nine-sharing-sign17-k-stream-explicit-check/README.md),
including the sentinel collision. A separate [byte-fixture value identity](research/nine-sharing-sign17-k-byte-compose-retry-check/README.md)
is checked. The [whole-list and byte-value assembly](research/nine-sharing-sign17-k-byte-binding-retry-check/README.md)
now proves that symbolic K is the base-256 value of the explicit in-Lean
fixture byte list. Connecting that list to external file bytes remains open.
Separately, the [715-digit Lean seed lines](research/nine-sharing-sign17-seed-lines-replay-check/README.md)
now feed the parametric decoder to produce all [430 cached actions and
transition rows](research/nine-sharing-sign17-lines-decoder-check/README.md),
and the [target sets and rail values](research/nine-sharing-sign17-lines-rails-check/README.md).
The [ordered table and all 942 indexed tiles](research/nine-sharing-sign17-lines-table-check/README.md)
are now reconstructed from those Lean digits, reusing the fixed start, copy,
tail and head-color definitions. The [floor ranks and K/byte-value composition](research/nine-sharing-sign17-lines-kernel-check/README.md)
are checked from that table. A [current14 endpoint client](research/nine-sharing-sign17-lines-current14-endpoint-check/README.md)
substitutes the numeral-derived K into the four-port tuple and checks both
standard iPRA equivalences and the four structured recipes. The mathematical
Lean transcription is connected through the decoder and table; interpreting
the actual PDF/TeX or external file bytes and full provider ancestry remain
separate.

## Current reduction status

A [nine-natural-coordinate Jones expression built from the 33-witness seed](research/nine-sharing-sign33-ipra-endpoint-check/README.md)
now has [independently audited Lean endpoints](reviews/nine-sharing-sign33-ipra-endpoint-terminal-frontier-independent/README.md)
for the native and standard iPRA mapped-refutation equivalences and the
standard mapped Gödel–Gentzen consistency equivalence. The symbolic expression
is `ExecutableJones.expression (SharingSeed33.seed CurrentWindowCarry2011.ports) 0`;
its nine coordinates range over naturals including zero. The Lean source's
historical uncompiled-provider header is stale, as documented in its README.
The checked endpoint does not bind a literal numerical equation or PDF, nor
establish an operation count or exact degree. The retained initial-agreement
ancestor has successful Lean child exits but no captured numeric outer exit;
inherited provider and point-observation limits remain.
A [33-seed named-formula client](research/nine-sharing-sign33-jones-named-formula-check/README.md),
[independently audited](reviews/nine-sharing-sign33-jones-named-formula-terminal-frontier-independent/README.md),
checks the symbolic named Lean right-hand side over every commutative ring.
It does not bind an external serialization or establish a degree theorem.
An [external degree survey](research/nine-seed33-jones-metric-survey/README.md),
[independently audited](reviews/nine-seed33-jones-metric-transcription-frontier-independent/README.md),
gives the conservative upper bound `291404·5^34 + 860 =
169619452208280563354492188360` for the symbolic nine-variable expression.
It is not a Lean theorem, exact degree, operation count or literal-export
binding; its seed fingerprints are source/AST fingerprints.
A [33-seed compact macro prototype](research/nine-seed33-jones-compact-macro-prototype/README.md),
[independently audited](reviews/nine-seed33-jones-compact-macro-frontier-independent/README.md),
records 45 live named nodes with the seed-specific symbolic coefficients.
This is a named-node count, not an arithmetic operation count; the JSON is not
formally bound to the Lean formula. A [macro cost survey](research/nine-seed33-jones-macro-cost-survey/README.md),
[independently audited](reviews/nine-seed33-jones-macro-cost-frontier-independent/README.md),
counts 173 explicit operators when powers and finite sums each cost one unit
and named references are shared. This convention is not a binary circuit or
expanded-sum operation count, and the JSON remains unbound to Lean.
A [specialized sign33 macro source draft](research/nine-seed33-jones-compact-lean-specialized-draft/README.md),
[independently reviewed](reviews/nine-seed33-jones-compact-lean-specialized-frontier-independent/README.md),
quotes the 45-node prototype and specializes the checked sign38 macro
language. Its Lean elaboration and semantic targets remain unproved; the
source review alone is not a formal JSON or human-text binding.
A [language compilation attempt](research/nine-seed33-jones-compact-language-check/README.md),
[independently audited](reviews/nine-seed33-jones-compact-language-failure-frontier-independent/README.md),
hit Lean's interpreter memory limit under `-M2800` and produced no object or
final postflight; the responsible declaration or dependency is unknown. A
[reduced-import retry](research/nine-seed33-jones-compact-language-import-retry01/README.md),
[independently audited](reviews/nine-seed33-jones-compact-language-import-retry01-terminal-frontier-independent/README.md),
compiles the specialized macro-language definitions under the same limits.
A [recipe/scopedness client](research/nine-seed33-jones-compact-recipe-scoped-check/README.md),
[independently audited](reviews/nine-seed33-jones-compact-recipe-scoped-terminal-frontier-independent/README.md),
compiles the 45-node Lean recipe and checks its Boolean scopedness without
axioms. A [generic cuts client](research/nine-seed33-jones-compact-cuts-check/README.md),
[independently audited](reviews/nine-seed33-jones-compact-cuts-terminal-frontier-independent/README.md),
checks the snoc, range, star and prefix-lookup identities. Concrete recipe
semantic equality and external serialization binding remain separate. A
[named-prefix client](research/nine-seed33-jones-named-prefix-check/README.md),
[independently audited](reviews/nine-seed33-jones-named-prefix-terminal-frontier-independent/README.md),
checks that the Lean recipe equals its 45-node named-prefix representation;
its theorem is axiom-free. A [first-value client](research/nine-seed33-jones-first-value-check/README.md),
[independently audited](reviews/nine-seed33-jones-first-value-terminal-frontier-independent/README.md),
checks the first short prefix's value. Neither establishes full evaluator or
JSON equality. A [first-entry preservation client](research/nine-seed33-jones-first-preservation-check/README.md),
[independently audited](reviews/nine-seed33-jones-first-preservation-terminal-frontier-independent/README.md),
checks that this first value persists through the full Lean recipe; full output
semantics remain separate. A [B/q/N prefix client](research/nine-seed33-jones-prefix-group01-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group01-terminal-frontier-independent/README.md),
checks the next three short-prefix values. A [second prefix group](research/nine-seed33-jones-prefix-group02-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group02-staged-terminal-frontier-independent/README.md),
checks three B carries and the e/ell/lambda values; full output semantics
remain separate. A [third prefix group](research/nine-seed33-jones-prefix-group03-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group03-staged-terminal-frontier-independent/README.md),
checks further carry, g, theta and G identities, still locally. A
[fourth prefix group](research/nine-seed33-jones-prefix-group04-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group04-staged-terminal-frontier-independent/README.md),
checks seven input-prefix values; full recipe output semantics remain open.
A [q/N preservation client](research/nine-seed33-jones-prefix-group05-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group05-terminal-frontier-independent/README.md),
checks their values at the later d10 prefix. A [d10 carry group](research/nine-seed33-jones-prefix-group06-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-group06-staged-terminal-frontier-independent/README.md),
checks seven further carried values; full output semantics remain open.
A [d18 carry client](research/nine-seed33-jones-live18-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-live18-staged-terminal-frontier-independent/README.md),
checks eleven live-entry carries at that prefix; it remains local.
A [d18-to-recipe path client](research/nine-seed33-jones-prefix-path18-45-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-path18-45-staged-terminal-frontier-independent/README.md),
checks that those first 18 entries can be looked up through later checkpoints.
An [additional checkpoint client](research/nine-seed33-jones-checkpoints27-45-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoints27-45-staged-terminal-frontier-independent/README.md),
checks later paths and four symbolic values. These do not establish output
semantics.
A [d27 U/Y checkpoint client](research/nine-seed33-jones-checkpoint20-27-uy-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint20-27-uy-terminal-frontier-independent/README.md),
checks the corresponding symbolic U/Y substitutions at that checkpoint.
A [d27 M checkpoint client](research/nine-seed33-jones-checkpoint21-27-m-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint21-27-m-terminal-frontier-independent/README.md),
checks M there while keeping the d11 rank opaque.
A [d27 A checkpoint client](research/nine-seed33-jones-checkpoint24-27-a-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint24-27-a-terminal-frontier-independent/README.md),
checks A at that checkpoint with the rank still opaque.
A [d27 C checkpoint client](research/nine-seed33-jones-checkpoint26-27-c-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint26-27-c-terminal-frontier-independent/README.md),
checks symbolic C there, again with opaque rank.
A [d41 J checkpoint client](research/nine-seed33-jones-checkpoint28-41-j-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint28-41-j-terminal-frontier-independent/README.md),
checks the symbolic J value there.
A [d41 Q checkpoint client](research/nine-seed33-jones-checkpoint29-41-q-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint29-41-q-terminal-frontier-independent/README.md),
checks symbolic Q at that checkpoint.
A [d41 D checkpoint client](research/nine-seed33-jones-checkpoint30-41-d-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint30-41-d-terminal-frontier-independent/README.md),
checks symbolic D there.
A [d41 E checkpoint client](research/nine-seed33-jones-checkpoint31-41-e-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint31-41-e-terminal-frontier-independent/README.md),
checks symbolic E there.
A [d41 F checkpoint client](research/nine-seed33-jones-checkpoint32-41-f-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint32-41-f-terminal-frontier-independent/README.md),
checks symbolic F there.
A [d41 Gprime checkpoint client](research/nine-seed33-jones-checkpoint33-41-gprime-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint33-41-gprime-terminal-frontier-independent/README.md),
checks symbolic Gprime there.
A [d41 H checkpoint client](research/nine-seed33-jones-checkpoint34-41-h-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint34-41-h-terminal-frontier-independent/README.md),
checks symbolic H there.
A [d41 I checkpoint client](research/nine-seed33-jones-checkpoint35-41-i-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint35-41-i-terminal-frontier-independent/README.md),
checks symbolic I there.
A [P/K checkpoint client](research/nine-seed33-jones-checkpoint22-23-pk-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint22-23-pk-terminal-frontier-independent/README.md),
checks the symbolic d22 P and d23 K values.
A [d41 A0 checkpoint client](research/nine-seed33-jones-checkpoint36-41-a0-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint36-41-a0-terminal-frontier-independent/README.md),
checks the symbolic A0 value and associated P/K paths.
A [d41 A1 checkpoint client](research/nine-seed33-jones-checkpoint37-41-a1-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint37-41-a1-terminal-frontier-independent/README.md),
checks symbolic A1 there.
A [V0/V1 checkpoint client](research/nine-seed33-jones-checkpoint38-39-v-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint38-39-v-terminal-frontier-independent/README.md),
checks their symbolic values at d38 and d39.
A [Bd/Cd checkpoint client](research/nine-seed33-jones-checkpoint40-41-bdcd-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint40-41-bdcd-terminal-frontier-independent/README.md),
checks their symbolic values and lookups at d40/d41.
A [Dm checkpoint client](research/nine-seed33-jones-checkpoint42-dm-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint42-dm-terminal-frontier-independent/README.md),
checks symbolic Dm at d42 and the d41 K/Y carries. Full output semantics
remain separate.
A [Kc checkpoint client](research/nine-seed33-jones-checkpoint43-kc-check/README.md),
[independently audited](reviews/nine-seed33-jones-checkpoint43-kc-terminal-frontier-independent/README.md),
checks symbolic Kc at d43 and its Bd carry.
A [terminal T/output cut](research/nine-seed33-jones-terminal-cut-check/README.md),
[independently audited](reviews/nine-seed33-jones-terminal-cut-terminal-frontier-independent/README.md),
checks the recipe output under earlier checkpoint-value hypotheses; the
named-evaluator equality and external-file binding remain separate.
A [RingVars/Bd client](research/nine-seed33-jones-vars-bd-check/README.md),
[independently audited](reviews/nine-seed33-jones-vars-bd-terminal-frontier-independent/README.md),
identifies the symbolic Bd checkpoint with the named value while leaving the
d11 rank opaque.
A [Cd and radicands client](research/nine-seed33-jones-vars-cd-rad-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-vars-cd-rad-staged-terminal-independent/README.md),
checks Cd and the two radicands against the corresponding symbolic RingVars
fields, with the rank still opaque. Its author-reported outer exit has no
independently retained raw terminal transcript; inherited ancestry remains
point-observed. Full recipe semantics and external serialization are separate.
A [terminal RingVars composition](research/nine-seed33-jones-vars-final-resume-check/README.md),
[independently audited](reviews/nine-seed33-jones-vars-final-resume-terminal-independent/README.md),
checks the compact recipe output against `RefinedPair.value` applied to the
symbolic RingVars fields over any commutative ring. The d11 rank is still
opaque; named-expression equality and external serialization remain separate.
A [named-expression equality attempt](research/nine-seed33-jones-named-equality-resume-check/README.md),
[independently audited](reviews/nine-seed33-jones-named-equality-resume-terminal-independent/README.md),
failed in the first stage on Lean's interpreter memory cap at `-M2800`.
It produced no equality theorem or postflight; the failed receipt and its
sampled resource observations are retained.
A [scoped memory retry](research/nine-seed33-jones-named-equality-memory-retry-check/README.md),
[independently audited](reviews/nine-seed33-jones-named-equality-memory-retry-terminal-independent/README.md),
subsequently checks that the compact recipe's output equals the symbolic
nine-variable endpoint expression over every commutative ring. Its first
stage also identifies the rank and named RingVars tuple. The retry uses
`-M3600` with the same sampled 4-GiB RSS, host-memory and time limits and
records one linter warning. External JSON, human-text and PDF binding, exact
degree and a binary operation count remain separate.
An [external structural comparison](research/nine-seed33-jones-json-lean-structural-check/README.md),
[independently audited](reviews/nine-seed33-jones-json-lean-structural-independent/README.md),
compares all 45 pinned JSON nodes with the checked Lean recipe source, including
finite binders, references and seed metadata; it rejects 49 targeted mutations.
Both implementations are external Python checks, not a Lean JSON or PDF theorem.
A [U/Y dependent-prefix client](research/nine-seed33-jones-dependent01-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent01-staged-terminal-frontier-independent/README.md),
checks the d19 and d20 local equations; full output semantics remain open.
A [M/P/K dependent-prefix client](research/nine-seed33-jones-dependent02-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent02-staged-terminal-frontier-independent/README.md),
checks the d21 through d23 local equations.
A [further dependent-prefix client](research/nine-seed33-jones-dependent03-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent03-staged-terminal-frontier-independent/README.md),
checks the d24 through d27 A/Bprime/W/C equations.
A [J/Q/D dependent-prefix client](research/nine-seed33-jones-dependent04-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent04-staged-terminal-frontier-independent/README.md),
checks the d28 through d30 local equations.
An [E/F dependent-prefix client](research/nine-seed33-jones-dependent05-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent05-staged-terminal-frontier-independent/README.md),
checks the d31 and d32 local equations.
A [Gprime/H dependent-prefix client](research/nine-seed33-jones-dependent06-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent06-staged-terminal-frontier-independent/README.md),
checks the d33 and d34 local equations.
An [I/A0/A1/V dependent-prefix client](research/nine-seed33-jones-dependent07-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent07-staged-terminal-frontier-independent/README.md),
checks the d35 through d39 local equations.
A [final local dependent-prefix client](research/nine-seed33-jones-dependent08-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-dependent08-staged-terminal-frontier-independent/README.md),
checks the d40 through d45 local equations. Carry composition, full recipe
semantics and external serialization binding remain separate.
A [raw-rank prefix client](research/nine-seed33-jones-prefix-rank-staged-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-rank-staged-terminal-frontier-independent/README.md),
checks the symbolic d11 raw rank and its carried form. It does not by itself
identify the full recipe output. A [generic rankCode link](research/nine-seed33-jones-rankcode-link-check/README.md),
[independently audited](reviews/nine-seed33-jones-rankcode-link-terminal-frontier-independent/README.md),
checks the corresponding generic algebraic relation; concrete composition is
checked locally by a [d11 rank composition](research/nine-seed33-jones-prefix-rank-composition-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-rank-composition-terminal-frontier-independent/README.md).
A [symbolic d11 specialization](research/nine-seed33-jones-prefix-rank-symbolic-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-rank-symbolic-terminal-frontier-independent/README.md),
checks the relevant symbolic substitutions. Full output semantics remain
separate. A [B-power client](research/nine-seed33-jones-prefix-b-power-check/README.md),
[independently audited](reviews/nine-seed33-jones-prefix-b-power-terminal-frontier-independent/README.md),
checks the local d10 `B=b^5` identity.
A [human-readable 33-seed formula](research/nine-seed33-jones-human-formula/FORMULA.md)
has passed an [independent manual transcription review](reviews/nine-seed33-jones-human-formula-frontier-independent/README.md).
Lean does not parse the Markdown; numeric expansion and exact metrics remain
separate.
A [bounded signed-cut search](research/nine-sharing-sign33-cut-search/README.md),
[independently reviewed](reviews/nine-sharing-sign33-cut-search-frontier-independent/README.md),
found no candidate below 33 witnesses in its sampled space. Its seeded search
is not reproducible as originally stated because hash-dependent set ordering
affects the trajectory. This is neither an exhaustive search nor a lower bound;
selected signed cuts still require residual construction and sign proofs.
A [sorted-baseline retry](research/nine-sharing-sign33-cut-search-deterministic/README.md),
[independently audited](reviews/nine-sharing-sign33-cut-search-deterministic-frontier-independent/README.md),
reproduces byte-for-byte in isolated runs and again finds best 33 in the
restricted sample. It remains a finite heuristic, not a lower bound or proof
of the candidate's signed-cut hypotheses.
A separate [32-witness sextic candidate](research/nine-sharing-sign32-sextic-candidate-v2/README.md),
[independently audited](reviews/nine-sharing-sign32-sextic-frontier-independent/README.md),
eliminates the `q²` cut by substitution. The external audit checks 23
residuals, the coefficient bytes and the exact degree-six argument over the
fixed integer ports; the earlier candidate's unresolved relative coefficient
path is retained in its own packet. Both all-model reconstruction directions
remain to be checked in Lean. The existing nine-variable Jones theorem requires
degree at most four, so no 32-witness Jones endpoint follows from this result.
A [source-only Lean syntax and bridge draft](research/nine-sharing-sign32-sextic-lean-draft/README.md),
[independently reviewed](reviews/nine-sharing-sign32-sextic-lean-frontier-independent/README.md),
transcribes all 23 residuals and defines proposed lift/drop maps and two open
zero-set propositions. Separate errata correct its reproduction instructions;
neither bridge direction has been proved in Lean. A [syntax and square-sum
client](research/nine-sharing-sign32-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign32-seed-squares-terminal-frontier-independent/README.md),
checks that symbolic 32-seed zero is equivalent to zero of all 23 residuals at
the same valuation. A [first substitution client](research/nine-sharing-sign32-substitution-group00-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group00-terminal-frontier-independent/README.md),
checks that the removed q² residual vanishes under the lift and matches the
first retained q³ residual. The other substitution identities, 32-to-33 bridge
and endpoint remain separate. A [second substitution client](research/nine-sharing-sign32-substitution-group01-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group01-terminal-frontier-independent/README.md),
checks the X/Y/E residual identities and list positions; it records six linter
warnings. A [third substitution client](research/nine-sharing-sign32-substitution-group02-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group02-terminal-frontier-independent/README.md),
checks the kY/ell/Delta residual identities and list positions; it records
eight linter warnings. A [fourth substitution client](research/nine-sharing-sign32-substitution-group03-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group03-terminal-frontier-independent/README.md),
checks mainRoot/c²/Delta-c² identities and list positions; it records eight
linter warnings. A [fifth substitution client](research/nine-sharing-sign32-substitution-group04-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group04-terminal-frontier-independent/README.md),
checks N1/gap/tau identities and list positions, retaining the beta-port cast
for tau; it records three linter warnings. The remaining bridge obligations
stay separate. A [sixth substitution client](research/nine-sharing-sign32-substitution-group05-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group05-terminal-frontier-independent/README.md),
checks N0/Nt/f² identities and list positions, recording four linter warnings.
A [seventh substitution client](research/nine-sharing-sign32-substitution-group06-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group06-terminal-frontier-independent/README.md),
checks cTminusR/V/normalizedS identities and list positions, retaining the
beta-port cast for cTminusR and recording four warnings. The remaining bridge
obligations stay separate. A [final substitution client](research/nine-sharing-sign32-substitution-group07-check/README.md),
[independently audited](reviews/nine-sharing-sign32-substitution-group07-terminal-frontier-independent/README.md),
checks the last four residual identities and list positions, recording 12
linter warnings. All 23 individual comparisons are checked; assembly and
backward coordinate reconstruction remain separate. A [forward assembly](research/nine-sharing-sign32-forward-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign32-forward-assembly-terminal-frontier-independent/README.md),
checks that 32-seed zero implies 33-seed zero at the lift in an IΣ₁ model
under the beta-port cast. The reverse direction and fixed-port specialization
remain separate. A [coordinate-recovery client](research/nine-sharing-sign32-coordinate-recovery-check/README.md),
[independently audited](reviews/nine-sharing-sign32-coordinate-recovery-terminal-frontier-independent/README.md),
checks that old-seed zero and the beta cast force the removed q² coordinate
and `lift (drop v) = v`. A [reverse assembly](research/nine-sharing-sign32-reverse-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign32-reverse-assembly-terminal-frontier-independent/README.md),
then checks old 33-seed zero implies 32-seed zero at the drop under that cast.
A [seed equivalence client](research/nine-sharing-sign32-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign32-seed-iff-terminal-frontier-independent/README.md),
packages the pointwise lift equivalence and same-input existential equivalence
in IΣ₁ models under the explicit beta cast. Fixed-port specialization and a
sextic-compatible Jones endpoint remain separate. A [current-port specialization](research/nine-sharing-sign32-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign32-current-iff-terminal-frontier-independent/README.md),
discharges the beta cast and checks both equivalences for current ports. Its
current-data route inherits successful rows from an overall-failed split and
the recorded ancestry limits; external JSON binding and a sextic-compatible
Jones endpoint remain separate. A [32-seed/source composition](research/nine-sharing-sign32-current-source-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign32-current-source-iff-terminal-frontier-independent/README.md),
checks that a current sextic seed zero with 32 natural tail witnesses and
input 1 is equivalent to current source zero in IΣ₁ models; it records one
unused-section-variable warning. The direct 32-coordinate endpoint and any
sextic-compatible Jones endpoint remain separate. A [direct endpoint attempt](research/nine-sharing-sign32-direct-ipra-check/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-failure-frontier-independent/README.md),
failed in its first stage with a Lean interpreter memory exception under
`-M2800`; it produced no expression object or theorem, and the endpoint stage
and final postflight did not run. The specific source trigger is unknown. A
[factored retry](research/nine-sharing-sign32-direct-ipra-retry01/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-retry01-failure-frontier-independent/README.md),
compiled the generic input-substitution evaluation, but its concrete
expression/evaluation stage again hit the interpreter memory limit. Its
endpoint and final postflight did not run; the precise trigger remains unknown.
A further [abstract-port retry](research/nine-sharing-sign32-direct-ipra-abstract-retry/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-abstract-retry-failure-frontier-independent/README.md),
also hit the interpreter memory limit in its first, symbolic-port stage, which
contains both a definition and its evaluation theorem. No object or endpoint
result was produced; the triggering declaration remains unknown.
A subsequent [definition/evaluation split](research/nine-sharing-sign32-direct-ipra-abstract-split/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-abstract-split-terminal-frontier-independent/README.md),
checks all four symbolic-port and current-port definition/evaluation stages.
The source-zero composition and iPRA endpoint remain separate; the successful
generic provider is a stage from an otherwise failed earlier attempt.
A [factored endpoint attempt](research/nine-sharing-sign32-direct-ipra-final-check/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-final-failure-frontier-independent/README.md),
checks the direct 32-coordinate expression's source-zero equivalence in the
intended models. The following endpoint stage failed on a zero-predicate type
mismatch; its `sorryAx` reports are not proof evidence, and its final
postflight did not run. An [unfolding retry](research/nine-sharing-sign32-direct-ipra-final-retry01/README.md),
[independently audited](reviews/nine-sharing-sign32-direct-ipra-final-retry01-terminal-frontier-independent/README.md),
checks the direct `Fin 32` expression's polynomial bridge and native,
standard and translated-standard iPRA proof-existence equivalences. It uses
the successful source-zero stage of the preceding otherwise-failed run and
excludes its failed endpoint stage. This does not establish a Lean degree
bound, a binding to the external JSON or numerical coefficients, or a
sextic-to-nine-variable Jones endpoint; inherited provider caveats apply.
An external [31-witness sextic candidate](research/nine-sharing-sign31-sextic-candidate/README.md),
[independently audited](reviews/nine-sharing-sign31-sextic-frontier-independent/README.md),
eliminates the `f2` cut from the 32-witness AST while preserving exact degree 6.
An [independently audited Lean source draft](research/nine-sharing-sign31-sextic-lean-draft/README.md)
sets out the corresponding syntax and lift/drop obligations, without a Lean
check. A [syntax and squares client](research/nine-sharing-sign31-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign31-seed-squares-terminal-frontier-independent/README.md),
checks that the symbolic-port sign31 seed vanishes exactly when its 22
residuals vanish in the intended models. A [first-cut client](research/nine-sharing-sign31-first-cut-check/README.md),
[independently audited](reviews/nine-sharing-sign31-first-cut-terminal-frontier-independent/README.md),
checks the eliminated square residual and the two affected row identities;
it records five unused-variable warnings. A [remaining-cuts client](research/nine-sharing-sign31-remaining-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign31-remaining-cuts-terminal-frontier-independent/README.md),
checks q3 and the other 19 residual identities and row positions, with 37
unused-binder or unused-simp warnings. A [directional zero bridge](research/nine-sharing-sign31-zero-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign31-zero-bridge-terminal-frontier-independent/README.md),
checks both the natural lift and drop implications for the same arbitrary
symbolic ports in IΣ₁ models. A [seed iff client](research/nine-sharing-sign31-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign31-seed-iff-terminal-frontier-independent/README.md),
checks pointwise lift equivalence and same-input existential equivalence for
arbitrary common ports without a beta cast. A [current-source client](research/nine-sharing-sign31-current-source-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign31-current-source-iff-terminal-frontier-independent/README.md),
checks current-port seed zero with leading input 1 and 31 natural witnesses
iff current source zero in the intended models. The direct iPRA endpoint
remains separate. A [direct endpoint attempt](research/nine-sharing-sign31-direct-ipra-check/README.md),
[independently audited](reviews/nine-sharing-sign31-direct-ipra-failure-frontier-independent/README.md),
hit the interpreter memory limit in its definition-only first stage; no
object, endpoint or final postflight was produced. The internal cause is
unknown. A [narrow-import retry](research/nine-sharing-sign31-direct-ipra-retry01/README.md),
[independently audited](reviews/nine-sharing-sign31-direct-ipra-retry01-failure-frontier-independent/README.md),
checks five expression, evaluation and source-zero stages, but its sixth
endpoint stage again hits the interpreter memory limit. Its exact internal
trigger is unknown, and no endpoint object or final postflight was produced.
A [four-stage endpoint retry](research/nine-sharing-sign31-direct-ipra-final-retry/README.md),
[independently audited](reviews/nine-sharing-sign31-direct-ipra-final-retry-terminal-frontier-independent/README.md),
checks the direct `Fin 31` expression's polynomial bridge and native,
standard and translated-standard iPRA proof-existence equivalences. It
authenticates the five successful stages of the otherwise-failed predecessor
and excludes that predecessor's failed endpoint. Lean degree, external JSON
and numerical coefficient bindings remain separate. The
quartic Jones theorem does not apply directly to it. An external
[28-witness sextic candidate](research/nine-sharing-sign28-sextic-candidate/README.md),
[independently audited](reviews/nine-sharing-sign28-sextic-frontier-independent/README.md),
removes three more positive cuts with exact degree 6. An [independently
reviewed source-only bridge draft](research/nine-sharing-sign28-sextic-lean-draft/README.md)
sets out the three-coordinate lift and drop and retains an explicit beta-cast
obligation. A [syntax and squares client](research/nine-sharing-sign28-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign28-seed-squares-terminal-frontier-independent/README.md),
checks that the symbolic-port seed is zero iff its 19 residuals vanish in
the intended models. A [three-cut client](research/nine-sharing-sign28-first-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign28-first-cuts-terminal-frontier-independent/README.md),
checks the three inserted-cut zeros and five affected residual identities,
with the explicit beta cast where needed and 15 unused-binder/simp warnings.
A [remaining-cuts client](research/nine-sharing-sign28-remaining-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign28-remaining-cuts-terminal-frontier-independent/README.md),
checks q3 and 13 unaffected residual identities, with 21 unused-binder/simp
warnings. A [directional zero bridge](research/nine-sharing-sign28-zero-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign28-zero-bridge-terminal-frontier-independent/README.md),
checks lift and drop implications in IΣ₁ models under the explicit beta-cast
hypothesis. A [seed iff client](research/nine-sharing-sign28-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign28-seed-iff-terminal-frontier-independent/README.md),
checks pointwise and same-input existential equivalence under the same
hypothesis. A [current-port specialization](research/nine-sharing-sign28-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign28-current-iff-terminal-frontier-independent/README.md),
discharges that hypothesis for the current ports and checks both equivalences
in IΣ₁ models. A [source-composition attempt](research/nine-sharing-sign28-current-source-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign28-current-source-iff-failure-frontier-independent/README.md),
hit the interpreter memory limit without producing an object or final
postflight; the internal trigger is unknown. A [factored retry](research/nine-sharing-sign28-current-source-iff-retry01/README.md),
[independently audited](reviews/nine-sharing-sign28-current-source-iff-retry01-failure-frontier-independent/README.md),
checks the cons-form conversion but its second stage again hits the memory
limit, with no source object or final postflight. The precise trigger remains
unknown. An [imports-only diagnostic](research/nine-sharing-sign28-source-import-diagnostic/README.md),
[independently audited](reviews/nine-sharing-sign28-source-import-diagnostic-terminal-frontier-independent/README.md),
compiles each provider alone and both together; it does not establish the
cause of the earlier exception or prove source equivalence. An [explicit
transitivity retry](research/nine-sharing-sign28-current-source-iff-retry02/README.md),
[independently audited](reviews/nine-sharing-sign28-current-source-iff-retry02-failure-frontier-independent/README.md),
also hits the interpreter memory limit and produces no source object or final
postflight; its trigger is unknown. An [abstract-target transport](research/nine-sharing-sign28-abstract-target-check/README.md),
[independently audited](reviews/nine-sharing-sign28-abstract-target-terminal-frontier-independent/README.md),
checks the 28-coordinate equivalence to an arbitrary target conditional on
the corresponding 31-coordinate equivalence. It does not supply the concrete
source equivalence. An [expression-evaluation client](research/nine-sharing-sign28-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign28-expression-eval-terminal-frontier-independent/README.md),
checks the symbolic and current input-removal evaluations in four stages.
An [expression equivalence](research/nine-sharing-sign28-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign28-expression-equivalence-terminal-frontier-independent/README.md),
checks equality of zero existence for the direct 28- and 31-coordinate
expressions in the indicated IΣ₁ models. A [generic bridge-transport attempt](research/nine-sharing-generic-polynomial-bridge-transport-check/README.md),
[independently audited](reviews/nine-sharing-generic-polynomial-bridge-transport-failure-frontier-independent/README.md),
failed on missing namespace and identifier elaboration; its `sorryAx` report
is not proof evidence, and it produced no object or final postflight. A
[namespace retry](research/nine-sharing-generic-polynomial-bridge-transport-retry01/README.md),
[independently audited](reviews/nine-sharing-generic-polynomial-bridge-transport-retry01-terminal-frontier-independent/README.md),
checks the generic bridge transfer assuming both all-model zero equivalence
and the second expression's bridge. A [concrete sign28 specialization](research/nine-sharing-sign28-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign28-concrete-polynomial-bridge-terminal-frontier-independent/README.md),
checks `PolynomialBridge` for the direct current-port 28-coordinate expression,
inheriting the sign31 source ancestry. A [native endpoint attempt](research/nine-sharing-sign28-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign28-endpoint-failure-frontier-independent/README.md),
hit the interpreter memory limit in its first stage, producing no endpoint
object or final postflight; the trigger is unknown. A [local-irreducibility retry](research/nine-sharing-sign28-endpoint-retry01/README.md),
[independently audited](reviews/nine-sharing-sign28-endpoint-retry01-terminal-frontier-independent/README.md),
checks native, standard and translated-standard iPRA proof-existence
equivalences for the direct current-port `Fin 28` expression. The sign31
source ancestry is inherited; Lean degree, external JSON and numerical
coefficient bindings, and a sextic-to-nine-variable Jones theorem remain
separate. The
source composition and
iPRA endpoint likewise remain to be checked in Lean. A further external
[27-witness sextic candidate](research/nine-sharing-sign27-sextic-normalized-root-candidate/README.md),
[independently audited](reviews/nine-sharing-sign27-sextic-root-independent/README.md),
normalizes a positive norm root and removes its product coordinate. Its
positive-root, predecessor and embedding bridge remains unproved in Lean.
An [independently reviewed source plan](research/nine-sharing-sign27-lean-bridge-plan/README.md)
and [syntax draft](research/nine-sharing-sign27-sextic-lean-draft/README.md)
make the predecessor and two coordinate-recovery obligations explicit; they
are not Lean-checked proofs. A [syntax and squares client](research/nine-sharing-sign27-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign27-seed-squares-terminal-frontier-independent/README.md),
checks symbolic seed zero iff all 18 residuals vanish in the intended models.
Its source-review receipt retains the historical appended-plan-link replay
caveat. An [abstract root-recovery client](research/nine-sharing-sign27-root-recovery-check/README.md),
[independently audited](reviews/nine-sharing-sign27-root-recovery-terminal-frontier-independent/README.md),
checks the predecessor and product reconstruction from an explicit embedded
root equation. A [seed-root extraction client](research/nine-sharing-sign27-seed-root-recovery-check/README.md),
[independently audited](reviews/nine-sharing-sign27-seed-root-recovery-terminal-frontier-independent/README.md),
checks that a symbolic sign28 seed zero supplies a predecessor and both
reconstruction equalities. A [first-cut attempt](research/nine-sharing-sign27-first-cut-check/README.md),
[independently audited](reviews/nine-sharing-sign27-first-cut-failure-frontier-independent/README.md),
left a numeral-cast equality unsolved. Its `sorryAx` report is not proof
evidence; no object or final postflight was produced. A [numeral-cast retry](research/nine-sharing-sign27-first-cut-retry01/README.md),
[independently audited](reviews/nine-sharing-sign27-first-cut-retry01-terminal-frontier-independent/README.md),
checks the deleted norm zero and first common residual identity, with two
linter warnings. An [affected-cuts client](research/nine-sharing-sign27-affected-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign27-affected-cuts-terminal-frontier-independent/README.md),
checks the three remaining residuals affected by the root substitution, with
six linter warnings. A [remaining-cuts client](research/nine-sharing-sign27-remaining-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign27-remaining-cuts-terminal-frontier-independent/README.md),
checks the 14 unaffected residual identities, with 20 linter warnings. The
[full directional zero bridge](research/nine-sharing-sign27-zero-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign27-zero-bridge-terminal-frontier-independent/README.md),
checks both lift and reverse directions in the indicated IΣ₁ models, with
the reverse direction constructing the predecessor and recovery equations.
A [same-input existential client](research/nine-sharing-sign27-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign27-seed-iff-terminal-frontier-independent/README.md),
checks seed zero-existence equivalence for the same symbolic ports and input.
An [expression-evaluation client](research/nine-sharing-sign27-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign27-expression-eval-terminal-frontier-independent/README.md),
checks abstract and current input-removal evaluations in four stages. The
[direct-expression equivalence](research/nine-sharing-sign27-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign27-expression-equivalence-terminal-frontier-independent/README.md),
checks zero-existence equivalence with the direct sign28 expression in the
indicated models, with one unused-section warning. A [concrete polynomial
bridge](research/nine-sharing-sign27-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign27-concrete-polynomial-bridge-terminal-frontier-independent/README.md),
transports the sign28 bridge to the direct sign27 expression. The iPRA
endpoint is checked by a [direct endpoint client](research/nine-sharing-sign27-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign27-endpoint-terminal-frontier-independent/README.md):
native, standard and translated-standard iPRA proof-existence equivalences
hold for the symbolic current-port `Fin 27` expression. The sign28/sign31
source ancestry and partial-provider caveats are inherited; Lean degree,
external JSON and numerical coefficient bindings, and a sextic-to-nine-variable
Jones theorem remain separate.
A further external [26-witness sextic candidate](research/nine-sharing-sign26-sextic-gap-congruence-candidate/README.md),
[independently audited](reviews/nine-sharing-sign26-sextic-gap-independent/README.md),
eliminates the gap witness using congruence modulo the q3 residual. Its
conditional positivity and natural reconstruction argument is not yet a Lean
zero bridge or iPRA endpoint; the existing quartic Jones theorem does not
apply directly. An [independently reviewed bridge plan](research/nine-sharing-sign26-lean-bridge-plan/README.md)
retains the q3 congruence, Nt positivity, port-cast and natural-representation
obligations; it is not a Lean proof. An [independently reviewed syntax and
bridge draft](research/nine-sharing-sign26-sextic-lean-draft/README.md) makes
the inserted gap representative and hypotheses explicit; its targets remain
unproved. A [syntax and squares client](research/nine-sharing-sign26-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign26-seed-squares-terminal-frontier-independent/README.md),
checks symbolic seed zero iff its 17 residuals vanish in the indicated models,
retaining the historical appended-plan-link replay caveat. An [ordered-ring
attempt](research/nine-sharing-sign26-ordered-ring-check/README.md),
[independently audited](reviews/nine-sharing-sign26-ordered-ring-failure-frontier-independent/README.md),
failed because the `ring` tactic was unavailable; its `sorryAx` reports are
not proof evidence and no object or final postflight was produced. An
[explicit-import retry](research/nine-sharing-sign26-ordered-ring-retry01/README.md),
[independently audited](reviews/nine-sharing-sign26-ordered-ring-retry01-terminal-frontier-independent/README.md),
checks the generic congruence and gap nonnegativity under explicit ordered-ring
hypotheses, with two linter warnings. A [zero-extraction client](research/nine-sharing-sign26-zero-extraction-check/README.md),
[independently audited](reviews/nine-sharing-sign26-zero-extraction-terminal-frontier-independent/README.md),
checks that symbolic sign26 seed zero supplies the q3 and Nt ring equations.
A [conditional gap-representative client](research/nine-sharing-sign26-gap-representative-check/README.md),
[independently audited](reviews/nine-sharing-sign26-gap-representative-terminal-frontier-independent/README.md),
checks natural gap representability assuming beta≥1 and the embedded Nt
equation. A [seed-to-gap composition](research/nine-sharing-sign26-seed-gap-check/README.md),
[independently audited](reviews/nine-sharing-sign26-seed-gap-terminal-frontier-independent/README.md),
checks representability from seed zero under explicit beta/K port casts and
beta≥1. A [current-hypotheses client](research/nine-sharing-sign26-current-hypotheses-check/README.md),
[independently audited](reviews/nine-sharing-sign26-current-hypotheses-terminal-frontier-independent/README.md),
checks those casts and beta positivity at the current ports. A [current
seed-gap specialization](research/nine-sharing-sign26-current-seed-gap-check/README.md),
[independently audited](reviews/nine-sharing-sign26-current-seed-gap-terminal-frontier-independent/README.md),
checks the represented gap from current-port seed zero; the full model bridge
remains separate. A [congruence-cuts client](research/nine-sharing-sign26-congruence-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign26-congruence-cuts-terminal-frontier-independent/README.md),
checks the removed gap row and the Tau/Inner transfers under explicit gap and
q3 equalities, with two linter warnings. A [remaining-cuts client](research/nine-sharing-sign26-remaining-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign26-remaining-cuts-terminal-frontier-independent/README.md),
checks the other 14 residual transfers, with 24 linter warnings. The assembled
zero bridge was attempted in a [three-stage client](research/nine-sharing-sign26-zero-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign26-zero-bridge-failure-frontier-independent/README.md):
the coordinate and conditional forward stages compiled, but the reverse stage
hit the 200,000-heartbeat limit, with no reverse object or final postflight.
A [factored reverse retry](research/nine-sharing-sign26-zero-bridge-retry01/README.md),
[independently audited](reviews/nine-sharing-sign26-zero-bridge-retry01-failure-frontier-independent/README.md),
again compiled the earlier stages but failed its new helper on unreduced
finite-vector applications; its `sorryAx` report is not proof evidence, and
the final reverse stage and postflight did not run. A [simplification retry](research/nine-sharing-sign26-zero-bridge-retry02/README.md),
[independently audited](reviews/nine-sharing-sign26-zero-bridge-retry02-terminal-frontier-independent/README.md),
checks both zero implications: forward assumes beta/K casts and beta≥1,
while reverse needs no additional port assumptions beyond IΣ₁. It records two
unused-section warnings. Same-input equivalence and current-port
specialization follow in stages. A [same-input seed iff](research/nine-sharing-sign26-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign26-seed-iff-terminal-frontier-independent/README.md),
checks existential equivalence under the same explicit port casts and beta
bound. A [current-port specialization](research/nine-sharing-sign26-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign26-current-iff-terminal-frontier-independent/README.md),
discharges these hypotheses for the fixed ports and checks same-input seed
equivalence. An [expression-evaluation client](research/nine-sharing-sign26-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign26-expression-eval-terminal-frontier-independent/README.md),
checks abstract and current input-removal evaluations in four stages; no
source bridge or endpoint follows from those lemmas alone. A [direct-expression
equivalence](research/nine-sharing-sign26-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign26-expression-equivalence-terminal-frontier-independent/README.md),
checks zero-existence equivalence with the direct sign27 expression in the
indicated models, with one unused-section warning. A [concrete polynomial
bridge](research/nine-sharing-sign26-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign26-concrete-polynomial-bridge-terminal-frontier-independent/README.md),
transports the sign27 bridge to the direct sign26 expression. The iPRA
endpoint remains separate, with earlier source ancestry inherited. A [native
endpoint attempt](research/nine-sharing-sign26-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign26-endpoint-failure-frontier-independent/README.md),
hit the interpreter memory limit in its first stage, producing no endpoint
object or final postflight; the trigger is unknown. An [opacity retry](research/nine-sharing-sign26-endpoint-retry01/README.md),
[independently audited](reviews/nine-sharing-sign26-endpoint-retry01-failure-frontier-independent/README.md),
also hit the interpreter memory limit in the native stage and produced no
endpoint object or final postflight. An [imports-only diagnostic](research/nine-sharing-sign26-endpoint-import-diagnostic/README.md),
[independently audited](reviews/nine-sharing-sign26-endpoint-import-diagnostic-terminal-frontier-independent/README.md),
compiles framework and bridge imports separately and together; it does not
establish an endpoint or identify the earlier exception's cause. A [pretyped-expression retry](research/nine-sharing-sign26-endpoint-retry02/README.md),
[independently audited](reviews/nine-sharing-sign26-endpoint-retry02-terminal-frontier-independent/README.md),
checks native, standard and translated-standard iPRA proof-existence
equivalences for a direct current-port `Fin 26` expression. Earlier source and
partial-provider ancestry, including the historical sign26 README replay
caveat, is inherited. Lean degree, external JSON and numerical coefficient
bindings, and a sextic-to-nine-variable Jones theorem remain separate. A [restricted q3-remainder survey](research/nine-sharing-sign26-q3-single-cut-survey/README.md),
[independently audited](reviews/nine-sharing-sign26-q3-single-cut-independent/README.md),
examines ten direct cuts under one formal monic reduction rule; it is not a
semantic lower bound or an obstruction to other encodings.
A [literal single-cut survey](research/nine-sharing-sign26-single-cut-survey/README.md),
[independently audited](reviews/nine-sharing-sign26-single-cut-frontier-independent/README.md),
checks syntactic degrees for eleven direct substitutions without cancellation
or congruence. It likewise gives no semantic lower bound.
An external [25-witness octic candidate](research/nine-sharing-sign25-octic-ell-candidate/README.md),
[independently audited](reviews/nine-sharing-sign25-octic-ell-frontier-independent/README.md),
eliminates the natural ell product at the cost of exact degree 8. Its
lift/drop bridge and iPRA endpoint are not yet checked in Lean; it is a
different degree/variable tradeoff from the 26-witness sextic. An [independently
reviewed Lean source draft](research/nine-sharing-sign25-octic-lean-draft/README.md)
specifies the product lift/drop and retains its inherited 4,000,000-heartbeat
syntax option; its bridge targets remain unproved. A [syntax and squares
client](research/nine-sharing-sign25-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign25-seed-squares-terminal-frontier-independent/README.md),
checks symbolic seed zero iff its 16 residuals vanish. Its retained runner
success/scope labels incorrectly say sign26; the pinned modules and theorem
are sign25. The bridge and endpoint remain separate.
A [first-cut Lean client](research/nine-sharing-sign25-first-cut-check/README.md),
[independently audited](reviews/nine-sharing-sign25-first-cut-terminal-frontier-independent/README.md),
checks the removed product row and the affected N0 row on the lift. It reports
three unused-variable warnings. A [remaining-cuts client](research/nine-sharing-sign25-remaining-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign25-remaining-cuts-terminal-frontier-independent/README.md),
checks q3 and the 14 other transferred rows, with 18 unused-variable warnings.
A [coordinate-recovery client](research/nine-sharing-sign25-coordinate-recovery-check/README.md),
[independently audited](reviews/nine-sharing-sign25-coordinate-recovery-terminal-frontier-independent/README.md),
derives the deleted product coordinate from old seed zero and checks lift after
drop. An [assembled pointwise zero bridge](research/nine-sharing-sign25-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign25-zero-assembly-terminal-frontier-independent/README.md),
checks both directions for symbolic ports in IΣ₁ models. The same-input
existential composition is checked in a [seed-iff client](research/nine-sharing-sign25-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign25-seed-iff-terminal-frontier-independent/README.md).
A [direct expression and evaluation client](research/nine-sharing-sign25-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign25-expression-eval-terminal-frontier-independent/README.md),
checks its Fin25 input-one evaluation at abstract and current ports. It inherits
the syntax runner's heartbeat and label qualifications. An [expression-zero
equivalence](research/nine-sharing-sign25-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign25-expression-equivalence-terminal-frontier-independent/README.md),
composes the Fin25 and Fin26 current expressions in both directions. The
[concrete polynomial bridge](research/nine-sharing-sign25-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign25-concrete-polynomial-bridge-terminal-frontier-independent/README.md),
transports the checked sign26 bridge to the sign25 expression. The direct iPRA
endpoint remains separate. A [guarded endpoint attempt](research/nine-sharing-sign25-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-terminal-audit-20261109/README.md),
stopped at its first Lean stage with an interpreter memory exception under
`-M2800`; no endpoint object or final postflight was produced. Its retained
state's sign26 scope label is stale: the attempted sources are sign25.
A [split diagnostic](research/nine-sharing-sign25-endpoint-diagnostic-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-diagnostic-terminal-independent/README.md),
compiled the bridge import but encountered an interpreter memory exception
when adding the expression alias and local attributes. Later stages did not
run; the exact trigger and the endpoint remain unresolved.
A [minimal diagnostic](research/nine-sharing-sign25-endpoint-minimal-diagnostic-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-minimal-diagnostic-terminal-independent/README.md),
checks the bridge type successfully, but the typed alias without the local
attributes still raises the interpreter memory exception. Its third stage
was not attempted; no endpoint follows.
A [no-alias retry](research/nine-sharing-sign25-endpoint-no-alias-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-no-alias-terminal-independent/README.md),
successfully compiled its native iPRA endpoint child. Its overall runner then
exited 1 when the standard wrapper raised an interpreter memory exception;
the translated wrapper and final postflight did not run. Thus this is a
successful native child with inherited provider qualifications, not a
successful complete endpoint run.
An [opacity retry](research/nine-sharing-sign25-endpoint-no-alias-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-no-alias-retry-terminal-independent/README.md),
failed with an interpreter memory exception in the first native stage even
though that source is byte-identical to the earlier successful child. The
wrappers and postflight did not run; the cause of that variation is unknown.
A [wrapper-only retry](research/nine-sharing-sign25-endpoint-wrappers-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-wrappers-terminal-independent/README.md),
reused the previously successful native child from its failed outer run, but
the standard wrapper again hit the interpreter memory limit. The translated
wrapper and postflight did not run.
A [direct theory-transfer retry](research/nine-sharing-sign25-endpoint-transfer-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-transfer-terminal-independent/README.md),
also stopped at the standard wrapper with the same interpreter exception;
this does not determine whether import loading or elaboration caused it.
A [declaration-free import diagnostic](research/nine-sharing-sign25-wrapper-import-diagnostic-check/README.md),
[independently audited](reviews/nine-sharing-sign25-wrapper-import-diagnostic-terminal-independent/README.md),
successfully imports the native object, standard theory, and both together.
It does not establish the wrapper or identify the exact source of earlier
memory exceptions.
A [generic standard-theory attempt](research/nine-sharing-sign25-generic-standard-check/README.md),
[independently audited](reviews/nine-sharing-sign25-generic-standard-terminal-independent/README.md),
stopped at its first stage on namespace and identifier errors; its log reports
`sorryAx` after elaboration errors and no theorem object was produced. A
[namespace-corrected retry](research/nine-sharing-sign25-generic-standard-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign25-generic-standard-retry-terminal-independent/README.md),
compiled the generic standard theorem conditional on a polynomial bridge,
but its sign25 specialization hit an interpreter memory exception. The
overall run failed and the translated stage and postflight did not run.
A [pretyped-sentence attempt](research/nine-sharing-sign25-typed-sentence-check/README.md),
[independently audited](reviews/nine-sharing-sign25-typed-sentence-terminal-independent/README.md),
compiled the generic standard theorem and concrete sentence equality in two
stages, then hit an interpreter memory exception when specializing the bridge.
The final wrapper and postflight did not run; no concrete standard endpoint
is claimed.
A [specialization diagnostic](research/nine-sharing-sign25-specialization-diagnostic-check/README.md),
[independently audited](reviews/nine-sharing-sign25-specialization-diagnostic-terminal-independent/README.md),
compiled the generic and sentence stages plus their combined bridge import,
then hit an interpreter exception while checking the typed assertion with
local attributes. The proof check and postflight were not reached.
A [pretyped full-assertion attempt](research/nine-sharing-sign25-pretyped-assertion-check/README.md),
[independently audited](reviews/nine-sharing-sign25-pretyped-assertion-terminal-independent/README.md),
compiled the generic transfer and concrete assertion equality, but the short
specialization still hit the interpreter limit. Its final wrapper and
postflight did not run.
A [scoped memory retry](research/nine-sharing-sign25-endpoint-memory-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign25-endpoint-memory-retry-terminal-independent/README.md),
raises Lean's interpreter limit to `-M3600` while retaining the sampled 4 GiB
RSS cap and other guards. It checks native, standard, and translated-standard
iPRA proof-existence endpoints for the symbolic Fin25 expression, with an
actual successful outer exit and final postflight. The external degree-eight
argument and JSON coefficient bytes are not formally bound to that Lean
expression; historical sign26/27 provider and point-observation qualifications
remain. This is not a Jones nine-variable endpoint.
A further [24-witness octic candidate](research/nine-sharing-sign24-octic-q3-candidate/README.md),
[independently audited](reviews/nine-sharing-sign24-octic-q3-independent/README.md),
substitutes the q3 cube into the sign25 residuals. Its external fixed-port
square-sum has exact degree eight, by the explicit N0 specialization. This
degree is an external AST result. A [syntax and squares client](research/nine-sharing-sign24-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign24-seed-squares-terminal-independent/README.md),
checks the symbolic seed zero iff its 15 residuals vanish. The q3 model
lift and coordinate recovery have a [Lean client](research/nine-sharing-sign24-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign24-coordinate-terminal-independent/README.md),
under an explicit beta-port representation hypothesis. The remaining residual
transfers have a [Lean client](research/nine-sharing-sign24-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign24-transfers-terminal-independent/README.md),
checking all 15 row identities with 61 linter warnings. The assembled model
bridge now has an [independently audited Lean client](research/nine-sharing-sign24-zero-assembly-check/README.md)
for both pointwise directions under the beta representation hypothesis. The
same-input [existential composition](research/nine-sharing-sign24-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign24-seed-iff-terminal-independent/README.md),
also retains that hypothesis. A [current-port specialization](research/nine-sharing-sign24-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign24-current-iff-terminal-independent/README.md),
discharges it using the current beta representative; its current-data producer
has successful observed children but a failed overall run. The direct expression,
has an [evaluation client](research/nine-sharing-sign24-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign24-expression-eval-terminal-independent/README.md),
for input one at abstract and current ports; it inherits partial historical
provider observations. An [expression-zero equivalence](research/nine-sharing-sign24-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign24-expression-equivalence-terminal-independent/README.md),
composes the current-port Fin24 and Fin25 expressions. Lean degree and
port-byte binding, and the iPRA endpoint remain open. A [concrete polynomial
bridge attempt](research/nine-sharing-sign24-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign24-concrete-polynomial-bridge-terminal-independent/README.md),
stopped with an interpreter memory exception under `-M2800`; no bridge object
or final postflight was produced. A [staged retry](research/nine-sharing-sign24-polynomial-bridge-staged-check/README.md),
[independently audited](reviews/nine-sharing-sign24-polynomial-bridge-staged-terminal-independent/README.md),
compiled transport conditional on the sign25 bridge, but the instantiation
stage hit the interpreter limit; no unconditional bridge or postflight follows.
A [sign26 bypass attempt](research/nine-sharing-sign24-polynomial-bridge-bypass-check/README.md),
[independently audited](reviews/nine-sharing-sign24-polynomial-bridge-bypass-terminal-independent/README.md),
also stopped at its Lean compile with the interpreter exception and no object
or final postflight. A [scoped `-M3600` retry](research/nine-sharing-sign24-concrete-bridge-memory-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-concrete-bridge-memory-retry-terminal-independent/README.md),
compiled the unconditional symbolic Fin24 polynomial bridge and passed its
final postflight while retaining the sampled 4 GiB RSS cap. Its stdout says
sign25, but the pinned module and theorem are sign24. The direct iPRA endpoint,
external byte binding and Lean exact-degree theorem were separate. The
[direct endpoint](research/nine-sharing-sign24-endpoint-memory-check/README.md),
[independently audited](reviews/nine-sharing-sign24-endpoint-memory-terminal-independent/README.md),
now checks native, standard and translated-standard iPRA proof-existence
equivalences for the symbolic Fin24 expression, with a successful outer exit
and final postflight at `-M3600`. It inherits historical provider and
point-observation qualifications and the stale bridge stdout label. The
external degree-eight and coefficient-byte descriptions are not formally
bound to that Lean expression; this is not a Jones nine-variable endpoint.
A [Lean degree-bound attempt](research/nine-sharing-sign24-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-upper-terminal-independent/README.md),
compiled the generic polynomial-degree upper bound, but the concrete syntactic
calculation timed out at 200,000 heartbeats and subsequent failed declarations
reported `sorryAx`. No concrete degree bound or final postflight was produced.
A [local-heartbeat retry](research/nine-sharing-sign24-degree-upper-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-upper-retry-terminal-independent/README.md),
compiled the generic bound but stopped the concrete calculation at its
120-second guard without producing an object or final postflight.
A [structured attempt](research/nine-sharing-sign24-degree-structured-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-structured-terminal-independent/README.md),
compiled generic substitution and square-sum bounds but failed on individual
residual goals, reporting `sorryAx`; no concrete bound or postflight resulted.
A [kernel-decision retry](research/nine-sharing-sign24-degree-structured-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-structured-retry-terminal-independent/README.md),
also failed its residual stage because the propositions retained free port
variables; no concrete bound or postflight resulted.
A [closed-residual retry](research/nine-sharing-sign24-degree-structured-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-structured-retry02-terminal-independent/README.md),
checks `toPolynomial.totalDegree ≤ 8` for the actual abstract Fin24 expression
at arbitrary integer ports and for the current expression. It passed all four
stages and final postflight, with four no-op/unreachable tactic warnings. It
does not establish an exact degree lower bound or external byte binding.
A [lower-bound first attempt](research/nine-sharing-sign24-degree-lower-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-lower-terminal-independent/README.md),
identified the N0 row but failed its axis specialization on finite-index
goals and reported `sorryAx`; no object or later degree theorem was produced.
A [finite-index retry](research/nine-sharing-sign24-degree-lower-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-degree-lower-retry-terminal-independent/README.md),
checks the N0 axis identity in any commutative ring and generic diagonal
total-degree nonincrease. The coefficient argument and exact degree remain open.
A [leading-coefficient attempt](research/nine-sharing-sign24-leading-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign24-leading-coeff-terminal-independent/README.md),
compiled the other residuals' diagonal degree-at-most-two bounds, but failed
the N0-square coefficient normalization and reported `sorryAx`. No coefficient
object or final postflight was produced. A [normalization retry](research/nine-sharing-sign24-leading-coeff-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-leading-coeff-retry-terminal-independent/README.md),
checks that coefficient equals one and the other residuals' diagonal degrees
are at most two. The full sum coefficient and exact degree remain separate.
A [full-coefficient attempt](research/nine-sharing-sign24-full-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign24-full-coeff-terminal-independent/README.md),
compiled the ingredients but failed on addition commutativity in the list
composition, reporting `sorryAx`. The seed coefficient, lower bound and
postflight were not reached. A [commutativity retry](research/nine-sharing-sign24-full-coeff-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign24-full-coeff-retry-terminal-independent/README.md),
compiled the whole seed's diagonal coefficient at degree eight as one for
arbitrary ports. Its final direct-expression lower stage failed on a constant
evaluation goal and reported `sorryAx`; the overall run and postflight failed.
A [constant-evaluation retry](research/nine-sharing-sign24-full-coeff-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign24-full-coeff-retry02-terminal-independent/README.md),
checks `8 ≤ toPolynomial.totalDegree` for the actual abstract expression at
arbitrary integer ports. It passed seven stages and postflight, with one
unused-simp warning. An [exact-degree client](research/nine-sharing-sign24-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign24-exact-degree-terminal-independent/README.md),
combines the two bounds in Lean and proves `toPolynomial.totalDegree = 8` for
the abstract expression at every integer port vector and for current ports.
The external JSON, coefficient bytes and PDF remain separately unbound.
A [23-witness octic candidate](research/nine-sharing-sign23-octic-delta-candidate/README.md),
[independently audited](reviews/nine-sharing-sign23-octic-delta-independent/README.md),
substitutes a natural quadratic for Delta. Its external square-sum has exact
degree eight by a leading-coefficient sum-of-squares argument; the sign23→24
Lean model bridge and direct endpoint remain open. A [seed syntax and squares
client](research/nine-sharing-sign23-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign23-seed-squares-terminal-independent/README.md),
checks symbolic seed zero iff its 14 residuals vanish. A [Delta coordinate
attempt](research/nine-sharing-sign23-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign23-coordinate-terminal-independent/README.md),
failed on numeral-embedding goals and printed `sorryAx` for the failed
declaration. No coordinate object or final postflight was produced. A
[numeral rewrite retry](research/nine-sharing-sign23-coordinate-retry01/README.md),
[independently audited](reviews/nine-sharing-sign23-coordinate-retry01-terminal-independent/README.md),
checks the natural Delta lift and coordinate recovery, with one unused-variable
warning. A [residual-transfer attempt](research/nine-sharing-sign23-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign23-transfers-terminal-independent/README.md),
failed on a numeral-embedding goal, with `sorryAx` in the failed declaration;
no transfer object or postflight was produced. A [numeral rewrite retry](research/nine-sharing-sign23-transfers-retry01/README.md),
[independently audited](reviews/nine-sharing-sign23-transfers-retry01-terminal-independent/README.md),
checks all 14 row transfers, with 52 linter warnings. The full bridge remains
separate. An [assembled pointwise zero bridge](research/nine-sharing-sign23-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign23-zero-assembly-terminal-independent/README.md),
checks both directions along the natural Delta lift and drop without an extra
beta hypothesis. A [same-input existential composition](research/nine-sharing-sign23-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign23-seed-iff-terminal-independent/README.md),
checks the resulting sign23/sign24 equivalence for symbolic ports. The direct
expression has an [evaluation client](research/nine-sharing-sign23-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign23-expression-eval-terminal-independent/README.md),
for input one at abstract and current ports, inheriting the documented partial
historical provider observations. Expression-zero composition and the iPRA
endpoint were separate. An [expression-zero equivalence](research/nine-sharing-sign23-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign23-expression-equivalence-terminal-independent/README.md),
now composes the current-port Fin23 and Fin24 expressions. The polynomial
bridge is checked by a [direct client](research/nine-sharing-sign23-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign23-concrete-polynomial-bridge-terminal-independent/README.md),
at the scoped `-M3600` interpreter limit with the sampled 4 GiB RSS cap. The
[direct iPRA endpoint](research/nine-sharing-sign23-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign23-endpoint-terminal-independent/README.md),
checks native, standard, and translated-standard proof-existence equivalences
for the symbolic Fin23 expression, with a successful outer exit and final
postflight. Inherited historical provider and point-observation qualifications
remain. The external degree-eight and coefficient-byte descriptions are not
formally bound to this Lean expression; this is not a Jones nine-variable
endpoint. A [Lean degree-upper client](research/nine-sharing-sign23-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign23-degree-upper-terminal-independent/README.md),
proves its polynomial total degree is at most eight for arbitrary integer ports
and the current ports, with four no-op/unreachable tactic warnings. A residual
source header says sign24; the pinned declarations and theorem are sign23.
An [independently audited lower-bound ingredients client](research/nine-sharing-sign23-leading-coeff-check/README.md)
checks two leading residual axis identities, each square's degree-eight
coefficient one, and degree-at-most-two bounds for the other residuals. The
[full coefficient and lower-bound client](research/nine-sharing-sign23-full-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign23-full-coeff-terminal-independent/README.md),
checks that the full seed axis degree-eight coefficient is two and proves
`8 ≤ toPolynomial.totalDegree` for the abstract expression at arbitrary integer
ports. It records four unused-simp warnings. A combined exact equality theorem
is provided by an [exact-degree client](research/nine-sharing-sign23-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign23-exact-degree-terminal-independent/README.md),
which proves `toPolynomial.totalDegree = 8` for the abstract expression at all
integer port vectors and for current ports. External byte binding remains
separate.
A [22-witness degree-12 candidate](research/nine-sharing-sign22-dodecic-ky-candidate/README.md),
[independently audited](reviews/nine-sharing-sign22-dodecic-ky-independent/README.md),
eliminates kY by a natural product. Its fixed-input external square-sum has
exact degree twelve, trading degree for one fewer witness. The sign22→23 and
subsequent model bridges, JSON-to-Lean binding, and iPRA endpoint remain open.
A [seed syntax and squares client](research/nine-sharing-sign22-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign22-seed-squares-terminal-independent/README.md),
checks symbolic seed zero iff its 13 residuals vanish; it does not establish
the degree or bridge in Lean. A [coordinate client](research/nine-sharing-sign22-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign22-coordinate-terminal-independent/README.md),
checks the natural kY lift, recovery and lift-after-drop identity, with one
unused-variable warning. A [residual-transfer client](research/nine-sharing-sign22-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign22-transfers-terminal-independent/README.md),
checks all 13 rows, with 43 linter warnings. A [pointwise zero bridge](research/nine-sharing-sign22-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign22-zero-assembly-terminal-independent/README.md),
now checks both directions along the natural kY lift and drop. The existential
composition is checked by a [same-input client](research/nine-sharing-sign22-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign22-seed-iff-terminal-independent/README.md),
for arbitrary symbolic ports. The direct expression and iPRA endpoint remain
separate. A [direct expression evaluation client](research/nine-sharing-sign22-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign22-expression-eval-terminal-independent/README.md),
checks input-one evaluation at abstract and current ports, with historical
partial-provider qualifications. A [direct expression-zero equivalence](research/nine-sharing-sign22-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign22-expression-equivalence-terminal-independent/README.md),
checks current-port Fin22/Fin23 zero existence in the stated IΣ₁ models. The
polynomial bridge is checked by a [direct client](research/nine-sharing-sign22-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign22-concrete-polynomial-bridge-terminal-independent/README.md),
under the scoped `-M3600` interpreter limit and sampled 4 GiB RSS cap. The
[direct iPRA endpoint](research/nine-sharing-sign22-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign22-endpoint-terminal-independent/README.md),
checks native, standard, and translated-standard proof-existence equivalences
for the symbolic Fin22 expression, with a successful outer exit and final
postflight. Inherited provider and point-observation qualifications remain.
The external degree-twelve and coefficient-byte descriptions are not formally
bound to this Lean expression; it is not a Jones nine-variable endpoint. A
[Lean degree-upper client](research/nine-sharing-sign22-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign22-degree-upper-terminal-independent/README.md),
proves total degree at most twelve for arbitrary integer ports and current
ports, with four no-op/unreachable tactic warnings. The exact lower bound is
separate. A [lower-bound ingredients attempt](research/nine-sharing-sign22-leading-rows-check/README.md),
[independently audited](reviews/nine-sharing-sign22-leading-rows-terminal-independent/README.md),
failed its first N0 axis identity due to omitted lower-order terms, reporting
`sorryAx`; no object, later stages, or postflight were produced. A [corrected
retry](research/nine-sharing-sign22-leading-rows-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign22-leading-rows-retry-terminal-independent/README.md),
checks the two leading axis identities, other-row weighted degree at most
four and diagonal degree nonincrease. Three fallback warnings remain; the
coefficient and exact lower bound were separate. A [square-coefficient client](research/nine-sharing-sign22-leading-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign22-leading-coeff-terminal-independent/README.md),
checks twelfth-degree coefficients 256 and 16 for the two leading squares.
It records four tactic warnings; the full sum and lower bound remain separate.
A [full coefficient and lower-bound client](research/nine-sharing-sign22-full-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign22-full-coeff-terminal-independent/README.md),
checks that the full seed axis degree-twelve coefficient is 272 and proves
`12 ≤ toPolynomial.totalDegree` for the abstract expression at arbitrary integer
ports. It records 12 tactic warnings. A combined equality theorem and external
byte binding were separate. An [exact-degree client](research/nine-sharing-sign22-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign22-exact-degree-terminal-independent/README.md),
combines the two bounds in Lean and proves `toPolynomial.totalDegree = 12` for
the abstract expression at every integer port vector and for current ports.
External JSON, coefficient-byte and PDF binding remains separate.
A [21-witness degree-14 candidate](research/nine-sharing-sign21-degree14-s-candidate/README.md),
[independently audited](reviews/nine-sharing-sign21-degree14-s-independent/README.md),
substitutes the natural normalized-S product. Its fixed-input external square-sum
has exact degree fourteen. The sign21→22 and subsequent model bridges and
iPRA endpoint remain open. A [syntax and squares client](research/nine-sharing-sign21-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign21-seed-squares-terminal-independent/README.md),
checks symbolic seed zero iff its 12 residuals vanish; it does not prove the
degree or model bridge in Lean. A [coordinate client](research/nine-sharing-sign21-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign21-coordinate-terminal-independent/README.md),
checks the natural normalized-S lift, recovery and lift-after-drop identity,
with one unused-variable warning. A [residual-transfer client](research/nine-sharing-sign21-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign21-transfers-terminal-independent/README.md),
checks all 12 rows with 42 linter warnings. A [pointwise zero bridge](research/nine-sharing-sign21-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign21-zero-assembly-terminal-independent/README.md),
now checks both directions along the natural normalized-S lift and drop. The
existential composition is checked by a [same-input client](research/nine-sharing-sign21-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign21-seed-iff-terminal-independent/README.md),
for arbitrary symbolic ports. The direct expression and iPRA endpoint remain
separate. A [direct expression evaluation client](research/nine-sharing-sign21-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign21-expression-eval-terminal-independent/README.md),
checks input-one evaluation at abstract and current ports, with historical
partial-provider qualifications. An [expression-zero equivalence](research/nine-sharing-sign21-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign21-expression-equivalence-terminal-independent/README.md),
checks current-port Fin21/Fin22 zero existence in the stated IΣ₁ models. The
polynomial bridge is checked by a [direct client](research/nine-sharing-sign21-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign21-concrete-polynomial-bridge-terminal-independent/README.md),
under scoped `-M3600` and the sampled 4 GiB RSS cap. The iPRA endpoint and
[direct iPRA endpoint](research/nine-sharing-sign21-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign21-endpoint-terminal-independent/README.md),
checks native, standard, and translated-standard proof-existence equivalences
for the symbolic Fin21 expression, with a successful outer exit and final
postflight. Historical provider and point-observation qualifications remain.
The external degree-fourteen and coefficient-byte descriptions are not formally
bound to this Lean expression; it is not a Jones nine-variable endpoint.
A [Lean degree-upper client](research/nine-sharing-sign21-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign21-degree-upper-terminal-independent/README.md),
proves its polynomial total degree is at most fourteen for arbitrary integer
ports and the current ports, with four no-op/unreachable tactic warnings. The
exact lower bound remains separate. An [independently audited ingredients
client](research/nine-sharing-sign21-leading-coeff-check/README.md) checks the
leading septic row and axis identity, diagonal degree nonincrease and other
residuals' weighted degree at most six, with nine fallback warnings. The
coefficient and lower bound remain separate.
A [full coefficient and lower-bound client](research/nine-sharing-sign21-full-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign21-full-coeff-terminal-independent/README.md),
checks that the seed axis degree-fourteen coefficient is one and proves
`14 ≤ toPolynomial.totalDegree` for the abstract expression at arbitrary
integer ports. It records ten tactic warnings. A combined equality theorem and
external byte binding were separate. An [exact-degree client](research/nine-sharing-sign21-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign21-exact-degree-terminal-independent/README.md),
combines the two bounds in Lean and proves `toPolynomial.totalDegree = 14` for
the abstract expression at every integer port vector and for current ports.
External JSON, coefficient-byte and PDF binding remains separate.
A [20-witness degree-20 candidate](research/nine-sharing-sign20-degree20-e-candidate/README.md),
[independently audited](reviews/nine-sharing-sign20-degree20-e-independent/README.md),
eliminates E by a natural product and has exact external fixed-input degree 20
when beta is nonzero. Its model bridge, Lean degree and byte binding, and iPRA
endpoint remain open.
The source-reviewed [78 positive bridge draft](research/ordinary14-root78-positive-bridge-draft/README.md)
proposes composing that symbolic graph chain with the quotient-88 positive
bridge. It remains unelaborated and is not a checked consistency endpoint.
The source-reviewed [78 iPRA adapter draft](research/ordinary14-root78-ipra-endpoint-draft/README.md)
proposes native, standard and equality-only derivability declarations. Its
[static import inventory](research/ordinary14-root78-endpoint-import-inventory/README.md)
records draft headers and directly named qualified sources only. Neither is
a Lean, provider/axiom, physical-byte or internal proof-existence check.
The independently reviewed [provider-readiness survey](reviews/ordinary14-root78-provider-readiness-independent/README.md)
records a bounded 76-source frontier and differing retained objects for one
shared module; it does not certify that provider roots may be mixed. A
source-reviewed [slim port-bounds helper](research/ordinary14-compact-port-bounds-slim-draft/README.md)
copies the needed bounds lemma with narrower direct imports, but is not yet
elaborated or substituted into the endpoint chain.
The separately reviewed [isolated slim overlay](research/ordinary14-root78-slim-overlay/README.md)
records the candidate substitutions in copies of the draft sources. It does
not change the original clients or establish Lean name resolution, provider
compatibility or a checked endpoint.
The reviewed [refusal-only preflight](research/ordinary14-root78-slim-no-lean-preflight/README.md)
checks selected hashes, resources and collision observations, but always
refuses to launch. Provider ancestry, exclusive slot allocation, actual Lean
resolution and the monitored runner remain unresolved.
The reviewed [parent-to-88 first-cut draft](research/ordinary14-parent-to-88-first-cut-draft/README.md)
is now tracked as a dependency of the proposed parent witness; it remains
unelaborated like the rest of that source chain.
The source-reviewed [compact 78/88 composition](research/ordinary14-78-88-compact-model-composition-draft/README.md)
proposes the next symbolic-port link. It remains unelaborated and is not an
88-to-parent or iPRA endpoint theorem.
The source-reviewed [88 first-quotient draft](research/ordinary14-88-first-quotient-draft/README.md)
proposes the `q³` quotient and first root from the 88 graph's own zero. It
remains unelaborated and is only one input to the parent bridge.
The source-reviewed [first/main large-k draft](research/ordinary14-first-main-large-k-draft/README.md)
proposes the required Pell growth from explicit first and main norms. It
remains unelaborated and is not yet extracted from the 88 graph.
The source-reviewed [88 main-norm draft](research/ordinary14-88-main-norm-draft/README.md)
proposes extracting the other Pell norm from that graph's own zero. It remains
unelaborated and is not yet a complete parent bridge.
The source-reviewed [first-root gap draft](research/ordinary14-first-root-gap-draft/README.md)
proposes the needed strict Pell-root inequality from explicit natural bounds.
It remains unelaborated and must still be connected to the graph valuation.
The source-reviewed [88 own-zero root-gap composition](research/ordinary14-88-first-root-gap-draft/README.md)
proposes that connection using the same graph's first and main norms. It is
unelaborated and does not yet construct a parent witness.
The source-reviewed [88-to-parent ring client](research/ordinary14-88-parent-ring-client-draft/README.md)
proposes the 14-to-13 field and fresh-root carrier identities. It is
unelaborated and does not by itself prove a positive model witness.
The source-reviewed [fresh parent-root fact](research/ordinary14-fresh-parent-root-draft/README.md)
and [projected parent fields](research/ordinary14-88-parent-fields-draft/README.md)
propose the positivity and nonfirst residual pieces. Both remain unelaborated;
the first residual and complete parent model zero are still required.
The source-reviewed [parent first-residual client](research/ordinary14-88-parent-first-draft/README.md)
proposes that missing first-field identity under explicit quotient, root and
cast hypotheses. It remains unelaborated and is not a complete model zero.
The source-reviewed [88-to-parent model-map draft](research/ordinary14-88-to-parent-model-map-draft/README.md)
proposes assembling the complete positive parent witness from the 88 zero,
without a K bound in this direction. It remains unelaborated; the converse,
provider verification and iPRA endpoint are still open.
The source-reviewed [parent/88 model-equivalence draft](research/ordinary13-14-parent-88-model-equivalence-draft/README.md)
proposes both positive-zero directions at the same natural ports. It and its
dependencies remain unelaborated; no iPRA or file-binding theorem follows yet.
The source-reviewed [quotient-88 positive bridge draft](research/ordinary14-quotient88-positive-bridge-draft/README.md)
proposes composing that wrapper with the existing parent bridge at the same
symbolic ports. It remains unelaborated and does not establish an endpoint or
physical-byte association.
The source-reviewed [quotient-88 iPRA adapter draft](research/ordinary14-quotient88-ipra-endpoint-draft/README.md)
proposes native, standard and equality-only derivability declarations using
that bridge. The declarations and dependencies are unelaborated; they do not
yet establish a checked internal proof-existence result.
The source-reviewed [parent first-quotient facts](research/ordinary14-parent-first-quotient-facts-draft/README.md)
propose the reverse direction's `q³ ∣ Y` and divisibility of `|Bt|` without
choosing a sign. They remain unelaborated and are not yet bound to the parent
graph or composed into a positive witness.
The source-reviewed [13-parent scaled-norm binding](research/ordinary13-parent-scaled-norms-draft/README.md)
proposes the same-valuation bridge to existing adaptive norms. It remains
unelaborated and does not itself construct the reverse positive witness.
The source-reviewed [parent transport/quotient draft](research/ordinary13-parent-transport-quotients-draft/README.md)
proposes the positive transport and `q³` quotient from that same zero. It
remains unelaborated and is not yet a 14-variable witness map.
The source-reviewed [parent-to-88 ring client](research/ordinary13-parent-to-88-ring-client-draft/README.md)
proposes the slot and fresh-root field identities. It remains unelaborated and
does not establish the target guard or positive model witness.
The source-reviewed [13-parent four-field draft](research/ordinary13-parent-four-fields-draft/README.md)
proposes extracting its four residuals from its own zero. It remains
unelaborated and does not by itself supply a target witness.
The source-reviewed [parent-to-88 guard draft](research/ordinary13-parent-to-88-guard-draft/README.md)
proposes the target guard identity from the parent transport balance. It
remains unelaborated and is not a complete target zero.
The source-reviewed [parent-to-88 first-residual draft](research/ordinary13-parent-to-88-first-draft/README.md)
proposes the fresh-root first identity. It remains unelaborated and is not
itself a positive target witness.
The source-reviewed [parent-to-88 model-map draft](research/ordinary13-parent-to-88-model-map-draft/README.md)
proposes the complete positive target witness from a parent zero. It remains
unelaborated; provider and iPRA endpoint verification are still required.
The source-reviewed [88 guard draft](research/ordinary14-88-guard-draft/README.md)
proposes the quotient-guard equality from that graph's own zero. It remains
unelaborated and is one premise of the parent witness construction.
A [sign20 syntax and squares client](research/nine-sharing-sign20-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign20-seed-squares-terminal-independent/README.md),
checks symbolic seed zero iff its 11 residuals vanish. It does not establish
the beta representation, model bridge, Lean degree, or iPRA endpoint. An
[E-coordinate client](research/nine-sharing-sign20-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign20-coordinate-terminal-independent/README.md),
checks the lift and recovery under an explicit model beta representation. A
[residual-transfer client](research/nine-sharing-sign20-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign20-transfers-terminal-independent/README.md),
checks all 11 row identities under the same hypothesis, with 38 linter
warnings. A [pointwise zero bridge](research/nine-sharing-sign20-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign20-zero-assembly-terminal-independent/README.md),
checks both directions under the beta representation hypothesis. Current-port
specialization remained separate. A [same-input existential client](research/nine-sharing-sign20-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign20-seed-iff-terminal-independent/README.md),
checks seed equivalence under that hypothesis. Current-port specialization
is checked by an [independently audited client](research/nine-sharing-sign20-current-iff-check/README.md),
using the current beta representative; its current-data provider has successful
observed children but a failed overall run. Direct-expression composition and
the iPRA endpoint remain separate. A [direct expression evaluation client](research/nine-sharing-sign20-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign20-expression-eval-terminal-independent/README.md),
checks input-one evaluation at abstract and current ports, inheriting the
documented partial historical provider observations. A [direct equivalence
attempt](research/nine-sharing-sign20-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign20-expression-equivalence-failure-independent/README.md),
failed before invoking Lean because the runner retained old family keys and
routing; its earlier prelaunch review missed those post-preflight paths. No
state or theorem was produced. A [corrected retry](research/nine-sharing-sign20-expression-equivalence-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign20-expression-equivalence-retry01-terminal-independent/README.md),
checks current-port Fin20/Fin21 zero existence in the stated IΣ₁ models; one
unused-section-variable warning remains. A [polynomial bridge client](research/nine-sharing-sign20-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign20-concrete-polynomial-bridge-terminal-independent/README.md),
checks the symbolic Fin20 bridge under scoped `-M3600` and the sampled 4 GiB
RSS cap. A [direct iPRA endpoint](research/nine-sharing-sign20-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign20-endpoint-terminal-independent/README.md),
checks native, standard and translated-standard proof-existence equivalences
for the symbolic Fin20 expression, with a successful outer exit and final
postflight. Historical provider and point-observation qualifications remain.
The external degree-twenty and coefficient-byte descriptions are not formally
bound to this Lean expression; it is not a Jones nine-variable endpoint. A
[Lean degree-upper client](research/nine-sharing-sign20-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign20-degree-upper-terminal-independent/README.md),
proves total degree at most twenty for arbitrary integer ports and current
ports, with four fallback warnings. The exact lower bound remains separate.
A [leading-row client](research/nine-sharing-sign20-leading-rows-check/README.md),
[independently audited](reviews/nine-sharing-sign20-leading-rows-terminal-independent/README.md),
checks the two beta-dependent axis identities, diagonal degree nonincrease
and other-row weighted degree at most six, with seven tactic warnings. The
coefficient and exact lower bound remain separate. A [square-coefficient
attempt](research/nine-sharing-sign20-leading-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign20-leading-coeff-failure-independent/README.md),
failed on integer-polynomial constant normalization and reported `sorryAx`;
no coefficient object or final postflight was produced.
A [cast-normalization retry](research/nine-sharing-sign20-leading-coeff-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign20-leading-coeff-retry-failure-independent/README.md),
also failed its final coefficient stage, with two unsolved goals and `sorryAx`;
its first three stages succeeded, but no coefficient object or postflight exists.
A [second cast-normalization retry](research/nine-sharing-sign20-leading-coeff-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign20-leading-coeff-retry02-terminal-independent/README.md),
checks that each of the two distinguished squared axis rows has coefficient
beta to the fourth at degree twenty, for arbitrary integer beta. The full
sum and the exact lower bound remain separate. A [full-coefficient
attempt](research/nine-sharing-sign20-full-coeff-check/README.md),
[independently audited](reviews/nine-sharing-sign20-full-coeff-failure-independent/README.md),
failed in its fifth stage on a distinctness proof with a free port parameter;
the first four stages passed, but no coefficient or lower-bound object and no
final postflight were produced.
A [structural-distinctness retry](research/nine-sharing-sign20-full-coeff-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign20-full-coeff-retry-failure-independent/README.md),
passed five stages, then failed to normalize two port-dependent list counts;
no final seed-coefficient or lower-bound object or postflight was produced.
A [finite-list simplification retry](research/nine-sharing-sign20-full-coeff-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign20-full-coeff-retry02-failure-independent/README.md),
also passed five stages but left two list-count goals unresolved; no sixth
object, lower-bound object or final postflight was produced.
A [count-expansion retry](research/nine-sharing-sign20-full-coeff-retry03-check/README.md),
[independently audited](reviews/nine-sharing-sign20-full-coeff-retry03-failure-independent/README.md),
likewise passed five stages but left boolean syntax-tree equality goals in
the sixth; it produced no sixth object, lower-bound object or postflight.
A [narrow count diagnostic](research/nine-sharing-sign20-count-diagnostic-check/README.md),
[independently audited](reviews/nine-sharing-sign20-count-diagnostic-failure-independent/README.md),
converted the boolean tests to propositional equality but left the two
syntax-tree count goals unsolved; it produced no object or postflight.
A [shape client](research/nine-sharing-sign20-count-shapes-check/README.md),
[independently audited](reviews/nine-sharing-sign20-count-shapes-terminal-independent/README.md),
checks 18 inequalities distinguishing each leading row from the other rows;
its imported provider is a successful child of an overall failed parent run.
A [count client](research/nine-sharing-sign20-count-proof-check/README.md),
[independently audited](reviews/nine-sharing-sign20-count-proof-terminal-independent/README.md),
checks that each leading row occurs exactly once, with four warnings and the
same inherited qualification. A [count-based lower client](research/nine-sharing-sign20-count-lower-check/README.md),
[independently audited](reviews/nine-sharing-sign20-count-lower-terminal-independent/README.md),
checks the full axis coefficient `2 * (p 0)^4` and degree at least twenty
when `p 0 ≠ 0`. Its diagonal provider is a successful child of an overall
failed grandparent. An [exact-degree union](research/nine-sharing-sign20-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign20-exact-degree-terminal-independent/README.md),
checks degree exactly twenty for arbitrary integer ports with `p 0 ≠ 0`, and
unconditionally for the current Lean ports using the checked nonzero result.
The external JSON, Jones and PDF bindings remain separate.
A separate [current-beta nonzero attempt](research/nine-sharing-sign20-current-beta-check/README.md),
[independently audited](reviews/nine-sharing-sign20-current-beta-failure-independent/README.md),
failed because a finite comparison could not unfold the locally irreducible
radix; it produced no positivity or nonzero object or final postflight.
A [radix-unfolding retry](research/nine-sharing-sign20-current-beta-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign20-current-beta-retry-terminal-independent/README.md),
checks positivity and nonzero for the exact current Lean beta port. It does
not bind that port to external bytes or by itself prove the degree lower bound.
A [19-witness degree-44 external candidate](research/nine-sharing-sign19-degree44-y-candidate/README.md),
[independently audited](reviews/nine-sharing-sign19-external-independent/README.md),
eliminates Y and has exact fixed-input degree 44 when beta is nonzero. The
Lean bridge, degree/byte binding and iPRA endpoint remain open. A [syntax and
squares attempt](research/nine-sharing-sign19-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign19-seed-squares-failure-independent/README.md),
hit its 120-second guard during the first syntax compile; no object, square
stage or postflight was produced. A [12-stage syntax retry](research/nine-sharing-sign19-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign19-staged-syntax-terminal-independent/README.md),
checks symbolic seed zero iff its ten staged residuals vanish, with two
warnings. A [Y-coordinate client](research/nine-sharing-sign19-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign19-coordinate-terminal-independent/README.md),
checks lift and recovery under an explicit model beta representation. The
[residual-transfer client](research/nine-sharing-sign19-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign19-transfers-terminal-independent/README.md),
checks all ten rows under the same hypothesis, with 15 warnings. A
[pointwise zero-assembly client](research/nine-sharing-sign19-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign19-zero-assembly-terminal-independent/README.md),
checks both directions under that hypothesis. The existential model bridge
is checked by a [same-input seed-iff client](research/nine-sharing-sign19-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign19-seed-iff-terminal-independent/README.md),
under the same explicit hypothesis. A [current-port client](research/nine-sharing-sign19-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign19-current-iff-terminal-independent/README.md),
checks that hypothesis and the same-input equivalence for the current ports;
the iPRA endpoint remains separate. An [expression-evaluation client](research/nine-sharing-sign19-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign19-expression-eval-terminal-independent/README.md),
checks abstract and current-port symbolic expressions and their evaluation
identities. A [direct expression equivalence](research/nine-sharing-sign19-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign19-expression-equivalence-terminal-independent/README.md),
checks equivalence of current-port Fin19 and Fin20 zero existence in the
relevant models, with one warning. These do not bind the expressions to
external JSON or supply an iPRA endpoint. A [concrete polynomial bridge](research/nine-sharing-sign19-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign19-concrete-polynomial-bridge-terminal-independent/README.md),
checks the symbolic Fin19 `PolynomialBridge` via the Fin20 bridge; the direct
iPRA endpoint is checked by a [three-stage client](research/nine-sharing-sign19-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign19-endpoint-terminal-independent/README.md),
for native, standard and Gödel–Gentzen-translated standard formulations.
This is a symbolic Lean expression; its exact degree in Lean and its
connections to external JSON, Jones coefficients and equation.pdf remain
unproved. Provider surveys are point observations, not a complete
transitive/dynamic ancestry trace.
A further [18-witness degree-94 external candidate](research/nine-sharing-sign18-degree94-root-candidate/README.md),
[independently audited](reviews/nine-sharing-sign18-external-independent/README.md),
eliminates the main-root coordinate. Its fixed-input degree is exactly 94
for nonzero beta by an external coefficient calculation. Its model bridge,
Lean expression, external-to-Lean binding and iPRA endpoint remain open.
A [staged syntax client](research/nine-sharing-sign18-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign18-staged-syntax-terminal-independent/README.md),
checks the symbolic seed-zero iff its nine residuals vanish, in 18 stages
with one warning. The external AST correspondence is source-reviewed, not
a Lean binding; the model bridge and endpoint remain separate.
A [main-root coordinate attempt](research/nine-sharing-sign18-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign18-coordinate-failure-independent/README.md),
failed on finite-vector simplification and recovery, with three `sorryAx`
reports; no coordinate object or final postflight was produced.
A [vector-simplification retry](research/nine-sharing-sign18-coordinate-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign18-coordinate-retry01-failure-independent/README.md),
advanced but failed on numeral embeddings; no module object or postflight was
produced. The independent checker itself was corrected after a stale output
path caused its first invocation to fail.
A [numeral-normalization retry](research/nine-sharing-sign18-coordinate-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign18-coordinate-retry02-failure-independent/README.md),
failed on an ambiguous `sub_self` lemma and an unsolved root-zero goal;
no coordinate object or final postflight was produced.
A [qualified-lemma retry](research/nine-sharing-sign18-coordinate-retry03-check/README.md),
[independently audited](reviews/nine-sharing-sign18-coordinate-retry03-terminal-independent/README.md),
checks main-root zero, coordinate recovery and lift/drop under the explicit
beta representation hypothesis. The full model bridge remains separate.
A [nine-stage residual-transfer client](research/nine-sharing-sign18-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign18-transfers-terminal-independent/README.md),
checks the retained rows under that hypothesis, with 227 mostly unused-simp
warnings. The independent checker required an output-path correction after
its first invocation failed. A [zero-assembly client](research/nine-sharing-sign18-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign18-zero-assembly-terminal-independent/README.md),
checks both pointwise zero directions under the beta representation
hypothesis. A [same-input seed-iff client](research/nine-sharing-sign18-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign18-seed-iff-terminal-independent/README.md),
checks the resulting existential equivalence under the same hypothesis;
its [current-port specialization](research/nine-sharing-sign18-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign18-current-iff-terminal-independent/README.md),
also checks the beta-port representation, with the inherited successful-child
of failed-producer qualification. The endpoint remains separate. An
[expression-evaluation client](research/nine-sharing-sign18-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign18-expression-eval-terminal-independent/README.md),
checks symbolic Fin18 evaluation against the staged seed. A [direct expression
equivalence](research/nine-sharing-sign18-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign18-expression-equivalence-terminal-independent/README.md),
checks current-port Fin18/Fin19 model-zero existence equivalence, with one
warning. A [concrete polynomial bridge](research/nine-sharing-sign18-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign18-concrete-polynomial-bridge-terminal-independent/README.md),
checks the symbolic Fin18 `PolynomialBridge` through Fin19. These do not bind
the expression to external JSON. A [three-stage iPRA endpoint client](research/nine-sharing-sign18-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign18-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated standard proof-existence
formulations for the symbolic expression. Its exact degree in Lean and its
connections to external JSON, Jones coefficients and equation.pdf remain
unproved; provider surveys are point observations, not a complete ancestry trace.
A [16-witness degree-112 external candidate](research/nine-sharing-sign16-degree112-v-candidate/README.md),
[independently checked](reviews/nine-sharing-sign16-external-independent/README.md)
and with its [proof plan reviewed](reviews/nine-sharing-sign16-final-plan-independent/README.md),
substitutes a signed V expression. Its external degree is exactly 112 for
nonzero beta, but proving that the replacement is nonnegative at every new zero
and hence the reverse equivalence remains open. No iPRA endpoint is claimed.
A [generic absdiff ingredient attempt](research/nine-sharing-sign16-absdiff-ingredient-check/README.md),
[independently audited](reviews/nine-sharing-sign16-absdiff-ingredient-failure-independent/README.md),
failed because a tactic was unavailable under its imports; no module object or
postflight was produced.
An [explicit-ring retry](research/nine-sharing-sign16-absdiff-ingredient-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign16-absdiff-ingredient-retry01-terminal-independent/README.md),
checks the square identity and auxiliary norm transport under explicit inner
and signed-norm hypotheses. Deriving those hypotheses from the reduced rows
and obtaining the natural lift remain separate.
A [staged syntax client](research/nine-sharing-sign16-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign16-staged-syntax-terminal-independent/README.md),
checks symbolic seed-zero iff its seven staged residuals vanish, in 17 stages
with one warning. External JSON binding, the signed lift and equivalence remain
open.
A [row-premises client](research/nine-sharing-sign16-row-premises-check/README.md),
[independently audited](reviews/nine-sharing-sign16-row-premises-terminal-independent/README.md),
extracts the inner and signed-Na consequences of seed zero, with shared
evaluations abstract and one warning. Representability, window premises and
the signed lift remain open.
A [shared-values client](research/nine-sharing-sign16-shared-values-check/README.md),
[independently audited](reviews/nine-sharing-sign16-shared-values-terminal-independent/README.md),
identifies the c, root and scale values with natural representatives under
represented beta. Signed R, window premises and the V lift remain separate.
A [further shared-values client](research/nine-sharing-sign16-more-shared-values-check/README.md),
[independently audited](reviews/nine-sharing-sign16-more-shared-values-terminal-independent/README.md),
checks four additional natural interpretations under represented beta;
maintained norms and the V lift remain separate.
A [conditional rank client](research/nine-sharing-sign16-rank-value-check/README.md),
[independently audited](reviews/nine-sharing-sign16-rank-value-terminal-independent/README.md),
identifies signed R with a natural rank under represented ports and `q ≥ F`;
deriving that inequality and the V lift remain open.
A [transport-row client](research/nine-sharing-sign16-transport-row-check/README.md),
[independently audited](reviews/nine-sharing-sign16-transport-row-terminal-independent/README.md),
derives the natural Nt transport equation from seed zero under represented
beta and K; window bounds and the V lift remain separate.
A [remaining-row extraction](research/nine-sharing-sign16-other-rows-check/README.md),
[independently audited](reviews/nine-sharing-sign16-other-rows-terminal-independent/README.md),
checks four more seed-zero consequences with shared evaluations abstract;
identifying maintained norms and obtaining the V lift remain separate.
A [scalar-window attempt](research/nine-sharing-sign16-scalar-window-check/README.md),
[independently audited](reviews/nine-sharing-sign16-scalar-window-failure-independent/README.md),
failed because `zero_le` was applied as a function; no object or postflight was
produced. Its first-index provider survey was a point-in-time check.
A [typed retry](research/nine-sharing-sign16-scalar-window-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign16-scalar-window-retry01-terminal-independent/README.md),
derives `q ≥ F` from seed zero under represented beta/K, positive beta and
explicit MC/MF bounds. The survey caveat persists; direct guards are rechecked.
The remaining norm conditions and V lift are separate.
A [natural inner-equation client](research/nine-sharing-sign16-inner-from-seed-check/README.md),
[independently audited](reviews/nine-sharing-sign16-inner-from-seed-terminal-independent/README.md),
derives the inner equation from seed zero under represented ports and explicit
beta/MC/MF bounds. Union and inherited first-index surveys are point-in-time;
direct guards and overlays were rechecked. The V lift remains open.
[Auxiliary](research/nine-sharing-sign16-aux-from-seed-check/README.md) and
[main norm](research/nine-sharing-sign16-main-norm-check/README.md) clients,
independently audited ([auxiliary](reviews/nine-sharing-sign16-aux-from-seed-terminal-independent/README.md),
[main](reviews/nine-sharing-sign16-main-norm-terminal-independent/README.md)),
derive those norms from seed zero under their stated port hypotheses, without
assuming the deleted V witness. Union and inherited surveys remain point-in-time;
direct guards and overlays were rechecked. Other norms and the V lift remain open.
A [first-norm client](research/nine-sharing-sign16-first-norm-check/README.md),
[independently audited](reviews/nine-sharing-sign16-first-norm-terminal-independent/README.md),
derives that norm using retained tau under seed-zero, represented ports,
positive beta and explicit MC/MF bounds. Union and inherited surveys are
point-in-time; direct guards and overlays were rechecked. The strict norm and
V lift remain separate.
A [strict-factor cancellation ingredient](research/nine-sharing-sign16-strict-factor-check/README.md),
[independently audited](reviews/nine-sharing-sign16-strict-factor-terminal-independent/README.md),
checks generic cancellation under explicit positivity and factor/row
equalities. Their concrete extraction remains separate.
A [strict-norm composition attempt](research/nine-sharing-sign16-strict-norm-check/README.md),
[independently audited](reviews/nine-sharing-sign16-strict-norm-failure-independent/README.md),
failed on two local type mismatches; no object or postflight was produced.
Its provider surveys retain the point-in-time qualification.
A [strict-norm retry](research/nine-sharing-sign16-strict-norm-retry01-check/README.md)
and [window-scale client](research/nine-sharing-sign16-window-scale-check/README.md),
independently audited ([strict](reviews/nine-sharing-sign16-strict-norm-retry01-terminal-independent/README.md),
[scale](reviews/nine-sharing-sign16-window-scale-terminal-independent/README.md)),
derive the strict norm and scale identity under seed zero and represented beta,
with one warning each. Point-in-time provider survey caveats persist; full
window assembly and the V lift remain separate. A [half-window assembly](research/nine-sharing-sign16-window-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign16-window-assembly-terminal-independent/README.md),
checks `2 * Rank < C` under seed zero, represented ports, positive beta and
MC/MF bounds, with one warning. The audit records an initial checker-format
failure; inherited windows ancestry includes an unavailable earlier outer
exit and a successful child of a failed build. Surveys are point-in-time,
while direct guards and overlays were rechecked. The V lift remains open.
A [natural V-lift attempt](research/nine-sharing-sign16-v-lift-check/README.md),
[independently audited](reviews/nine-sharing-sign16-v-lift-failure-independent/README.md),
failed because the representative equality had the opposite orientation;
no object or postflight was produced.
A [symmetry retry](research/nine-sharing-sign16-v-lift-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign16-v-lift-retry01-terminal-independent/README.md),
checks a natural deleted-V representative from seed zero under represented
ports, positive beta and the explicit MC/MF bounds. Sign/window ancestry
includes an uncaptured earlier numeric exit; surveys are point-in-time while
direct guards and overlays were rechecked. Coordinate and residual bridges,
full equivalence and the endpoint remain separate.
A [coordinate client](research/nine-sharing-sign16-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign16-coordinate-terminal-independent/README.md),
checks supplied-gap deleted-row zero and recovery under represented beta,
with one warning. The stronger-hypothesis gap existence is separate above;
the union survey is point-in-time, and transfers/equivalence remain separate.
A [seven-row transfer client](research/nine-sharing-sign16-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign16-transfers-terminal-independent/README.md),
checks the retained residual transfers under represented beta and a supplied gap,
with 345 linter warnings. A [pointwise zero assembly](research/nine-sharing-sign16-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign16-zero-assembly-terminal-independent/README.md),
checks forward zero with a supplied gap and backward zero with gap recovery.
Gap existence has stronger bounds. A [same-input seed equivalence](research/nine-sharing-sign16-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign16-seed-iff-terminal-independent/README.md),
combines them under represented beta/K/MC/MF, positive beta and explicit MC/MF
bounds. Inherited uncaptured-exit, failed-provider-child and point-survey
qualifications remain. A [current-port specialization](research/nine-sharing-sign16-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign16-current-iff-terminal-independent/README.md),
checks that equivalence with model port bounds discharged. Carrier and
inherited surveys are point-in-time while direct guards and overlays were
rechecked; direct expression equivalence and the endpoint remain separate.
An [expression-evaluation client](research/nine-sharing-sign16-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign16-expression-eval-terminal-independent/README.md),
checks abstract and current Fin16 symbolic evaluation. Its generic-removal and
current-data providers retain individually successful observations from failed
producers and deeper ancestry. A [direct expression equivalence](research/nine-sharing-sign16-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign16-expression-equivalence-terminal-independent/README.md),
checks current Fin16/Fin17 model-zero equivalence, with one warning and inherited
failed-parent-child, uncaptured-exit and point-union-survey caveats. The
polynomial bridge is checked by a [concrete transport client](research/nine-sharing-sign16-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign16-concrete-polynomial-bridge-terminal-independent/README.md).
Its point-in-time producer union and inherited failed-parent/uncaptured-exit
caveats remain. A [three-stage iPRA endpoint client](research/nine-sharing-sign16-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign16-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated standard proof-existence
formulations for the symbolic Fin16 expression. Its exact Lean degree and
external JSON/PDF binding remain separate.
A [symbolic Fin14 degree-upper client](research/nine-sharing-sign14-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign14-degree-upper-terminal-independent/README.md),
checks total degree at most 124 for arbitrary integer ports and current ports.
The Lean lower bound/exact degree and external binding remain separate;
inherited partial-parent ancestry is qualified.
A [generic axis-degree ingredient](research/nine-sharing-sign14-axis-degree-generic-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-degree-generic-terminal-independent/README.md),
checks degree 8 under nonzero parameter and explicit correction/rank degree
bounds. Binding the actual staged axis and the lower bound remain separate.
A [generic Na-degree client](research/nine-sharing-sign14-axis-na-generic-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-na-generic-terminal-independent/README.md),
checks degree 62 under nonzero parameter and the stated correction/rank bounds;
actual row/seed binding and the full lower bound remain separate.
A [staged axis root/scale binding](research/nine-sharing-sign14-axis-binding-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-binding-terminal-independent/README.md),
checks five actual shared-node identities, with ten linter warnings. The point
union is not replayed postflight; inner/seed lower and external binding remain separate.
An [actual-inner axis binding](research/nine-sharing-sign14-axis-inner-binding-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-inner-binding-terminal-independent/README.md),
checks staged shared37 has axis degree 8 under `p 0 ≠ 0`, with two warnings.
Point-survey/ancestry qualifications remain; Na/seed lower and external binding
are separate.
A subsequent [actual Na-axis binding](research/nine-sharing-sign14-axis-na-binding-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-na-binding-terminal-independent/README.md),
checks that the actual staged row has degree 62 when `p 0 ≠ 0`. Its two
warnings and inherited point-survey qualifications are recorded. Seed
dominance, the multivariate lower bound and external binding remain separate.
A [seed-axis degree client](research/nine-sharing-sign14-axis-seed-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-axis-seed-degree-terminal-independent/README.md),
checks the staged seed's axis degree is 124 when `p 0 ≠ 0`, using strict
dominance over the other four squared residuals. It records two warnings;
the multivariate diagonal lower bound and external binding remain separate.
A later [exact-degree client](research/nine-sharing-sign14-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-exact-degree-terminal-independent/README.md),
checks the diagonal lower bound and joins it to the upper bound. It proves
total degree exactly 124 for the symbolic Fin14 expression at arbitrary
integer ports with `p 0 ≠ 0`, and at the current ports using their proved
positivity. The run records four warnings and inherits the stated point-survey
and failed-parent ancestry qualifications. External JSON/PDF binding and an
operation count remain separate; this is not the root degree-150 equation.
A [human-readable 14-natural-variable presentation](research/nine-sharing-sign14-readable-equation/README.md),
[independently audited](reviews/nine-sharing-sign14-readable-equation-independent/README.md),
uses distinct input names and explicit positive shifts for the five-residual
98-gate candidate. Its external presentation-to-AST comparison does not
establish Lean JSON, PDF or fixed-port file semantics.
A [readable-syntax Lean probe](research/nine-sharing-sign14-readable-lean-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign14-readable-lean-probe-terminal-independent/README.md),
compiled the definitions stage but failed the first generic ring identity
because an expression numeral was not reduced. No low-identity object or
postflight was produced; a numeral-simplification retry is separate.
A [readable low-identity retry](research/nine-sharing-sign14-readable-lean-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-readable-lean-retry01-terminal-independent/README.md),
checks the generic commutative-ring shared07 identity after reducing the
expression numeral. Remaining row, seed, degree and iPRA bridges are separate.
An [external circuit count](research/nine-sharing-sign14-operation-count/README.md),
[independently audited](reviews/nine-sharing-sign14-operation-count-independent/README.md),
constructs a 98-gate binary arithmetic DAG for the JSON candidate by sharing
exact ordered subtrees, including five squares and their sum. This is an upper
bound under the stated free-leaf convention, not a Lean count or minimality
proof; the JSON-to-Lean binding remains separate.
A [95-gate external sign14 candidate](research/nine-sharing-sign14-95gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-candidate-independent/README.md),
uses two exact integer-ring rewrites to reduce the earlier 98-gate structural
circuit to 38 additions, 17 subtractions and 40 multiplications. The
count is an upper bound under the same free-leaf, exact-sharing convention.
Lean equivalence, endpoint and degree transfer for this new candidate remain
to be proved; external file and PDF bindings remain separate.
A subsequent [94-gate external candidate](research/nine-sharing-sign14-94gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-candidate-independent/README.md),
uses a difference-of-squares identity to replace five copies of one shared
product. Its 94-gate circuit has 37 additions, 17 subtractions and 40
multiplications under the same convention. Lean equivalence, degree, iPRA
endpoint and external-file transfers for this candidate remain separate.
A subsequent [92-gate external candidate](research/nine-sharing-sign14-92gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-92gate-candidate-independent/README.md),
reassociates the Nt residual to reuse an existing difference. Its live
exact-sharing circuit has 37 additions, 16 subtractions and 39
multiplications. Lean equivalence, degree and iPRA endpoints for this further
candidate remain open; the count is an upper bound, not minimality.
A subsequent [90-gate external candidate](research/nine-sharing-sign14-90gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-90gate-candidate-independent/README.md),
factors four copies of a rank term to reuse an existing expression. Its live
exact-sharing circuit has 36 additions, 16 subtractions and 38 multiplications.
Lean equivalence, degree and iPRA endpoints for this further candidate remain
open; the count is an upper bound, not minimality.
A subsequent [89-gate external candidate](research/nine-sharing-sign14-89gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-89gate-candidate-independent/README.md),
rewrites an Nt subexpression to reuse the rank difference. Its exact-sharing
circuit has 35 additions, 16 subtractions and 38 multiplications. Lean
equivalence, degree and iPRA endpoints remain open; no minimality is claimed.
A subsequent [88-gate external candidate](research/nine-sharing-sign14-88gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-88gate-candidate-independent/README.md),
rewrites another Nt difference to reuse the existing rank difference. Its
exact-sharing circuit has 34 additions, 16 subtractions and 38 multiplications.
Lean equivalence, degree and iPRA endpoints remain open; no minimality is claimed.
A [92-gate Lean source draft](research/nine-sharing-sign14-92gate-lean-draft/README.md),
[independently reviewed](reviews/nine-sharing-sign14-92gate-lean-draft-independent/README.md),
expands to the candidate's five external residual ASTs and proposes the Nt
reassociation evaluation equality. It has not been elaborated or checked.
A [93-gate Lean source draft](research/nine-sharing-sign14-93gate-lean-draft/README.md),
[independently reviewed](reviews/nine-sharing-sign14-93gate-lean-draft-independent/README.md),
expands to the five external candidate residuals and proposes the
distributive evaluation bridge. It has not yet been elaborated or checked.
A [93-gate generic seed check](research/nine-sharing-sign14-93gate-lean-check/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-lean-terminal-independent/README.md),
proves the rewritten and 94-gate seeds evaluate equally over every
commutative ring at arbitrary integer ports. Three unused-simp warnings were
recorded. Fixed-input expression, degree and iPRA transfers remain separate.
A [93-gate fixed-input expression client](research/nine-sharing-sign14-93gate-expression-check/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-expression-terminal-independent/README.md),
checks generic commutative-ring evaluation and polynomial equality with the
94-gate expression at arbitrary ports. Model, degree and iPRA transfers remain
separate, as do external JSON/PDF and fixed-port byte bindings.
A [93-gate model-zero client](research/nine-sharing-sign14-93gate-model-check/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-model-terminal-independent/README.md),
checks pointwise and existential equivalence in every stated IΣ₁ model at
arbitrary ports. A separate [exact-degree client](research/nine-sharing-sign14-93gate-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-degree-terminal-independent/README.md),
checks degree 124 at the current ports. The iPRA endpoint and external-file
bindings remain separate.
A [93-gate polynomial-bridge client](research/nine-sharing-sign14-93gate-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-bridge-terminal-independent/README.md),
checks the current-port all-model bridge using the prior 94-gate bridge.
The iPRA endpoints and external-file bindings remain separate.
A subsequent [93-gate external candidate](research/nine-sharing-sign14-93gate-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-93gate-candidate-independent/README.md),
uses distributivity to factor four copies of a rank term. Its exact-sharing
circuit has 37 additions, 17 subtractions and 39 multiplications. Lean
equivalence, degree and iPRA endpoints for this further candidate remain open;
the count is an upper bound, not minimality.
A [94-gate Lean source draft](research/nine-sharing-sign14-94gate-lean-draft/README.md),
[independently reviewed](reviews/nine-sharing-sign14-94gate-lean-draft-independent/README.md),
expands to the candidate's five external residual ASTs and proposes the
difference-of-squares evaluation equalities. It has not been elaborated or checked.
A [94-gate generic seed check](research/nine-sharing-sign14-94gate-lean-check/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-lean-terminal-independent/README.md),
proves the rewritten and 95-gate seeds have equal evaluation for arbitrary
integer ports and every commutative ring. The run reports four unused-simp
warnings; fixed-input expression, degree and iPRA transfers remain separate.
A [94-gate fixed-input expression client](research/nine-sharing-sign14-94gate-expression-check/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-expression-terminal-independent/README.md),
checks generic commutative-ring evaluation and polynomial equality with the
95-gate expression at arbitrary ports. Model, degree and iPRA transfers remain
separate, as do external JSON/PDF and fixed-port byte bindings.
A [94-gate all-model zero client](research/nine-sharing-sign14-94gate-model-check/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-model-terminal-independent/README.md),
checks pointwise and existential zero equivalence with the prior expression
for arbitrary ports in every stated IΣ₁ model. The optimized degree, bridge and
iPRA endpoints remain separate.
A [94-gate exact-degree client](research/nine-sharing-sign14-94gate-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-degree-terminal-independent/README.md),
checks that the optimized current-port polynomial has total degree exactly
124. Its iPRA bridge and endpoints and external-file bindings remain separate.
A [95-gate Lean source draft](research/nine-sharing-sign14-95gate-lean-draft/README.md),
[independently reviewed](reviews/nine-sharing-sign14-95gate-lean-draft-independent/README.md),
expands to the candidate's five external residual ASTs and proposes generic
ring-evaluation equivalences. It has not yet been elaborated or checked.
A [numeral-adjusted Lean check](research/nine-sharing-sign14-95gate-lean-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-lean-retry01-terminal-independent/README.md),
proves that the rewritten and preceding five-square seeds have equal
evaluation for arbitrary integer ports and every commutative ring. The run
reports five unused-simp warnings. Optimized 14-variable expression, degree,
iPRA endpoint and external-file transfers remain separate.
A [fixed-input expression and polynomial client](research/nine-sharing-sign14-95gate-expression-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-expression-terminal-independent/README.md),
checks the optimized and previous 14-variable expressions have equal
evaluation over every commutative ring and equal polynomials at arbitrary
integer ports. Exact-degree and iPRA endpoint clients for the optimized
expression remain separate, as do external JSON/PDF and fixed-port bytes.
A [95-gate all-model zero client](research/nine-sharing-sign14-95gate-model-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-model-terminal-independent/README.md),
checks pointwise and existential zero equivalence with the prior expression
for arbitrary ports in every stated IΣ₁ model. The optimized polynomial
bridge, degree and iPRA endpoint remain separate.
A [95-gate polynomial-bridge client](research/nine-sharing-sign14-95gate-bridge-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-bridge-retry01-terminal-independent/README.md),
checks the current-port all-model bridge after explicitly unfolding the prior
current-expression wrapper. The optimized iPRA endpoint and external-file
bindings remain separate.
A [94-gate symbolic iPRA endpoint client](research/nine-sharing-sign14-94gate-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign14-94gate-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated proof-existence
equivalences for the optimized current-port expression. Its exact degree 124
is separately checked. The 94-gate count and JSON-to-Lean source comparison
are external audits; Lean file, PDF and fixed-port-byte semantics remain separate.
A [95-gate symbolic iPRA endpoint client](research/nine-sharing-sign14-95gate-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated proof-existence
equivalences for the optimized current-port expression. Its exact degree 124
is separately checked. The 95-gate count and JSON-to-Lean source comparison
are external audits; Lean file, PDF and fixed-port-byte semantics remain separate.
A [95-gate exact-degree client](research/nine-sharing-sign14-95gate-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-95gate-degree-terminal-independent/README.md),
transfers total degree exactly 124 to the optimized current-port polynomial.
The iPRA bridge and endpoint and external file binding remain separate.
A [compact prefix transcription](research/nine-sharing-sign14-prefix-formula/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-formula-independent/README.md),
encodes the five external seed residuals in five small ASCII files and checks
their trees against the pinned JSON. This check is external; a proposed Lean
parser and byte-to-staged-row proof, fixed port bytes and PDF binding are
separate.
A [prefix parser and short-row client](research/nine-sharing-sign14-prefix-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-probe-terminal-independent/README.md),
checks that the 51-byte embedded Nt row decodes to the actual staged residual
for arbitrary ports, leaving no input. The other four rows, the JSON-to-byte
and PDF connections, and fixed-port bytes remain separate.
A [direct four-row attempt](research/nine-sharing-sign14-prefix-rows-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-rows-terminal-independent/README.md),
hit Lean's kernel memory limit on the first 689-byte row. It produced no row
object or postflight; the other three rows were not tried. A compositional
approach remains under investigation.
A [generic parser-reflection attempt](research/nine-sharing-sign14-prefix-reflection-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-reflection-terminal-independent/README.md),
failed to simplify three recursive `Option.bind` cases. It produced no
reflection object or postflight; a proof-only retry is in preparation.
A [first proof-only retry](research/nine-sharing-sign14-prefix-reflection-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-reflection-retry01-terminal-independent/README.md),
also failed: its added simplification made no progress in the same three
cases. No reflection object or postflight was produced.
A [second proof-only retry](research/nine-sharing-sign14-prefix-reflection-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-reflection-retry02-terminal-independent/README.md),
failed because its three explicit `change` patterns were not definitionally
equal to the elaborated `Option` do-blocks. It also produced no object or
postflight.
A [third proof-only retry](research/nine-sharing-sign14-prefix-reflection-retry03-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-reflection-retry03-terminal-independent/README.md),
checks the generic fuel-bounded decode/encode theorem with an arbitrary
suffix, using definitional simplification in the binary cases. The concrete
long-row byte and staged-expression bindings remain separate.
A [shared symbolic-code client](research/nine-sharing-sign14-prefix-code-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-code-terminal-independent/README.md),
checks the interpretation of 44 shared nodes and five residual code trees
against the staged Lean expressions. It reports 49 sequencing-linter warnings;
the long-row byte encodings and external JSON/PDF connections remain separate.
A [reflected row00 byte attempt](research/nine-sharing-sign14-prefix-reflected-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-reflected-probe-terminal-independent/README.md),
still hit the kernel memory limit on the complete 689-byte equality. No module
or postflight was produced; the final decode statement depended on that failed
byte declaration. Smaller byte chunks are being investigated.
A [first shared-node chunk attempt](research/nine-sharing-sign14-prefix-chunk-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-chunk-terminal-independent/README.md),
failed on the default recursion-depth limit in the file-head proof. It
produced no object or postflight; a scoped recursion-depth retry is being
prepared.
A [scoped recursion-depth retry](research/nine-sharing-sign14-prefix-chunk-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-chunk-retry01-terminal-independent/README.md),
then hit the kernel memory limit on the file-head theorem and also produced
no object or postflight. Avoiding whole-string conversion is under investigation.
An independently audited [separate 19-byte fragment](research/nine-sharing-sign14-prefix-fragment-check/README.md)
now checks in Lean against the corresponding shared code. A separate
[external chunk audit](reviews/nine-sharing-sign14-prefix-row00-chunks-independent/README.md)
checks that 22 short files concatenate to the pinned 689-byte row. Lean does
not yet establish the full row or the concatenation to the original file.
A [22-fragment whole-row attempt](research/nine-sharing-sign14-prefix-chunked-row-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-chunked-row-terminal-independent/README.md),
timed out after 120 seconds, with no object or postflight. Subtree-aligned
intermediate lemmas are being investigated; the connection to the original
row remains an external check.
An [external subtree-aligned fragment DAG](research/nine-sharing-sign14-prefix-dag-fragments/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-fragments-independent/README.md),
reconstructs all five prefix rows from 29 distinct fragments of at most
32 bytes and 44 acyclic shared-node decompositions. Lean fragment and
composition lemmas remain separate from this external byte check.
A [shared07 fragment lemma](research/nine-sharing-sign14-prefix-dag-lemma-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-lemma-terminal-independent/README.md),
checks its 15-byte embedded subtree fragment against the corresponding
symbolic code. The other fragments and full row remain separate.
A [bulk fragment-composition client](research/nine-sharing-sign14-prefix-dag-composition-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-composition-terminal-independent/README.md),
checks all 29 embedded short-fragment encodings, 44 shared-node compositions
and five row-code compositions. Its 20 stages report 49 sequencing-linter
warnings. Applying the generic decoder theorem to the assembled lists and
the original-file/JSON/PDF links remain separate.
A [five-row fragment-DAG decoder](research/nine-sharing-sign14-prefix-dag-decode-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-decode-terminal-independent/README.md),
checks all five assembled fragment lists decode to their staged Lean
residuals for arbitrary ports. The original full-file/JSON reconstruction
is still external; a polynomial-expression assembly remains separate.
A [fragment-DAG polynomial assembly](research/nine-sharing-sign14-prefix-dag-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-assembly-terminal-independent/README.md),
checks the five-square expression and its equality to the symbolic Fin14
expression for arbitrary ports. The original prefix-file/JSON/PDF connection
and fixed-port bytes remain external or separate; endpoint and degree clients
for the assembled expression are being prepared.
A [fragment-DAG degree-transfer attempt](research/nine-sharing-sign14-prefix-dag-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-degree-terminal-independent/README.md),
failed at import setup because the exact-degree producer's local predecessor
objects were omitted from the overlay. It produced no client object or
postflight; the audit records that its prelaunch direct-producer survey did
not detect this transitive local dependency.
A [provider-closure retry](research/nine-sharing-sign14-prefix-dag-degree-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-degree-retry01-terminal-independent/README.md),
pins and injects the four local degree-producer objects and checks exact
degree 124 for the assembled current-port expression. The original-file,
JSON and PDF connection remains external.
A [fragment-DAG iPRA endpoint client](research/nine-sharing-sign14-prefix-dag-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign14-prefix-dag-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated proof-existence
equivalences for that assembled expression. The separately embedded short
fragments are connected to the original prefix files and JSON by external
checks; Lean file/JSON/PDF semantics and fixed-port byte identity remain separate.
A [15-witness external candidate](research/nine-sharing-sign15-inner-candidate/README.md),
[independently audited](reviews/nine-sharing-sign15-external-independent/README.md),
eliminates the signed inner coordinate and has external fixed-port degree 124
for positive beta. Its proposed non-circular natural lift, equivalence, Lean
degree, endpoint and JSON/PDF binding remain open; a negative-lift test is not
claimed to be a seed zero.
A [14-witness external candidate](research/nine-sharing-sign14-tau-candidate/README.md),
[independently audited](reviews/nine-sharing-sign14-external-independent/README.md),
eliminates tau and has external fixed-port degree 124. The external audit did
not prove the natural lift or equivalence; later symbolic Lean work below checks
those steps. Operation count, Lean degree, endpoint and JSON/PDF binding are
separate. A negative integer lift test is not a seed zero.
A [staged syntax client](research/nine-sharing-sign14-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign14-staged-syntax-terminal-independent/README.md),
checks the symbolic seed-zero characterization in 16 stages. External AST
transcription remains separate; later symbolic lift and equivalence are below.
A [shared-values client](research/nine-sharing-sign14-shared-values-check/README.md),
[independently audited](reviews/nine-sharing-sign14-shared-values-terminal-independent/README.md),
checks c, root and scale evaluations under represented beta. The symbolic tau
lift appears below; JSON binding remains separate.
[Rank](research/nine-sharing-sign14-rank-value-check/README.md) and
[Nt transport](research/nine-sharing-sign14-transport-row-check/README.md)
clients, independently audited ([rank](reviews/nine-sharing-sign14-rank-value-terminal-independent/README.md),
[Nt](reviews/nine-sharing-sign14-transport-row-terminal-independent/README.md)),
check natural rank under represented ports and `q ≥ F`, and natural Nt
transport from seed zero without a tau witness. The tau lift remains separate.
A [noncircular tau-bound client](research/nine-sharing-sign14-tau-bound-check/README.md),
[independently audited](reviews/nine-sharing-sign14-tau-bound-terminal-independent/README.md),
checks `Rank ≤ E*N+k` and natural subtraction embedding from staged seed/Nt
under represented bounded ports, without N0 or a deleted tau witness. Historical
point-survey/uncaptured-exit qualifications remain; coordinate transfers,
equivalence and endpoint remain separate.
A [scalar-window client](research/nine-sharing-sign14-scalar-window-check/README.md),
[independently audited](reviews/nine-sharing-sign14-scalar-window-terminal-independent/README.md),
derives `q ≥ F` from staged seed/Nt under explicit beta/MC/MF bounds, without
N0 or a tau witness. The first-index survey remains point-in-time; equivalence
is separate.
A [signed tau-value client](research/nine-sharing-sign14-tau-value-check/README.md),
[independently audited](reviews/nine-sharing-sign14-tau-value-terminal-independent/README.md),
checks E and signed tau evaluations under represented beta/MC/MF and `q ≥ F`,
without a natural tau witness. Transfers and equivalence remain separate.
A [natural tau-lift client](research/nine-sharing-sign14-tau-lift-check/README.md),
[independently audited](reviews/nine-sharing-sign14-tau-lift-terminal-independent/README.md),
derives a natural shared36 representative from actual staged seed zero and
represented bounded ports, without N0 or a prior tau witness. Point-union and
first-index ancestry caveats remain; transfers, iff and endpoint are separate.
A [supplied-tau coordinate client](research/nine-sharing-sign14-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign14-coordinate-terminal-independent/README.md),
checks lift and recovery without port/sign assumptions, with 47 linter warnings.
The point-union survey remains qualified; residual transfers and iff are separate.
A [five-row transfer client](research/nine-sharing-sign14-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign14-transfers-terminal-independent/README.md),
checks retained residual transfers under a supplied abstract tau, with 255
linter warnings. Zero assembly and equivalence remain separate.
A [zero-assembly attempt](research/nine-sharing-sign14-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign14-zero-assembly-terminal-independent/README.md),
hit the default 200,000-heartbeat limit in the forward stage; no forward
object, reverse stage or postflight was produced.
A [scoped-heartbeat retry](research/nine-sharing-sign14-zero-assembly-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign14-zero-assembly-retry01-terminal-independent/README.md),
hit the 120-second forward compilation guard; no object, reverse stage or
postflight was produced.
A [locally irreducible retry](research/nine-sharing-sign14-zero-assembly-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign14-zero-assembly-retry02-terminal-independent/README.md),
failed because the forward proof referenced the wrong squares family; the
unrun reverse source had the same stale reference. No object or postflight exists.
A [corrected-family retry](research/nine-sharing-sign14-zero-assembly-retry03-check/README.md),
[independently audited](reviews/nine-sharing-sign14-zero-assembly-retry03-terminal-independent/README.md),
checks both pointwise directions with a supplied tau forward and recovery
backward, without port/sign assumptions. A [conditional seed iff](research/nine-sharing-sign14-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign14-seed-iff-terminal-independent/README.md),
combines them with tau lift under represented ports and beta/MC/MF bounds.
Point surveys and inherited ancestry remain qualified; current specialization,
endpoint and external binding are separate.
A [current-port seed specialization](research/nine-sharing-sign14-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign14-current-iff-terminal-independent/README.md),
checks the same-input iff at current symbolic ports. Point-in-time historical
survey/inherited qualifications persist; expression, endpoint and external
binding remain separate.
An [expression-evaluation client](research/nine-sharing-sign14-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign14-expression-eval-terminal-independent/README.md),
checks abstract and current Fin14 symbolic evaluation. Successful-child/
failed-parent ancestry remains qualified. A [direct expression iff](research/nine-sharing-sign14-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign14-expression-equivalence-terminal-independent/README.md),
checks current Fin14/Fin15 model-zero existence equivalence with one warning.
A [concrete polynomial bridge](research/nine-sharing-sign14-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign14-concrete-polynomial-bridge-terminal-independent/README.md),
checks symbolic Fin14 transport through Fin15. Point-union/inherited
qualifications remain. A [three-stage iPRA endpoint client](research/nine-sharing-sign14-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign14-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated standard proof-existence
formulations for this symbolic Fin14 expression. Exact Lean degree and
external JSON/PDF binding remain separate.
A [staged syntax client](research/nine-sharing-sign15-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign15-staged-syntax-terminal-independent/README.md),
checks the symbolic seed-zero characterization in 16 stages. The external AST
comparison is separate; the natural lift, Lean JSON binding, exact Lean degree
and endpoint remain open.
A [signed auxiliary ingredient](research/nine-sharing-sign15-signed-aux-ingredient-check/README.md),
[independently audited](reviews/nine-sharing-sign15-signed-aux-ingredient-terminal-independent/README.md),
checks a generic non-circular auxiliary norm under an explicit signed Na
hypothesis. Extracting that hypothesis from the actual seed and the natural
lift remain separate.
A [shared-values client](research/nine-sharing-sign15-shared-values-check/README.md),
[independently audited](reviews/nine-sharing-sign15-shared-values-terminal-independent/README.md),
checks natural c, root and scale evaluations under represented beta. Signed Na
interpretation and the natural lift remain separate.
A [Na-row client](research/nine-sharing-sign15-na-row-check/README.md),
[independently audited](reviews/nine-sharing-sign15-na-row-terminal-independent/README.md),
extracts the substituted row from actual staged seed zero with shared values
abstract, with one warning. Its concrete interpretation and lift are separate.
A [transport-row client](research/nine-sharing-sign15-transport-row-check/README.md),
[independently audited](reviews/nine-sharing-sign15-transport-row-terminal-independent/README.md),
derives natural Nt transport from staged seed zero under represented beta/K,
without the deleted witness. The window and lift remain separate.
A [rank-value client](research/nine-sharing-sign15-rank-value-check/README.md),
[independently audited](reviews/nine-sharing-sign15-rank-value-terminal-independent/README.md),
checks natural rank representation under explicit represented beta/MC/MF and
`q ≥ F`. Deriving that inequality and the lift remain separate.
A [scalar-window client](research/nine-sharing-sign15-scalar-window-check/README.md),
[independently audited](reviews/nine-sharing-sign15-scalar-window-terminal-independent/README.md),
derives `q ≥ F` from staged seed zero under represented beta/K and the stated
beta/MC/MF bounds. The first-index survey remains point-in-time; the full
window and natural lift remain separate.
A [signed-value client](research/nine-sharing-sign15-signed-value-check/README.md),
[independently audited](reviews/nine-sharing-sign15-signed-value-terminal-independent/README.md),
checks the substituted inner and V values in the difference ring under
represented beta/MC/MF and `q ≥ F`, without assuming a natural inner witness.
The seed-level auxiliary norm and lift remain separate.
An [auxiliary-from-seed client](research/nine-sharing-sign15-aux-from-seed-check/README.md),
[independently audited](reviews/nine-sharing-sign15-aux-from-seed-terminal-independent/README.md),
derives that norm under represented ports and bounds without assuming a
natural deleted-inner witness or its sign. Union and first-index surveys are
point-in-time; other norms, window and lift remain separate.
A [main-norm client](research/nine-sharing-sign15-main-norm-check/README.md),
[independently audited](reviews/nine-sharing-sign15-main-norm-terminal-independent/README.md),
derives the maintained main norm from staged seed zero and represented beta,
without the deleted witness. Its union survey is point-in-time; the full
window and lift remain separate.
A [first-norm client](research/nine-sharing-sign15-first-norm-check/README.md),
[independently audited](reviews/nine-sharing-sign15-first-norm-terminal-independent/README.md),
derives the first norm from the reduced seed and retained tau under represented
bounded ports, without the deleted witness. Union and first-index surveys are
point-in-time; the full window and lift remain separate.
A [strict-norm client](research/nine-sharing-sign15-strict-norm-check/README.md),
[independently audited](reviews/nine-sharing-sign15-strict-norm-terminal-independent/README.md),
derives the strict norm from staged seed zero and represented beta without the
deleted witness, with one warning. Its union survey is point-in-time; window
and lift remain separate.
A [window-scale client](research/nine-sharing-sign15-window-scale-check/README.md),
[independently audited](reviews/nine-sharing-sign15-window-scale-terminal-independent/README.md),
checks the scale identity from staged seed zero and represented beta, with one
warning and inherited point-in-time survey qualification. Half-window and
the natural inner lift remain separate.
A [half-window assembly](research/nine-sharing-sign15-window-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign15-window-assembly-terminal-independent/README.md),
checks `2 * Rank < C` from reduced seed zero under represented bounded ports,
without the deleted witness, with one warning. Union/windows/first-index
surveys are point-in-time and inherited ancestry remains; the natural
representative and bridge are separate.
A [natural inner-lift client](research/nine-sharing-sign15-inner-lift-check/README.md),
[independently audited](reviews/nine-sharing-sign15-inner-lift-terminal-independent/README.md),
derives a natural representative of `C*T − Rank` from actual staged seed zero
and represented bounded ports, without a prior deleted witness or sign.
Point-in-time survey/ancestry caveats remain; transfers and equivalence are separate.
A [supplied-gap coordinate client](research/nine-sharing-sign15-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign15-coordinate-terminal-independent/README.md),
checks lift and recovery without port/sign assumptions, with 41 linter warnings.
Gap existence is separately checked under bounds; the point-union survey is
point-in-time, and residual transfers and equivalence remain separate.
A [six-row transfer client](research/nine-sharing-sign15-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign15-transfers-terminal-independent/README.md),
checks the retained residuals under a supplied abstract gap, with 299 linter
warnings. A [pointwise zero assembly](research/nine-sharing-sign15-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign15-zero-assembly-terminal-independent/README.md),
checks forward zero with a supplied representative and backward zero with
recovery, without port/sign hypotheses. Point-in-time ancestry persists;
an [existential seed equivalence](research/nine-sharing-sign15-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign15-seed-iff-terminal-independent/README.md),
combines the maps with natural lift under represented ports and the stated
beta/MC/MF bounds. Current specialization, endpoint and JSON binding remain separate.
A [current-port specialization](research/nine-sharing-sign15-current-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign15-current-iff-terminal-independent/README.md),
checks that same-input seed equivalence for the current symbolic ports. Current
bounds/union surveys are point-in-time with inherited ancestry qualifications;
direct expression equivalence, endpoint and JSON binding remain separate.
An [expression-evaluation client](research/nine-sharing-sign15-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign15-expression-eval-terminal-independent/README.md),
checks abstract and current Fin15 symbolic evaluation. Provider surveys retain
successful-child/failed-parent ancestry. A [direct expression equivalence](research/nine-sharing-sign15-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign15-expression-equivalence-terminal-independent/README.md),
checks current Fin15/Fin16 zero existence iff, with one warning and inherited
point-survey/ancestry qualifications. A [concrete polynomial bridge](research/nine-sharing-sign15-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign15-concrete-polynomial-bridge-terminal-independent/README.md),
checks symbolic transport through Fin16. Point-union and inherited ancestry
caveats remain. A [three-stage iPRA endpoint client](research/nine-sharing-sign15-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign15-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated standard proof-existence
formulations for the symbolic Fin15 expression. Exact Lean degree and external
JSON/PDF binding remain separate.
A [further shared-values client](research/nine-sharing-sign15-more-shared-values-check/README.md),
[independently audited](reviews/nine-sharing-sign15-more-shared-values-terminal-independent/README.md),
checks four natural component evaluations under represented beta. Assembled
norms and the lift remain separate.
A [remaining-row client](research/nine-sharing-sign15-other-rows-check/README.md),
[independently audited](reviews/nine-sharing-sign15-other-rows-terminal-independent/README.md),
extracts four retained row consequences from seed zero with shared values
abstract. Assembled norms and the lift remain separate.
A [17-witness degree-96 external candidate](research/nine-sharing-sign17-degree96-vdifference-candidate/README.md),
[independently audited](reviews/nine-sharing-sign17-external-independent/README.md),
eliminates a signed difference using the retained Na equation to justify a
natural lift when beta is positive. Its external fixed-port degree is 96;
the Lean model bridge, iPRA endpoint and external-to-Lean binding remain open.
A [generic signed-lift ingredient attempt](research/nine-sharing-sign17-signed-lift-lemmas-check/README.md),
[independently audited](reviews/nine-sharing-sign17-signed-lift-lemmas-failure-independent/README.md),
failed in its first stage on an unavailable ordered-ring class; no first
object, second stage or final postflight was produced.
A [standard-class retry](research/nine-sharing-sign17-signed-lift-lemmas-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-signed-lift-lemmas-retry-terminal-independent/README.md),
checks generic ordered-ring positivity, nonnegative gap and existence of a
model-natural representative under explicit hypotheses. It does not establish
those hypotheses for the concrete sign17 expression or prove its bridge.
A [root-form lift client](research/nine-sharing-sign17-root-lift-check/README.md),
[independently audited](reviews/nine-sharing-sign17-root-lift-terminal-independent/README.md),
checks root and scale positivity and the signed-gap representative for
positive beta and the retained norm equation, with arbitrary natural B and C.
Identifying those terms with the concrete staged syntax remains separate.
A [staged syntax client](research/nine-sharing-sign17-staged-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign17-staged-syntax-terminal-independent/README.md),
checks the symbolic seed-zero iff its eight residuals vanish in 17 stages.
External AST correspondence is source-reviewed, not a Lean binding; the
signed-lift bridge and endpoint remain separate.
An [expression-evaluation client](research/nine-sharing-sign17-expression-eval-check/README.md),
[independently audited](reviews/nine-sharing-sign17-expression-eval-terminal-independent/README.md),
checks the symbolic Fin17 input-one evaluator against that staged seed; it
does not establish the model bridge, endpoint or external binding.
A [degree-upper attempt](research/nine-sharing-sign17-degree-upper-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-upper-failure-independent/README.md),
passed its first two stages but hit the 120-second residual-stage guard;
no residual object, final degree theorem or postflight was produced.
A [shared-node probe](research/nine-sharing-sign17-degree-shared-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-shared-probe-failure-independent/README.md),
passed its generic stage but failed on a no-progress simplification for one
shared node; no shared-node object or postflight was produced.
A [closed-reduction probe retry](research/nine-sharing-sign17-degree-shared-probe-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-shared-probe-retry-failure-independent/README.md),
also passed the generic stage but failed to unfold that locally irreducible
node; no shared-node object or postflight was produced.
A [second probe retry](research/nine-sharing-sign17-degree-shared-probe-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-shared-probe-retry02-terminal-independent/README.md),
checks generic syntax degree and bounds for shared nodes 00–04. The remaining
nodes and full degree bound are separate.
A [staged expansion attempt](research/nine-sharing-sign17-degree-staged-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-staged-failure-independent/README.md),
checked shared05–09 but failed at shared14 in the next stage; no failed-stage
object, later stages or final postflight were produced.
A [compositional staged retry](research/nine-sharing-sign17-degree-staged-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-degree-staged-retry-terminal-independent/README.md),
checks all remaining shared and residual bounds and proves symbolic Fin17
total degree at most 96 for arbitrary integer ports. Exact degree and external
binding remain separate.
An [exact-axis core attempt](research/nine-sharing-sign17-axis-degree-core-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-core-failure-independent/README.md),
failed because a multiplication-degree lemma was missing from its imports;
no object or postflight was produced. The independent checker was corrected
twice before its final pass.
An [explicit-import retry](research/nine-sharing-sign17-axis-degree-core-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-core-retry-failure-independent/README.md),
failed at an imported `Matrix.map` namespace collision with Foundation; no
source theorem, object or final postflight was produced.
A [univariate compatibility probe](research/nine-sharing-sign17-univariate-degree-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-univariate-degree-probe-failure-independent/README.md),
passed the alternative import but left two mapped-degree goals unsolved; the
module object and postflight were not produced.
A [mapped-degree retry](research/nine-sharing-sign17-univariate-degree-probe-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-univariate-degree-probe-retry-failure-independent/README.md),
left the rewrite side condition `0 = 0` unresolved; no module object or
postflight was produced.
A [side-condition retry](research/nine-sharing-sign17-univariate-degree-probe-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-univariate-degree-probe-retry02-terminal-independent/README.md),
checks generic univariate product, dominant-addition and mapped-degree facts.
The concrete lower bound and exact degree remain separate.
An [axis-base attempt](research/nine-sharing-sign17-axis-degree-base-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-base-failure-independent/README.md),
passed its generic replay but failed the affine-degree proof; no axis object
or postflight was produced.
An [explicit-calculation retry](research/nine-sharing-sign17-axis-degree-base-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-base-retry-terminal-independent/README.md),
checks the generic shift and nonzero-z affine factor degrees. Its console label
is inherited from an earlier probe; the state and manifest contain both stages.
The concrete lower bound remains separate.
A [dominant-root factor client](research/nine-sharing-sign17-axis-degree-root-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-root-terminal-independent/README.md),
checks degree 11 for an explicit univariate factor under nonzero parameter.
Its console label is stale; state and manifest show all three stages. Binding
the factor to the staged root and the full lower bound remain separate.
A [root-and-scale client](research/nine-sharing-sign17-axis-degree-scale-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-scale-terminal-independent/README.md),
checks degrees 2, 7, 11 and 23 for explicit univariate pieces under a
nonzero parameter. Binding them to staged syntax and the full lower bound
remain separate; the console label is inherited.
A [corrected-axis binding attempt](research/nine-sharing-sign17-axis-root-binding-corrected-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-root-binding-corrected-failure-independent/README.md),
passed four ingredient stages but failed in the binding stage on cast
normalization and the Lean interpreter memory limit; no binding object or
postflight was produced.
A [cast-normalization retry](research/nine-sharing-sign17-axis-root-binding-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-root-binding-retry-failure-independent/README.md),
again passed four prerequisites but hit the interpreter memory limit in its
binding stage, with no binding object or postflight.
A [split binding diagnostic](research/nine-sharing-sign17-axis-root-binding-staged-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-root-binding-staged-failure-independent/README.md),
checked low and factor modules after four prerequisites, but the final
root/scale stage failed on associativity; no final object or postflight exists.
A [split associativity retry](research/nine-sharing-sign17-axis-root-binding-staged-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-root-binding-staged-retry-terminal-independent/README.md),
checks five shared-node identities on the corrected axis in seven stages;
the console label is stale, while the state and manifest show every stage.
The Na degree and full lower bound remain separate.
A [staged Na axis-degree client](research/nine-sharing-sign17-axis-na-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-na-degree-terminal-independent/README.md),
checks the row06 identity and degree 48 on the corrected axis under `p 0 ≠ 0`,
with two tactic warnings. The full sum lower bound and current-port
specialization remain separate; its console label is stale.
An [other-row axis client](research/nine-sharing-sign17-axis-other-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-other-degree-terminal-independent/README.md),
bounds the other seven residual degrees by 46 on the corrected axis. The
replayed Na stage has two warnings and the console label is inherited;
noncancellation and the full lower bound remain separate.
An [axis noncancellation client](research/nine-sharing-sign17-axis-noncancel-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-noncancel-terminal-independent/README.md),
checks degree 96 for the explicit Na square plus the other squares under
`p 0 ≠ 0`. Equality to the actual seed and the multivariate lower bound remain
separate; the replayed Na stage has two warnings and the console label is inherited.
An [actual seed axis-degree client](research/nine-sharing-sign17-axis-seed-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-seed-degree-terminal-independent/README.md),
checks seed equality to that sum and corrected-axis degree 96 for `p 0 ≠ 0`.
It has two warnings and an inherited console label; the multivariate lower
bound and current-port specialization remain separate.
A [multivariate lower-bound attempt](research/nine-sharing-sign17-axis-degree-lower-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-lower-failure-independent/README.md),
passed twelve stages but failed the axis variable case in the next binding
stage; no binding or lower-bound object or postflight was produced.
A [case-split retry](research/nine-sharing-sign17-axis-degree-lower-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-axis-degree-lower-retry-terminal-independent/README.md),
checks the actual abstract Fin17 expression has total degree at least 96 when
`p 0 ≠ 0`. Replayed stages have 15 linter warnings and the console label is
stale. An [exact-degree union](research/nine-sharing-sign17-exact-degree-check/README.md),
[independently audited](reviews/nine-sharing-sign17-exact-degree-terminal-independent/README.md),
checks exact degree 96 under `p 0 ≠ 0` and for the current Lean ports, including
current-port positivity/nonzero. Its console label is inherited; external
JSON and PDF binding remain separate.
A [beta byte-pattern probe](research/nine-sharing-sign17-beta-byte-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-beta-byte-probe-failure-independent/README.md),
passed fifteen replay stages but failed its final theorem on exponent, depth
and decoder elaboration issues; no beta object or postflight was produced.
An external decompression observation is not a Lean file or gzip binding.
A [natural-decoder retry](research/nine-sharing-sign17-beta-byte-probe-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-beta-byte-probe-retry-terminal-independent/README.md),
checks that the abstract big-endian pattern `31 :: replicate 11814 255`
decodes to symbolic beta and current port zero. Its console label is inherited;
the external gzip snapshot observation, other ports and filesystem/JSON/PDF
bindings remain separate.
An [external mask-byte recomputation](research/nine-sharing-sign17-external-binding-design/README.md),
[independently reviewed](reviews/nine-sharing-sign17-external-masks-independent/README.md),
matches MC and shifted MF bytes using manually inspected Lean recipes and
Python. This is not a Lean file, gzip or JSON binding; K0 is excluded.
A [concrete MC numeral probe](research/nine-sharing-sign17-mc-byte-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-byte-probe-terminal-independent/README.md),
passed fifteen prerequisites but the final compile hit stack overflow; no MC
equality object or postflight was produced.
A [split MC diagnostic](research/nine-sharing-sign17-mc-byte-staged-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-byte-staged-terminal-independent/README.md),
checked literal declaration and reflexivity but again hit stack overflow in the
comparison stage. The successful literal child belongs to a failed parent;
no MC equality object or postflight was produced.
A [bounded MC chunk client](research/nine-sharing-sign17-mc-chunk-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-chunk-terminal-independent/README.md),
checks six finite radix/byte block identities. Its audit records checker and
replayed-object pin corrections; whole-port composition and Lean file binding
remain separate.
A [radix-runs attempt](research/nine-sharing-sign17-mc-radix-runs-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-radix-runs-terminal-independent/README.md),
failed in its final stage on unavailable mask-list identifiers and simplifier
recursion; no radix-run object or postflight was produced.
A [narrow-core retry](research/nine-sharing-sign17-mc-radix-runs-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-radix-runs-retry-terminal-independent/README.md),
compiled a generic digit core but failed its runs stage on a redundant tactic;
no runs object or final postflight was produced. The core is a successful
child of a failed parent.
A [second radix-runs retry](research/nine-sharing-sign17-mc-radix-runs-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-radix-runs-retry02-terminal-independent/README.md),
checks that symbolic lowPort equals the six radix runs. Its replayed core has
one warning and the audit records an object-pin correction; byte composition
and file binding remain separate.
An [external MC block layout](research/nine-sharing-sign17-mc-block-layout/README.md),
[independently reviewed](reviews/nine-sharing-sign17-mc-block-layout-independent/README.md),
reconstructs the pinned 11,815-byte snapshot in 252 blocks from radix digits.
It is Python/filesystem evidence, not a Lean whole-port or file theorem.
An [external MF source-port block layout](research/nine-sharing-sign17-mf-block-layout/README.md),
[independently reviewed](reviews/nine-sharing-sign17-mf-block-layout-independent/README.md),
reconstructs its pinned 11,815-byte snapshot from 2,012 radix digits in 252
blocks. This is external evidence, not a Lean whole-port or file theorem.
An [external K coefficient-recipe check](research/nine-sharing-sign17-k-coefficient-bytes/README.md),
[independently reviewed](reviews/nine-sharing-sign17-k-coefficient-bytes-independent/README.md),
matches the pinned K0 snapshot to the frozen coefficient recipe and three
radix powers. It does not prove the recipe equals Lean's K tile/rank sum or
bind Lean to file, gzip, JSON or PDF.
An [external K block layout](research/nine-sharing-sign17-k-block-layout/README.md),
[independently reviewed](reviews/nine-sharing-sign17-k-block-layout-independent/README.md),
matches 2,021 radix digits and 253 blocks to the raw snapshot from that
coefficient recipe. Lean K-to-array and file binding remain open.
An [external K ranking witness](research/nine-sharing-sign17-k-ranking-witness/README.md),
[independently reviewed](reviews/nine-sharing-sign17-k-ranking-witness-independent/README.md),
reconstructs 942 source-transcribed tile weights and checks their permutation,
order and coefficient entries in Python. It is not a Lean ranking or K theorem.
A [four-case tile-weight sample](research/nine-sharing-sign17-k-tile-sample-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-tile-sample-terminal-independent/README.md),
checks actual Lean weights at indices 0, 926, 126 and 432. The other 938
entries, full ranking and K/file binding remain open.
A [32-row tile-weight batch](research/nine-sharing-sign17-k-weight-batch00-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-batch00-terminal-independent/README.md),
checks actual Lean tile weights for witness rows 0–31. Physical ranks, the
other 910 rows, full K and file binding remain open.
A [second weight batch](research/nine-sharing-sign17-k-weight-batch01-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-batch01-terminal-independent/README.md),
checks witness rows 32–95 against actual Lean tile weights. Ranking, the
remaining entries, full K and file binding remain separate.
A [third weight batch](research/nine-sharing-sign17-k-weight-batch02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-batch02-terminal-independent/README.md),
checks witness rows 96–159. Physical ranking, remaining entries, full K and
file binding remain separate.
A [universal Fin32 aggregation probe](research/nine-sharing-sign17-k-weight-aggregate-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-probe-terminal-independent/README.md),
checks one table theorem for witness rows 0–31 against actual tile weights.
Physical ranking and full K/file binding remain separate.
A [Fin64 aggregate batch](research/nine-sharing-sign17-k-weight-aggregate-batch01-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch01-terminal-independent/README.md),
checks one universal actual-weight theorem for rows 32–95. Ranking and full
K/file binding remain separate.
A [paired aggregate batch](research/nine-sharing-sign17-k-weight-aggregate-batch02-03-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch02-03-terminal-independent/README.md),
checks universal actual-weight theorems for rows 96–223. Physical rank and
full K/file binding remain separate.
A [paired aggregate batch for rows 224–351](research/nine-sharing-sign17-k-weight-aggregate-batch04-05-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch04-05-terminal-independent/README.md),
checks two further universal actual-weight theorems. Rank and K/file binding
remain separate.
A [paired aggregate batch for rows 352–479](research/nine-sharing-sign17-k-weight-aggregate-batch06-07-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch06-07-terminal-independent/README.md),
checks two more universal actual-weight theorems. Rank and K/file binding
remain separate.
A [paired aggregate batch for rows 480–607](research/nine-sharing-sign17-k-weight-aggregate-batch08-09-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch08-09-terminal-independent/README.md),
checks two more universal actual-weight theorems. The candidate ranking and
full K/file binding remain separate.
A [paired aggregate batch for rows 608–735](research/nine-sharing-sign17-k-weight-aggregate-batch10-11-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch10-11-terminal-independent/README.md),
checks two further universal actual-weight theorems. Candidate ranking and
full K/file binding remain separate.
A [final paired aggregate batch for rows 864–941](research/nine-sharing-sign17-k-weight-aggregate-batch14-15-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch14-15-terminal-independent/README.md),
checks one Fin64 and one Fin14 actual-weight theorem. All 942 witness rows
are now covered by separate checked batches; their union, candidate ranking,
full K and external-file binding remain separate.
A [Fin96 union](research/nine-sharing-sign17-k-weight-union96-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-union96-terminal-independent/README.md),
combines the first two batches into one actual-weight theorem for rows 0–95.
An [ordering sample](research/nine-sharing-sign17-k-order-batch01-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-order-batch01-terminal-independent/README.md),
checks 64 nonzero candidate indices and the 63 internal adjacent comparisons
for rows 32–95. Cross-block ordering, full union and K binding remain separate.
A [Start/order probe](research/nine-sharing-sign17-k-order-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-order-probe-terminal-independent/README.md),
checks candidate index 0 is Start and verifies nonzero indices and adjacent
weight comparisons among rows 1–31. The Start-to-next relation is intentionally
not an ordering hypothesis; cross-block order and global rank remain separate.
A [paired ordering client](research/nine-sharing-sign17-k-order-batch02-03-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-order-batch02-03-terminal-independent/README.md),
checks nonzero indices and internal adjacent weight comparisons for rows
96–223, including the 159/160 boundary. Other boundaries, candidate rank
and full K/file binding remain separate.
A [first cross-block ordering client](research/nine-sharing-sign17-k-order-boundaries-early-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-order-boundaries-early-terminal-independent/README.md),
checks actual-weight comparisons at the 31/32 and 95/96 boundaries. Other
block boundaries and the global ranking theorem remain separate.
A [full set of local K ordering checks](research/nine-sharing-sign17-k-order-all-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-order-all-retry-terminal-independent/README.md),
checks Start, nonzero candidate indices, all within-block adjacent
comparisons and all 15 interblock boundaries in 17 stages. The first guard's
prelaunch review was withdrawn before Lean, and the corrected runner checks
the captured `Init` route and sets one thread. These local facts have not yet
been assembled into the global rank or complete K/file binding.
A [global-offset probe](research/nine-sharing-sign17-k-global-rank-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-rank-probe-terminal-independent/README.md),
checks Start and the first 16 nonzero/adjacent cases directly on the nested
Fin942 vectors. It does not establish global assembly or rank.
A [64-case middle-offset probe](research/nine-sharing-sign17-k-global-rank-middle-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-rank-middle-probe-terminal-independent/README.md),
checks positions 449–512 and adjacent comparisons through 513 across a
block boundary. Full global assembly remains separate.
A [global numeric chunk client](research/nine-sharing-sign17-k-global-chunks-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-chunks-terminal-independent/README.md),
checks all 941 nonzero-index cases and all 940 adjacent-weight comparisons
in 15 bounded Lean chunks. Their global partition and the unconditional rank
theorem remain separate.
A [conditional global-rank transport](research/nine-sharing-sign17-k-global-rank-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-rank-terminal-independent/README.md),
derives candidate physical positions from the Fin942 weights under explicit
Start, nonzero and numeric-adjacency hypotheses. Those hypotheses have not
yet been assembled globally; full K and file binding remain separate.
A [global assembly attempt](research/nine-sharing-sign17-k-global-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-assembly-terminal-independent/README.md),
passed its four replay stages but failed on finite-index cast normalization
in the final assembly. It produced no final object or postflight; a targeted
cast-normalization retry is being prepared.
A [cast-normalization retry](research/nine-sharing-sign17-k-global-assembly-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-assembly-retry-terminal-independent/README.md),
fixed 28 branch mismatches but failed on the two chunk00 cases where
`Fin.castLE` wraps a variable. It produced no final object or postflight.
A [second cast-normalization retry](research/nine-sharing-sign17-k-global-assembly-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-global-assembly-retry02-terminal-independent/README.md),
checks the unconditional in-Lean theorem `∀ i, physicalMap (candidate i) = i`
for all 942 candidate entries. The five stages and postflight passed; this
is not yet the complete K coefficient aggregation or an external-file binding.
A [ranked tile-sum reindexing attempt](research/nine-sharing-sign17-k-ranked-tile-sum-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ranked-tile-sum-terminal-independent/README.md),
failed on an extra argument to a finite-surjectivity lemma. It produced no
object or postflight; the control terms and full K aggregation remain separate.
A [ranked tile-sum retry](research/nine-sharing-sign17-k-ranked-tile-sum-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ranked-tile-sum-retry-terminal-independent/README.md),
checks candidate bijectivity and reindexes the actual 942-tile weighted
power sum to the candidate-weight sum for any natural base. Control terms,
sentinels, full K and external-file binding remain separate.
A [generic shifted-sum split](research/nine-sharing-sign17-k-control-append-check/README.md)
and [44-slot symbolic control-vector equality](research/nine-sharing-sign17-k-control-blocks-check/README.md)
have independently passed Lean audits. The control vector's match to the
external coefficient slice is still checked only in Python; combining the
blocks into the actual control-sum identity remains separate.
A [first compositional control-sum attempt](research/nine-sharing-sign17-k-control-block-sum-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-control-block-sum-terminal-independent/README.md),
replayed its two ingredients but failed to match the generic split under the
Fin44 sum. No final object or postflight was produced; an explicit split
retry remains separate.
A [control-sum split retry](research/nine-sharing-sign17-k-control-block-sum-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-control-block-sum-retry-terminal-independent/README.md),
checks the four actual symbolic control sums equal the in-Lean Fin44 weighted
sum. It reports one unused-simp warning; full K and external-file binding
remain separate.
A [Fin986 coefficient recipe](research/nine-sharing-sign17-k-full-coefficients-blocks-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-full-coefficients-blocks-terminal-independent/README.md),
combines 942 doubled tile weights and 44 controls into one in-Lean weighted
sum, with three sentinels separately, and proves the resulting rawWord/K
identities. Literal coefficient-array and external-file bindings remain separate.
A [literal coefficient union attempt](research/nine-sharing-sign17-k-literal-coefficient-union-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-literal-coefficient-union-failure-independent/README.md),
checked eight tile-union stages but failed on recursion depth during final
rawWord transport. The pointwise coefficient report was clean; no final
object or postflight was produced. An explicit finite-sum retry is separate.
A [literal coefficient union retry](research/nine-sharing-sign17-k-literal-coefficient-union-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-literal-coefficient-union-retry-terminal-independent/README.md),
checks the pointwise in-Lean Fin986 literal vector and the resulting actual
rawWord/K identities with sentinels separate. The external JSON/gzip/file
connection and the sentinel collision in a byte-digit representation remain
separate.
The [16 tile-coefficient literal blocks](research/nine-sharing-sign17-k-tile-coefficients-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-tile-coefficients-terminal-independent/README.md),
check all 942 doubled tile weights against the in-Lean literals used in that
union. An [external radix-layout audit](reviews/nine-sharing-sign17-k-byte-bridge-design-independent/README.md)
also checks the sentinel collision at digit 1004 against the pinned snapshot;
it is not a Lean byte or file theorem.
A [generic ofDigits sum probe](research/nine-sharing-sign17-k-ofdigits-sum-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ofdigits-sum-failure-independent/README.md),
failed because an induction `generalizing` argument was unnecessary. Its
clean printed report does not replace the missing object and postflight; a
minimal proof retry is separate.
A [minimal generic ofDigits retry](research/nine-sharing-sign17-k-ofdigits-sum-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ofdigits-sum-retry-terminal-independent/README.md),
checks the arbitrary-base little-endian finite power-sum identity. Concrete K
digits and external-file binding remain separate.
A [generic reversal/increment client](research/nine-sharing-sign17-k-radix-reversal-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-radix-reversal-terminal-independent/README.md),
checks the finite-vector reversal and single-index increment identities. It is
a generic ingredient, not a concrete K byte or external-file theorem.
A [ranked rawWord retry](research/nine-sharing-sign17-k-ranked-rawword-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ranked-rawword-retry-terminal-independent/README.md),
checks the actual rawWord and K symbolic identities, including the ranked
tile sum, 34 control contributions and three sentinels. The frozen
coefficient-array and external-file bindings remain separate.
A [direct control-coefficient attempt](research/nine-sharing-sign17-k-control-coefficients-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-control-coefficients-terminal-independent/README.md),
timed out at the 120-second child limit without an object or postflight.
The split-vector ingredients above replace that monolithic check.
A [ranked rawWord assembly attempt](research/nine-sharing-sign17-k-ranked-rawword-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-ranked-rawword-terminal-independent/README.md),
failed because three fixed sentinel-vector entries were not reduced. It
produced no object or postflight; a targeted retry is being prepared.
A [generic finite-partition probe](research/nine-sharing-sign17-k-partition-probe-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-partition-probe-terminal-independent/README.md),
failed on a nested-offset associativity mismatch. It produced no object or
postflight; a narrow normalization retry is being prepared.
A [normalization retry](research/nine-sharing-sign17-k-partition-probe-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-partition-probe-retry-terminal-independent/README.md),
checks the generic three-block partition after normalizing that offset. This
is a small generic case, not yet the Fin942 global assembly.
A [replayed Fin224 union](research/nine-sharing-sign17-k-weight-union224-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-union224-terminal-independent/README.md),
combines the first four weight batches in one context and checks actual-weight
theorems for rows 0–159 and 0–223. Rank, full union and K binding remain
separate.
A [single-context Fin942 weight union](research/nine-sharing-sign17-k-weight-union942-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-union942-terminal-independent/README.md),
replays all 40 bounded stages and checks a universal actual-weight theorem
for all 942 candidate rows. Its final stage has no warnings; 15 linter
warnings occur in replayed prerequisites. Candidate ordering, physical rank,
full K and external-file binding remain separate.
A [paired aggregate batch for rows 736–863](research/nine-sharing-sign17-k-weight-aggregate-batch12-13-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-aggregate-batch12-13-terminal-independent/README.md),
checks two further universal actual-weight theorems. Candidate ranking and
full K/file binding remain separate.
A [generic Fin.append certificate lemma](research/nine-sharing-sign17-k-weight-append-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-weight-append-terminal-independent/README.md),
checks composition of such certificates. The audit records a checker schema
correction and stale console label; no concrete union or ranking follows yet.
A [conditional rank-certificate attempt](research/nine-sharing-sign17-k-rank-certificate-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-rank-certificate-terminal-independent/README.md),
passed fifteen prerequisites but failed because the physical permutation
namespace was not imported by its provider; no criterion object or postflight
was produced.
A [generic rank criterion](research/nine-sharing-sign17-k-rank-generic-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-rank-generic-terminal-independent/README.md),
checks the abstract result under explicit rank and weight hypotheses. Its
specialization to actual physicalMap, the candidate witness and K remain separate.
A subsequent [actual physical-map criterion](research/nine-sharing-sign17-k-actual-rank-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-actual-rank-terminal-independent/README.md),
checks the specialization with candidate zero/nonzero and descending-weight
hypotheses. It does not establish those hypotheses for the concrete candidate
or bind the full K coefficient or an external file.
A subsequent [adjacent-weight criterion](research/nine-sharing-sign17-k-adjacent-rank-check/README.md),
[independently audited](reviews/nine-sharing-sign17-k-adjacent-rank-terminal-independent/README.md),
reduces the descending hypothesis to 940 neighboring inequalities, still
assuming the candidate zero/nonzero properties. It does not establish the
candidate ranking or K/file binding.
A [symbolic MF radix-digit attempt](research/nine-sharing-sign17-mf-radix-digits-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-radix-digits-terminal-independent/README.md),
passed fifteen prerequisites but failed the final digit theorem on recursion
depth and arithmetic normalization; no object or postflight was produced.
A [structural retry](research/nine-sharing-sign17-mf-radix-digits-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-radix-digits-retry-terminal-independent/README.md),
removed the arithmetic error but failed the first-digit proof at recursion
depth; no digit object or postflight was produced.
A [second structural retry](research/nine-sharing-sign17-mf-radix-digits-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-radix-digits-retry02-terminal-independent/README.md),
checks symbolic highPort+beta/current port3 decoding from 2,012 radix digits,
with one warning. Byte composition and file/gzip/JSON/PDF binding remain separate.
A [ten-chunk client](research/nine-sharing-sign17-mf-chunk-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-chunk-terminal-independent/README.md),
checks ten small radix/byte identities. External fixture matching is separate
Python evidence; no whole-port or file/gzip theorem follows.
A [concrete MF block-composition client](research/nine-sharing-sign17-mf-compose-blocks-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-compose-blocks-terminal-independent/README.md),
checks equal decoding of 251 aligned radix/byte blocks plus a tail. Two prior
stages have warnings; symbolic digit-list linkage and external file binding
remain separate.
A [symbolic MF byte-list attempt](research/nine-sharing-sign17-mf-whole-bytes-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-whole-bytes-terminal-independent/README.md),
passed 22 prerequisites but failed the final append/cons normalization; no
symbolic MF byte-list object or postflight was produced.
A [cons-normalization retry](research/nine-sharing-sign17-mf-whole-bytes-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-whole-bytes-retry-terminal-independent/README.md),
passed 22 prerequisites but left nil-append terms in the final equality;
no symbolic MF byte-list object or postflight was produced.
A [nil-append retry](research/nine-sharing-sign17-mf-whole-bytes-retry02-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mf-whole-bytes-retry02-terminal-independent/README.md),
checks symbolic highPort+beta/current port3 equals an explicit compact byte-list
decoding, with three final warnings. The audit records checker corrections;
external raw layout and Lean file/gzip/JSON/PDF binding remain separate.
A [generic block-composition attempt](research/nine-sharing-sign17-mc-compose-core-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-compose-core-terminal-independent/README.md),
passed eighteen prerequisites but failed the final flatten-tail induction;
no composition object or postflight was produced.
A [composition retry](research/nine-sharing-sign17-mc-compose-core-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-compose-core-retry-terminal-independent/README.md),
checks generic aligned block, repetition and flattened-tail facts. Its replayed
core has one warning; concrete whole-port application and external file binding
remain separate.
A [concrete block-composition client](research/nine-sharing-sign17-mc-compose-blocks-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-compose-blocks-terminal-independent/README.md),
checks the 251 aligned blocks and tail decode equally in Lean. Connecting this
to symbolic lowPort and file/gzip/JSON/PDF binding remains separate.
A [whole-byte-list attempt](research/nine-sharing-sign17-mc-whole-bytes-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-whole-bytes-terminal-independent/README.md),
passed twenty prerequisites but left a replicate-append equality unresolved;
no symbolic port-byte-list object or postflight was produced.
A [replicate-append retry](research/nine-sharing-sign17-mc-whole-bytes-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-mc-whole-bytes-retry-terminal-independent/README.md),
checks that symbolic lowPort/current port2 equals base-256 decoding of an
explicit compact little-endian natural-byte list. A separate Python audit
matches that layout to a raw snapshot; no Lean file/gzip/JSON/PDF theorem follows.
A [concrete-root evaluation attempt](research/nine-sharing-sign17-concrete-root-check/README.md),
[independently audited](reviews/nine-sharing-sign17-concrete-root-failure-independent/README.md),
failed in its first stage on multiplication associativity; no first-stage
object, concrete-gap stage or postflight was produced.
A [concrete-root retry](research/nine-sharing-sign17-concrete-root-retry-check/README.md),
[independently audited](reviews/nine-sharing-sign17-concrete-root-retry-terminal-independent/README.md),
checks the shared evaluations and a natural gap from the actual staged row06
under represented positive beta and row-zero. The full zero equivalence remains
separate.
A [gap-from-seed client](research/nine-sharing-sign17-gap-from-seed-check/README.md),
[independently audited](reviews/nine-sharing-sign17-gap-from-seed-terminal-independent/README.md),
derives the natural gap directly from symbolic seed zero under represented
positive beta. Zero assembly and the endpoint remain separate.
A [conditional coordinate client](research/nine-sharing-sign17-coordinate-check/README.md),
[independently audited](reviews/nine-sharing-sign17-coordinate-terminal-independent/README.md),
checks the deleted row and coordinate lift/drop when a natural gap with the
required embedding is supplied, with two warnings. Gap existence and the full
model bridge remain separate.
A [conditional residual-transfer client](research/nine-sharing-sign17-transfers-check/README.md),
[independently audited](reviews/nine-sharing-sign17-transfers-terminal-independent/README.md),
checks eight row transfers given that gap, with 382 mostly unused-simp warnings.
A [conditional zero-assembly client](research/nine-sharing-sign17-zero-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign17-zero-assembly-terminal-independent/README.md),
checks both pointwise directions, supplying the gap forward and recovering it
backward. A [positive-beta seed-iff client](research/nine-sharing-sign17-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign17-seed-iff-terminal-independent/README.md),
combines these directions with gap existence into same-input existential
equivalence under represented positive beta. A [current-port specialization](research/nine-sharing-sign17-current-iff-retry01-check/README.md),
[independently audited](reviews/nine-sharing-sign17-current-iff-retry01-terminal-independent/README.md),
checks positivity and representation of current beta in the relevant models
and the corresponding seed equivalence. Its historical port provider has
successful children of a failed overall run. A [direct expression equivalence](research/nine-sharing-sign17-expression-equivalence-check/README.md),
[independently audited](reviews/nine-sharing-sign17-expression-equivalence-terminal-independent/README.md),
checks current-port symbolic Fin17/Fin18 model-zero equivalence, with one
warning. A [concrete polynomial bridge](research/nine-sharing-sign17-concrete-polynomial-bridge-check/README.md),
[independently audited](reviews/nine-sharing-sign17-concrete-polynomial-bridge-terminal-independent/README.md),
checks the symbolic Fin17 `PolynomialBridge` through Fin18. A [three-stage
iPRA endpoint client](research/nine-sharing-sign17-endpoint-check/README.md),
[independently audited](reviews/nine-sharing-sign17-endpoint-terminal-independent/README.md),
checks native, standard and Gödel–Gentzen-translated standard proof-existence
formulations for that symbolic expression. Its exact degree in Lean and its
connections to external JSON, Jones coefficients and equation.pdf remain
unproved; provider surveys are point observations, not a complete ancestry trace.
A finite [positive-gate octic search](research/nine-sharing-octic-positive-elimination-search/README.md),
[independently audited](reviews/nine-sharing-octic-positive-elimination-independent/README.md),
reaches at best 23 witnesses among 19 ordered states when every step preserves
residual syntactic degree at most four. This excludes no other transformation
and is not a general variable-count lower bound or a Lean theorem.
A [degree-five variant](research/nine-sharing-decic-positive-elimination-search/README.md),
[independently audited](reviews/nine-sharing-decic-positive-elimination-independent/README.md),
likewise reaches at best 23 witnesses among 22 ordered states; its scope is
the same narrow stepwise syntactic positive-gate search.
A [direct-elimination frontier survey](research/nine-sharing-direct-elimination-frontier-search/README.md),
[independently audited](reviews/nine-sharing-direct-elimination-frontier-independent/README.md),
checks 65 ordered positive-gate states from the sign23 syntax. Its best
residual syntactic degree bounds are 4, 6, 7, 10 and 22 for 23 through 19
witnesses, respectively. This finite survey is not a general optimality,
exact-degree or Lean model result.
A [local Nt divisibility obstruction](research/nine-sharing-sign26-nt-divisibility-local-obstruction/README.md),
[independently audited](reviews/nine-sharing-sign26-nt-divisibility-independent/README.md),
shows that dropping Nt and its sole v4 coordinate loses a condition in a
local parameter family. It does not constrain solutions of the full system
or establish a witness-count lower bound.
A [one-step survey](research/nine-sharing-sign27-single-positive-cut-survey/README.md),
[independently audited](reviews/nine-sharing-sign27-single-cut-independent/README.md),
checks the syntactic-degree effect of the seven directly eligible positive
cuts in that candidate. It excludes other reductions and is not a lower bound.
A [local gap/Nt obstruction](research/nine-sharing-sign27-gap-nt-local-obstruction/README.md),
[independently checked](reviews/nine-sharing-sign27-gap-nt-independent/README.md),
shows that those two equations and basic nonnegativity alone do not force the
coordinate reconstructed by a prospective gap elimination to be natural.
It does not constrain the full system or prove a witness-count lower bound.
A [restricted survey](research/nine-sharing-sign31-sextic-positive-cut-survey/README.md),
[independently reviewed](reviews/nine-sharing-sign31-positive-cut-survey-frontier-independent/README.md),
enumerates the sequential positive-cut substitutions that preserve
syntactic residual degree at most three. Its maximum of three further cuts
is not a semantic lower bound or a constraint on different encodings.
A [single-cut syntactic substitution survey](research/nine-sharing-sign33-single-cut-substitution-survey/README.md),
[independently audited](reviews/nine-sharing-sign33-single-cut-survey-frontier-independent/README.md),
finds a degree-3 or degree-4 residual in each of the 19 single-cut substitutions
into this residual list. This describes syntax only; it does not exclude
cancellation, other encodings, multiple changes or a 32-witness quartic.

A [nine-natural-coordinate Jones expression built from the 38-witness seed](research/nine-sharing-norm38-ipra-endpoint-check/README.md)
now has [independently audited Lean endpoints](reviews/nine-sharing-norm38-ipra-endpoint-terminal-frontier-independent/README.md)
for the native and standard iPRA mapped-refutation equivalences and the
standard mapped Gödel–Gentzen consistency equivalence. The checked expression
is symbolic, `ExecutableJones.expression (SharingSeed38.seed
CurrentWindowCarry2011.ports) 0`; the coordinates range over the naturals,
including zero. This does not yet bind an exported literal equation or PDF,
or establish the final expression's operation count or exact degree. The retained
initial-agreement ancestor has successful Lean child exits but no captured
numeric outer exit; its inherited provider and point-observation limits remain.
An [external degree survey](research/nine-seed38-jones-metric-survey/README.md),
[independently reviewed by manual transcription and affine propagation](reviews/nine-seed38-jones-metric-transcription-frontier-independent/README.md),
gives the conservative upper bound `291404·5^39 + 860` for that symbolic
nine-variable expression. This is not a Lean degree theorem, an exact degree,
an operation count, or a literal-export binding.
A [compact named-formula draft](research/nine-seed38-jones-named-formula-draft/FORMULA.md)
has passed an [independent manual transcription review](reviews/nine-seed38-jones-named-formula-frontier-independent/README.md).
A [Lean evaluation specialization](research/nine-seed38-jones-named-formula-check/README.md),
[independently audited](reviews/nine-seed38-jones-named-formula-terminal-frontier-independent/README.md),
checks the associated symbolic ring evaluation. The human document has not
been machine-bound to the checked expression.
A [45-named-node macro-DAG prototype](research/nine-seed38-jones-compact-macro-prototype/README.md)
has passed an [independent manual recipe audit](reviews/nine-seed38-jones-compact-macro-frontier-independent/README.md).
This counts named nodes, not arithmetic operations; its semantics and JSON
serialization are not yet proved equal to the checked Lean expression.
A [source-only typed macro evaluator and quoted recipe draft](research/nine-seed38-jones-compact-lean-draft/README.md)
defines open well-scopedness and semantic targets; it does not prove them.
An [independent source comparison](reviews/nine-seed38-jones-compact-lean-draft-frontier-independent/README.md)
matches the 45 generated Lean node trees to the JSON, but is not a verified
parser, serializer or semantic equality proof.
A [macro-language-only Lean attempt](research/nine-seed38-jones-compact-language-check/README.md),
[independently audited](reviews/nine-seed38-jones-compact-language-failure-frontier-independent/README.md),
failed to parse the reserved binder name `prefix` and produced no object; it
did not test the generated recipe or establish semantic equality.
A [binder-rename retry](research/nine-seed38-jones-compact-language-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-compact-language-retry01-terminal-frontier-independent/README.md),
then compiled the language and evaluator definitions. It did not compile the
generated recipe or prove well-scopedness, evaluation equality or JSON binding.
A [generated-recipe elaboration client](research/nine-seed38-jones-compact-recipe-check/README.md),
[independently audited](reviews/nine-seed38-jones-compact-recipe-terminal-frontier-independent/README.md),
subsequently compiled the 45-node data and two proposition definitions. Those
propositions are not proved, and the JSON translator remains unverified.
A [scope-proof attempt](research/nine-seed38-jones-compact-scoped-check/README.md),
[independently audited](reviews/nine-seed38-jones-compact-scoped-failure-frontier-independent/README.md),
failed because Lean could not synthesize a `Decidable` instance for the
named target. Its `sorryAx` report is from the failed declaration;
no scopedness proof or semantic equality was produced.
A [target-unfolding retry](research/nine-seed38-jones-compact-scoped-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-compact-scoped-retry01-terminal-frontier-independent/README.md),
then proved the Lean recipe's Boolean scope property without axioms. This is
not a semantic equality or verified JSON binding.
[Generic macro evaluation cuts](research/nine-seed38-jones-compact-semantics-cut-check/README.md),
[independently audited](reviews/nine-seed38-jones-compact-semantics-cut-terminal-frontier-independent/README.md),
now check earlier/last DAG-node lookups and the symbolic range/star sum
evaluation rules. They do not yet prove the concrete recipe's meaning.
A [first concrete node attempt](research/nine-seed38-jones-compact-first-node-check/README.md),
[independently audited](reviews/nine-seed38-jones-compact-first-node-failure-frontier-independent/README.md),
hit the sampled 4-GiB session-RSS stop with an empty compile log; it produced
no theorem. The precise cause of the memory use remains unknown.
A [named-prefix build](research/nine-seed38-jones-named-prefix-check/README.md),
[independently audited](reviews/nine-seed38-jones-named-prefix-terminal-frontier-independent/README.md),
then checked that the original Lean recipe equals the factored `d45` and
proved the value of the short `d1` prefix. A [preservation client](research/nine-seed38-jones-first-preservation-check/README.md),
[independently audited](reviews/nine-seed38-jones-first-preservation-terminal-frontier-independent/README.md),
then checks the first entry of the complete recipe. Full recipe semantic
equality remains open.
A [three-prefix attempt](research/nine-seed38-jones-prefix-group01-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group01-failure-frontier-independent/README.md),
failed on `Fin.last` versus numeral-index rewrites for two entries. The first
declaration had a clean report, but the failed module produced no object or
successful final survey.
A [targeted index retry](research/nine-seed38-jones-prefix-group01-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group01-retry01-terminal-frontier-independent/README.md),
then checked the short-prefix values for `B`, `q` and `N`. Their preservation
to full-recipe entries and the full semantic equality remain separate.
A [second staged prefix group](research/nine-seed38-jones-prefix-group02-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group02-staged-terminal-frontier-independent/README.md),
checks the short-prefix carry and `e`, `ell`, `lambda` identities without
enumerating their symbolic sums. Full-recipe preservation and semantic
equality remain open.
A [third staged prefix group](research/nine-seed38-jones-prefix-group03-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group03-staged-terminal-frontier-independent/README.md),
checks the short-prefix carries and `g`, `theta`, `G` identities while
keeping the earlier sums opaque. Full-recipe semantic equality remains open.
A [fourth prefix group](research/nine-seed38-jones-prefix-group04-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group04-staged-terminal-frontier-independent/README.md),
checks seven short-prefix input and shifted-input values without unfolding
the prior rank expression. Full-recipe semantic equality remains open.
A [fifth preservation client](research/nine-seed38-jones-prefix-group05-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group05-terminal-frontier-independent/README.md),
checks the `q` and `N` values at prefix `d10`; it does not yet identify the
rank node or complete the recipe semantics.
A [sixth staged preservation client](research/nine-seed38-jones-prefix-group06-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-group06-staged-terminal-frontier-independent/README.md),
carries seven further opaque values to `d10`; the rank-node evaluation and
full recipe semantics remain open.
A [rank-node attempt](research/nine-seed38-jones-prefix-rank-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-rank-terminal-frontier-independent/README.md),
failed on the raw evaluator `rfl`; its second stage did not run and the
failed declaration's `sorryAx` is not proof evidence.
A [structural-evaluator retry](research/nine-seed38-jones-prefix-rank-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-rank-retry01-terminal-frontier-independent/README.md),
then checked the symbolic `d11` rank expression and its prefix carry
substitutions. Its identification with `rankCode` and full recipe semantics
remain separate.
A [generic rank-code link](research/nine-seed38-jones-rankcode-link-check/README.md),
[independently audited](reviews/nine-seed38-jones-rankcode-link-terminal-frontier-independent/README.md),
checks the `rankRaw`/`rankCode` identity after the explicit `B=b^5`
substitution. The actual-prefix substitution and full semantics remain
separate.
A [prefix power client](research/nine-seed38-jones-prefix-b-power-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-b-power-terminal-frontier-independent/README.md),
checks `B=b^5` at the actual `d10` prefix. Its composition with the rank
identity and the full recipe semantics remain separate.
A [rank composition attempt](research/nine-seed38-jones-prefix-rank-composition-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-rank-composition-terminal-frontier-independent/README.md),
failed on a `Fin` zero-index presentation mismatch after the substantive
rewrites. It produced no object; the failed declaration's `sorryAx` is not
proof evidence.
A [zero-index retry](research/nine-seed38-jones-prefix-rank-composition-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-rank-composition-retry01-terminal-frontier-independent/README.md),
then identifies `d11` with `rankCode` applied to symbolic `d10` entries.
Replacing those entries by their concrete symbolic values and full recipe
semantics remain separate.
A [symbolic-value client](research/nine-seed38-jones-prefix-rank-symbolic-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-rank-symbolic-terminal-frontier-independent/README.md),
then substitutes the checked short-prefix values into that `d11` rank
identity, retaining the large sums symbolically. Full-recipe semantic equality
remains open.
A [live-entry carry build](research/nine-seed38-jones-live18-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-live18-staged-terminal-frontier-independent/README.md),
checks eleven prior values preserved through `d18`; the twelfth live input is
already the last node there. These are carry equalities only.
A [dependent-node client](research/nine-seed38-jones-dependent01-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent01-staged-terminal-frontier-independent/README.md),
checks the short-prefix `U` and `Y` equations using the `d18` live values.
Later nodes and full recipe semantics remain separate.
A [second dependent-node build](research/nine-seed38-jones-dependent02-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent02-staged-terminal-frontier-independent/README.md),
checks the short-prefix `M`, `P`, and `K` equations and their required carries.
Later nodes and full recipe semantics remain separate.
A [third dependent-node build](research/nine-seed38-jones-dependent03-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent03-staged-terminal-frontier-independent/README.md),
checks the short-prefix `A`, `Bprime`, `W`, and `C` equations and their
required carries. Later nodes and full recipe semantics remain separate.
A [fourth dependent-node build](research/nine-seed38-jones-dependent04-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent04-staged-terminal-frontier-independent/README.md),
checks the short-prefix `J`, `Q`, and `D` equations and their required carries.
Later nodes and full recipe semantics remain separate.
A [fifth dependent-node build](research/nine-seed38-jones-dependent05-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent05-staged-terminal-frontier-independent/README.md),
checks the short-prefix `E` and `F` equations and their required carries. Later
nodes and full recipe semantics remain separate.
A [sixth dependent-node build](research/nine-seed38-jones-dependent06-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent06-staged-terminal-frontier-independent/README.md),
checks the short-prefix `Gprime` and `H` equations and their required carries.
Later nodes and full recipe semantics remain separate.
A [seventh dependent-node build](research/nine-seed38-jones-dependent07-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent07-staged-terminal-frontier-independent/README.md),
checks the short-prefix `I`, `A0`, `A1`, `V0`, and `V1` equations and their
required carries. Later nodes and full recipe semantics remain separate.
The [final local-node build](research/nine-seed38-jones-dependent08-staged-check/README.md),
[independently audited](reviews/nine-seed38-jones-dependent08-staged-terminal-frontier-independent/README.md),
checks the immediate-prefix equations for nodes `d40` through `d45`. Carrying
their dependencies and composing the full-recipe semantic equality remain
separate, as does binding the human-readable text to Lean.
A [live-carry inventory](research/nine-seed38-jones-live-carry-inventory/README.md),
[independently audited](reviews/nine-seed38-jones-live-carry-inventory-frontier-independent/README.md),
counts 89 distinct named consumer edges and 403 single-snoc steps for a fresh
per-entry carry strategy. These are external planning counts, not a Lean proof,
minimality result or arithmetic operation count; existing carry lemmas may
reduce the work.
A [typed prefix-embedding client](research/nine-seed38-jones-prefix-embedding-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-embedding-terminal-frontier-independent/README.md),
checks generic lookup preservation along a snoc path and a two-snoc example.
A [recipe-specific client](research/nine-seed38-jones-prefix-path18-20-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-path18-20-terminal-frontier-independent/README.md),
checks the path from `d18` to `d20` and preservation of every `d18` lookup.
A [longer path client](research/nine-seed38-jones-prefix-path18-27-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-path18-27-terminal-frontier-independent/README.md),
extends that preservation to `d27`. A [further path client](research/nine-seed38-jones-prefix-path18-34-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-path18-34-terminal-frontier-independent/README.md),
extends it to `d34`. Its first no-Lean preflight failed because it selected the
output object as provider; the corrected provider survey passed review. Further
paths and full semantic composition remain separate. A [next path client](research/nine-seed38-jones-prefix-path18-41-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-path18-41-terminal-frontier-independent/README.md),
extends this lookup preservation to `d41`; it does not establish the full
recipe equality. The [final path client](research/nine-seed38-jones-prefix-path18-45-check/README.md),
[independently audited](reviews/nine-seed38-jones-prefix-path18-45-terminal-frontier-independent/README.md),
extends preservation to `d45` and the checked recipe for every `d18` entry.
Later-born values and full semantic composition remain separate.
A [later checkpoint client](research/nine-seed38-jones-checkpoint27-34-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint27-34-terminal-frontier-independent/README.md),
checks the `d27` to `d34` path, preservation of every `d27` lookup and one
concrete `phi` substitution. Further substitutions and full semantics remain
separate. A [subsequent checkpoint client](research/nine-seed38-jones-checkpoint34-41-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint34-41-terminal-frontier-independent/README.md),
checks the `d34` to `d41` path, every `d34` lookup and the symbolic `N` value
at `d41`. A [final checkpoint client](research/nine-seed38-jones-checkpoint41-45-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint41-45-terminal-frontier-independent/README.md),
checks `d41` to `d45` and recipe lookup preservation, plus symbolic `g` and `G`
values at `d41`. Full semantic composition remains separate.
A [U/Y checkpoint client](research/nine-seed38-jones-checkpoint20-27-uy-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint20-27-uy-terminal-frontier-independent/README.md),
checks symbolic `U` and `Y` values at `d27` using a shared `d20` to `d27`
path. An [M checkpoint client](research/nine-seed38-jones-checkpoint21-27-m-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint21-27-m-terminal-frontier-independent/README.md),
then checks `M` at `d27` as the opaque `d11` rank times symbolic `Y`. Further
dependency-ordered substitutions remain separate. An [A checkpoint client](research/nine-seed38-jones-checkpoint24-27-a-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint24-27-a-terminal-frontier-independent/README.md),
checks the symbolic `A` value at `d27` using `M` and `U` while retaining the
rank opaquely. A [J checkpoint client](research/nine-seed38-jones-checkpoint28-41-j-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint28-41-j-terminal-frontier-independent/README.md),
checks symbolic `J` at `d28` and `d41` with the rank opaque. Full semantic
composition remains separate. A [C checkpoint client](research/nine-seed38-jones-checkpoint26-27-c-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint26-27-c-terminal-frontier-independent/README.md),
checks symbolic `Bprime`, `W` and `C` using the earlier values, keeping rank
and sums opaque. A [Q checkpoint client](research/nine-seed38-jones-checkpoint29-41-q-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint29-41-q-terminal-frontier-independent/README.md),
checks symbolic `Q` at `d29` and `d41` while keeping rank opaque. Full semantic
composition remains separate. A [D checkpoint client](research/nine-seed38-jones-checkpoint30-41-d-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint30-41-d-terminal-frontier-independent/README.md),
checks symbolic `D` at `d30` and `d41` with rank opaque. Full semantic
composition remains separate. An [E checkpoint attempt](research/nine-seed38-jones-checkpoint31-41-e-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint31-41-e-failure-frontier-independent/README.md),
failed on an unqualified `prefix_i` name and an unsolved goal; it produced no
object, did not run its second stage or final postflight, and its `sorryAx`
reports are not proof evidence. A [qualification-only retry](research/nine-seed38-jones-checkpoint31-41-e-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint31-41-e-retry01-terminal-frontier-independent/README.md),
then checks symbolic `E` at `d31` and `d41`, keeping rank opaque. Full semantic
composition remains separate. An [F checkpoint client](research/nine-seed38-jones-checkpoint32-41-f-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint32-41-f-terminal-frontier-independent/README.md),
checks symbolic `F` at `d32` and `d41` with rank opaque. Full semantic
composition remains separate. A [Gprime checkpoint client](research/nine-seed38-jones-checkpoint33-41-gprime-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint33-41-gprime-terminal-frontier-independent/README.md),
checks symbolic `Gprime` at `d33` and `d41` with rank opaque. Full semantic
composition remains separate. An [H checkpoint client](research/nine-seed38-jones-checkpoint34-41-h-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint34-41-h-terminal-frontier-independent/README.md),
checks symbolic `H` at `d34` and `d41` with rank opaque. Full semantic
composition remains separate. An [I checkpoint client](research/nine-seed38-jones-checkpoint35-41-i-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint35-41-i-terminal-frontier-independent/README.md),
checks symbolic `I` at `d35` and `d41` with rank opaque. Full semantic
composition remains separate. A [P/K checkpoint client](research/nine-seed38-jones-checkpoint22-23-pk-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint22-23-pk-terminal-frontier-independent/README.md),
checks symbolic local `P` and `K` with rank opaque. Further substitutions and
full semantic composition remain separate. An [A0 checkpoint client](research/nine-seed38-jones-checkpoint36-41-a0-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint36-41-a0-terminal-frontier-independent/README.md),
checks symbolic `A0` at `d36` and `d41` with rank opaque. Full semantic
composition remains separate. An [A1 checkpoint client](research/nine-seed38-jones-checkpoint37-41-a1-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint37-41-a1-terminal-frontier-independent/README.md),
checks symbolic `A1` at `d37` and `d41` with rank opaque. Its independent
prelaunch provider replay was interrupted; the passing preflight was
author-observed. Full semantic composition remains separate.
A [V0/V1 checkpoint client](research/nine-seed38-jones-checkpoint38-39-v-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint38-39-v-terminal-frontier-independent/README.md),
checks both symbolic values with rank opaque. The interrupted A1 independent
preflight and the earlier uncaptured outer exit remain inherited limitations;
full semantic composition remains separate.
A [Bd/Cd checkpoint client](research/nine-seed38-jones-checkpoint40-41-bdcd-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint40-41-bdcd-terminal-frontier-independent/README.md),
checks the two symbolic values at `d41`, retaining the inherited A1
interrupted-preflight and earlier outer-exit caveats. Full semantic composition
remains separate. A [Dm checkpoint client](research/nine-seed38-jones-checkpoint42-dm-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint42-dm-terminal-frontier-independent/README.md),
checks symbolic `Dm` at `d42` under the same inherited caveats; final semantic
composition remains separate. A [Kc checkpoint client](research/nine-seed38-jones-checkpoint43-kc-check/README.md),
[independently audited](reviews/nine-seed38-jones-checkpoint43-kc-terminal-frontier-independent/README.md),
checks symbolic `Kc` at `d43` under those caveats; final semantic composition
remains separate. A [terminal-cut attempt](research/nine-seed38-jones-terminal-cut-check/README.md),
[independently audited](reviews/nine-seed38-jones-terminal-cut-failure-frontier-independent/README.md),
compiled the `T` stage but failed the output stage on a `d44` rewrite mismatch.
Its `sorryAx` reports are not proof evidence; the final postflight did not run.
An [explicit-snoc retry](research/nine-seed38-jones-terminal-cut-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-terminal-cut-retry01-terminal-frontier-independent/README.md),
then checks recipe output in seven unevaluated cuts, retaining inherited A1
and initial-exit caveats. Named-formula and JSON equality remain separate.
A [RingVars/Bd binding attempt](research/nine-seed38-jones-vars-bd-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-bd-failure-frontier-independent/README.md),
failed when `rfl` did not close the expanded Bd/RingVars equality; no object or
final postflight was produced, and its `sorryAx` report is not proof evidence.
A [targeted retry](research/nine-seed38-jones-vars-bd-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-vars-bd-retry01-failure-frontier-independent/README.md),
still failed with casted integer versus ring-one expressions. It produced no
object or final postflight; its `sorryAx` report is not proof evidence. A
[cast-one retry](research/nine-seed38-jones-vars-bd-retry02/README.md),
[independently audited](reviews/nine-seed38-jones-vars-bd-retry02-terminal-frontier-independent/README.md),
checks the symbolic Bd/dvsr binding with rank opaque and inherited A1 and
initial-exit caveats. A [Cd binding client](research/nine-seed38-jones-vars-cd-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-cd-terminal-frontier-independent/README.md),
checks symbolic Cd/dvnd under the same caveats; the named-formula equality
remains separate. A [radicand binding client](research/nine-seed38-jones-vars-rad-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-rad-terminal-frontier-independent/README.md),
checks the A0/A1-to-RingVars radicand bindings under the same caveats; the
named-formula equality remains separate. A [weight binding client](research/nine-seed38-jones-vars-wt-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-wt-terminal-frontier-independent/README.md),
checks V0/V1 against the RingVars weights under those caveats; the final
named-formula equality remains separate. A [margin and Kc binding client](research/nine-seed38-jones-vars-kc-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-kc-terminal-frontier-independent/README.md),
checks Dm against the RingVars margin and Kc against `dvsr*(2*marg-1)`;
the rank remains opaque, and the inherited A1 and initial-exit caveats apply.
A [recipe-output composition](research/nine-seed38-jones-vars-output-check/README.md),
[independently audited](reviews/nine-seed38-jones-vars-output-terminal-frontier-independent/README.md),
checks equality with `RefinedPair.value` of the symbolic RingVars under those
same caveats. Matching the opaque rank to the named evaluator and linking the
JSON remain separate. A [named-evaluator equality attempt](research/nine-seed38-jones-named-equality-check/README.md),
[independently audited](reviews/nine-seed38-jones-named-equality-failure-frontier-independent/README.md),
failed on an unsolved tuple equality involving concrete `Fin.cons` indices
and exponent additions. Its error-containing `sorryAx` report is not proof
evidence; the final equality stage and postflight did not run. A
[finite-index retry](research/nine-seed38-jones-named-equality-retry01/README.md),
[independently audited](reviews/nine-seed38-jones-named-equality-retry01-failure-frontier-independent/README.md),
failed earlier on dependent-codomain inference for its first `Fin.cons`
helper; neither the tuple theorem nor the final equality was established. A
[constant-family retry](research/nine-seed38-jones-named-equality-retry02/README.md),
[independently audited](reviews/nine-seed38-jones-named-equality-retry02-failure-frontier-independent/README.md),
elaborated the helpers but still left the tuple equality unsolved; the final
equality and postflight did not run. A [definitional-normalization retry](research/nine-seed38-jones-named-equality-retry03/README.md),
[independently audited](reviews/nine-seed38-jones-named-equality-retry03-terminal-frontier-independent/README.md),
then checks equality of the Lean compact recipe and named expression
evaluation over commutative rings and `Fin 9` valuations. One
`unnecessarySeqFocus` warning and the inherited provider caveats remain; this
does not bind serialized JSON or human-readable text to Lean.
An [independently reviewed composition plan](research/nine-seed38-jones-semantic-composition-plan/README.md)
describes checkpoint paths and substitution in dependency order; it is a plan,
not a Lean proof or evidence that the complete composition fits the resource
limits.

The lower-degree P13 and P14 expressions have a [captured-provider replay](research/p72-p13-p14-captured-endpoint-replay/README.md),
[independently audited](reviews/p72-p13-p14-captured-endpoint-independent/README.md),
of their positive-model bridges and native, standard and equality-only iPRA
mapped-refutation endpoints. Their externally compared graphs have 13 and 14
positive variables and use 98 and 101 operations, respectively, counting six
derived fixed integers as precomputed leaves. An external [fixed-byte degree
certificate](research/p72-fixed-byte-degree-certificate/README.md), [independently
audited](reviews/p72-fixed-byte-degree-independent/README.md), establishes
exact degrees 28 and 24 using exact residual bounds and modular lower witnesses.
The replay does not parse the graph/files in Lean. The [declared compact-port
paths](research/p72-compact-port-path-restore/README.md) have been restored from
hash-matched source44 payloads. A [translated-consistency client](research/p72-p13-p14-translated-captured/README.md),
[independently reviewed](reviews/p72-p13-p14-translated-captured-independent/README.md),
checks both mapped Gödel–Gentzen formulations on that same provider. It is a
captured provider, not a fresh current-base closure.
A subsequent [681-module current-base source extension](research/p72-current-base-extension-build-attempt02/README.md),
[independently audited](reviews/p72-current-base-extension-attempt02-independent/README.md),
completed with actual outer exit 0 and checked both P13 and P14 native,
standard and equality-only mapped-refutation endpoints. Its existing current14
base and package-transitive/dynamic ancestry retain their stated limits; the
fixed-byte graph and degree checks are separate. A [fresh-provider translated
client](research/p72-p13-p14-translated-fresh/README.md), [independently
audited](reviews/p72-p13-p14-translated-fresh-terminal-independent/README.md),
also checks both mapped Gödel–Gentzen consistency equivalences on this source
extension. A [further Lean client](research/p72-byte-recipe-endpoints-fresh/README.md),
[independently audited](reviews/p72-byte-recipe-endpoints-fresh-terminal-independent/README.md),
states both equivalences at the four decoded symbolic byte recipes. Comparing
those recipes with compressed file contents remains an external check.
A [source-declared closure survey](research/p72-current-base-source-survey/README.md)
identifies 681 additional project modules over the current14 base. A separate
[combined external-import probe](research/p72-current-base-external-import-probe/README.md),
[independently reviewed](reviews/p72-current-base-external-import-independent/README.md),
checks the three additional external imports alongside the current endpoint;
it does not build those 681 project modules or establish their compatibility.

The [14-variable, 67-operation, degree-106 candidate](research/fourteen-normalized-product106/README.md)
has a focused [historical-provider check](research/normalized106-historical-endpoint-client/README.md)
of its all-model same-zero bridge and standard-iPRA derivability, together
with an independently reviewed [67-row source/graph comparison](research/normalized106-graph-syntax-binding/README.md).
The focused endpoint inherits historical package and transitive ancestry;
the numerical port-to-syntax binding and degree certificate remain separate
finite checks, and this is not a fresh current-base rebuild. The original
finite degree auditor rejects the later refactored Lean sources; an
[independently reproduced historical-input replay](research/normalized106-historical-finite-replay/README.md)
recovers its 67-operation/degree-106 certificate, without claiming a current-
source audit. A [16-module current-base source preflight](research/normalized106-current14-sixteen-source-preflight/README.md)
identifies a smaller route to rebuild the model bridge; a narrowly scoped
[combined-import probe](research/normalized106-direct-import-probe-a/README.md)
loaded the current endpoint with the five newly declared external modules. A
subsequent [current14-base extension](research/normalized106-fresh-base-model-build/README.md)
compiled all 16 modules and checked a same-zero bridge and standard-iPRA
derivability theorem for the 67/106 syntax. Its [independent audit](reviews/normalized106-fresh-base-model-independent/README.md)
checks the recorded direct inputs, outputs and process exits; external
package-transitive and dynamic ancestry remain inherited. The expression's
graph, degree and materialized-port correspondence are separate checks. A
[translated-consistency client](research/normalized106-fresh-base-translated/README.md)
also checks the equivalence with Foundation's mapped Gödel–Gentzen consistency
sentence on that same base.

The [71-operation/degree-80 and 72-operation/degree-68 integer sphere forms](research/fourteen-nonzero-spheres/README.md)
now have [current-base Lean clients](research/current2011-spheres-fresh-base/README.md)
proving same-valuation zero equivalences in all IΣ₁ models and standard-iPRA
derivability for each no-zero sentence. An [independent audit](reviews/current2011-spheres-fresh-base-independent/README.md)
checks both complete graph-to-source comparisons and establishes the exact
degrees for the recorded fixed bytes by upper bounds and modular univariate
lower bounds. The graph and degree checks are external; the coefficient bytes
are not yet fully bound to the Lean ports, and provider transitive and dynamic
ancestry remains inherited. A [separate client](research/current2011-spheres-fresh-translated/README.md)
checks both standard-iPRA equivalences with Foundation's mapped Gödel–Gentzen
consistency sentence; its [independent audit](reviews/current2011-spheres-fresh-translated-independent/README.md)
checks the recorded source and provider inputs.
A [71-operation, degree-60 sphere equation](research/current2011-ordinary71-60-candidate/README.md)
has a separately [audited graph and exact fixed-byte degree](reviews/current2011-ordinary71-60-graph-independent/README.md).
Its [generic ring theorem](research/current2011-ordinary71-60-generic/README.md),
[independently reviewed](reviews/current2011-ordinary71-60-generic-independent/README.md),
proves zero equivalence to the 67/94 value at the same positive coordinates
under the stated discrete-order and Pell facts. A [literal evaluator](research/current2011-ordinary71-60-literal/README.md)
and [all-model join](research/current2011-ordinary71-60-model-join/README.md)
connect this to the 67/94 syntax, and a [Lean endpoint](research/current2011-ordinary71-60-ipra/README.md),
[independently audited](reviews/current2011-ordinary71-60-ipra-independent/README.md),
checks standard-iPRA derivability for both the mapped refutation negation and
mapped Gödel–Gentzen consistency. The degree and graph-to-file correspondence
remain external checks, and package-transitive ancestry remains inherited.
A [72-operation, degree-46 shear candidate](research/current2011-sheared72-46-candidate/README.md)
replaces the 71/60 auxiliary coordinate by `V+y`; its [independent graph audit](reviews/current2011-sheared72-46-independent/README.md)
checks the exact ring identity and fixed-byte degree. The substitution does
not automatically preserve strictly positive coordinates, and the all-model
zero bridge and iPRA endpoint remain open. It is not yet an established
consistency equation.
An [uncompiled proof draft](research/current2011-sheared72-46-proof-draft/README.md),
[statically reviewed](reviews/current2011-sheared72-46-proof-draft-independent/README.md),
isolates the needed ordinary-Pell residue and conditional order lemmas; it
does not derive their hypotheses from zeros or construct the model bridge.
A [70-operation, degree-84 equation](research/current2011-ordinary70-84-candidate/README.md)
has an independently checked [graph and fixed-byte degree](reviews/current2011-ordinary70-84-graph-independent/README.md).
Its [generic ring proof](research/current2011-ordinary70-84-generic/README.md),
[independently audited](reviews/current2011-ordinary70-84-generic-independent/README.md),
establishes the same positive-coordinate zeros as 67/94 under its stated
ordered-ring facts. The [literal evaluator](research/current2011-ordinary70-84-literal/README.md)
and [model join](research/current2011-ordinary70-84-model-join/README.md) carry
this equality of zero predicates into every IΣ₁ model. A [Lean iPRA endpoint](research/current2011-ordinary70-84-ipra/README.md),
[independently audited](reviews/current2011-ordinary70-84-ipra-independent/README.md),
checks both mapped-refutation and mapped Gödel–Gentzen consistency forms;
the graph degree and file correspondence remain external checks.
A [69-operation degree-84 graph](research/current2011-ordinary69-84-candidate/README.md)
uses `x(x−2) = (x−1)²−1` to compute exactly the same polynomial as the
70/84 form with one fewer operation. Its [independent audit](reviews/current2011-ordinary69-84-candidate-independent/README.md)
checks the full graph, fixed-byte degree and ring identity. A [Lean literal
client](research/current2011-ordinary69-84-literal/README.md) checks its
commutative-ring evaluation and exact value identity with 70/84; an [iPRA
endpoint](research/current2011-ordinary69-84-ipra/README.md), [independently
reviewed](reviews/current2011-ordinary69-84-ipra-independent/README.md), checks
both mapped-refutation and mapped Gödel–Gentzen consistency formulations.
The graph/file comparison and degree remain external checks.
A proposed one-gate reduction of the 71/80 sphere leaves an extra `W = -1`
case. A [transport-only obstruction](research/sphere70-negative-transport-obstruction/README.md),
[independently reviewed](reviews/sphere70-negative-transport-independent/README.md),
shows that positive transport inputs alone do not rule this out. It neither
constructs a full graph zero nor disproves fixed-port existential equivalence.
A [separate bounded screen](research/sphere-factor-partition-screen/README.md)
checks all 52 partitions in a specified unshared five-factor square-sum family;
an [independent audit](reviews/sphere-factor-partition-screen-independent/README.md)
reproduces its operation counts and exact specialized degrees. None of that
family's screened profiles improves the established operation–degree tradeoffs;
the screen neither proves zero equivalences nor a global circuit lower bound.
A [current-port 67-operation/degree-94 equation](research/current2011-ordinary67-94-candidate/README.md)
improves the 67/106 tradeoff. Its [independent audit](reviews/current2011-ordinary67-94-candidate-independent/README.md)
checks the graph, exact fixed-byte degree and conditional forward algebra.
A [current-base Lean endpoint](research/current2011-ordinary94-fresh-endpoint/README.md),
[independently audited](reviews/current2011-ordinary94-fresh-endpoint-independent/README.md),
establishes the existential no-zero bridge and standard-iPRA equivalence.
The reverse direction passes through machine soundness and may change witnesses;
it is not a same-valuation equivalence. Fixed-byte degree and graph-to-source
correspondence are external checks, and provider transitive ancestry remains
inherited. A [translated-consistency client](research/current2011-ordinary94-fresh-translated/README.md),
[independently reviewed](reviews/current2011-ordinary94-fresh-translated-independent/README.md),
also checks the standard-iPRA equivalence with Foundation's mapped Gödel–Gentzen
consistency sentence on that base.

For the 13-variable 70/140 and 71/128 forms, a [current-port graph comparison](research/thirteen-current2011-forms-frontier/README.md)
and [independent audit](reviews/thirteen-current2011-forms-frontier-independent/README.md)
match the complete graphs with the historically checked Lean source and verify
exact degrees for the recorded coefficient bytes. The recorded historical
endpoint provider is currently incomplete, so its audit could not be replayed;
the new graph comparison is not itself a fresh Lean endpoint or a file theorem.
A [fresh-base build attempt](research/thirteen-current2011-fresh-model/REVIEW-MAP.md)
compiled seven predecessors before the adapted carrier hit its memory cap.
Its import-only, split-core, prelude and selected helper checks are recorded
with [independent](reviews/thirteen-current2011-split-helpers-independent/README.md)
[audits](reviews/thirteen-current2011-build-diagnostics-independent/README.md).
An unchanged-statement [4-GB retry](research/thirteen-current2011-complete-4g-retry/README.md),
[independently audited](reviews/thirteen-current2011-completion-4g-independent/README.md),
subsequently checked the 13/69 completion and native/standard bridge; its
resource monitoring is sampled and that run did not print a separate axiom
report. The adapted [13/70 and 13/71 Forms module](research/thirteen-current2011-forms-4g/README.md)
now checks on that provider, and its [independently reviewed](reviews/thirteen-current2011-final-checks-4g-independent/README.md)
[axiom-report client](research/thirteen-current2011-final-checks-4g/README.md)
checks the two standard-iPRA mapped-refutation equivalences. Their graph and
exact degree assertions remain external, as do file-content comparisons. A
[translated-consistency client](research/thirteen-current2011-translated-4g/README.md),
[independently reviewed](reviews/thirteen-current2011-translated-4g-independent/README.md),
also checks both mapped Gödel–Gentzen consistency formulations.
The [13-variable 69-operation form](research/thirteen-current2011-69-174/README.md)
has exact degree 174 for the recorded coefficient bytes by a separate
[independent graph audit](reviews/thirteen-current2011-69-174-independent/README.md).
Its [fresh-base Lean client](research/thirteen-current2011-69-endpoints-4g/README.md),
[independently reviewed](reviews/thirteen-current2011-69-endpoints-4g-independent/README.md),
checks both standard-iPRA mapped-refutation and mapped Gödel–Gentzen endpoints.
An [external syntax comparison](research/current2011-ordinary67-94-syntax-binding/README.md),
[independently checked](reviews/current2011-ordinary67-94-syntax-binding-independent/README.md),
matches the entire candidate graph to the existing `Carrier94Syntax` source.
A [source-closure survey](research/current2011-ordinary94-source-closure-survey/README.md)
identified six additional modules for the current-base existential no-zero
bridge; the [six-module build](research/current2011-ordinary94-six-module-build/README.md)
and its [independent review](reviews/current2011-ordinary94-six-module-build-independent/README.md)
record the compiled sources, including the extraction source variant.
A [checked partial Pell obstruction](research/ordinary67-relaxed-same-f-obstruction/README.md),
[independently reviewed](reviews/ordinary67-relaxed-same-f-obstruction-independent/README.md),
shows the relaxed divisibility hypotheses alone do not justify restoring the
old multiplier while keeping `f` and `c` fixed. It does not rule out a
different witness. The existing `ArithmeticPellAuxiliarySeed.auxiliary_seed`
constructs a replacement strong and auxiliary seed under its stated index and
phase hypotheses. The checked endpoint instead uses the existing index recovery
and machine-soundness development for its existential reverse direction.
A separately reviewed [66-operation rational evaluator](research/normalized106-rational66/README.md)
computes the same degree-106 polynomial using one nonintegral fixed leaf;
its operation count does not include construction or storage of fixed leaves,
and the integer-leaf graph remains at 67 operations. Its [Lean full-output
binding](research/normalized106-rational66-lean/README.md) checks equality
to the 67/106 syntax over commutative rings under the two fixed-leaf
identities, on the historical provider.
An [actual-port specialization](research/normalized106-rational66-actual/README.md)
proves that the rational evaluator and integer syntax have the same positive
zeros at the same valuation. A [combined client](research/normalized106-rational66-pair/README.md)
checks this external equivalence alongside the existing integer-syntax iPRA
derivability theorem, and a [same-provider replay](research/normalized106-rational66-pair-replay/README.md)
matches its object and log. These are separate conjuncts: they do not express
the rational evaluator as an iPRA formula or supply a 66-operation integer
equation. Their historical package and transitive ancestry remains inherited;
the materialized numerical coefficient bytes are not formally identified with
the Lean ports by this result.

A different [66-operation integer-leaf candidate](research/current2011-unscaled66/README.md)
has 14 positive variables and exact degree 138 at the recorded current2011
ports. Its complete polynomial times `Delta` equals the maintained 65/150
polynomial. An [independent exact audit](reviews/current2011-unscaled66-independent/README.md)
checks this identity, the gate count and degree, including a nonzero leading
coefficient on a univariate substitution; `Delta` is positive on the intended
domain. This trades one extra operation for degree 138. A [Lean client](research/current2011-unscaled66-model/README.md)
checks the literal syntax, the factor identity, the all-model same-zero bridge
and standard-iPRA derivability on a historical provider. Its [independent
review](reviews/current2011-unscaled66-model-independent/README.md) checks all
66 graph rows and the recorded direct inputs; historical package-transitive
and dynamic ancestry remain inherited. A subsequent [current14-base client](research/current2011-unscaled66-fresh-base/README.md)
checks the same literal graph, model bridge and iPRA theorem using the new
source-built 106 extension; its [independent audit](reviews/current2011-unscaled66-fresh-base-independent/README.md)
checks all graph rows and the recorded direct inputs. The degree audit is external, and
recorded coefficient bytes have not been formally identified with the Lean
ports.
For the first port β, a [Lean decoding theorem](research/current2011-beta-byte-binding/README.md)
identifies an explicit big-endian byte recipe with the current2011 port; an
[independent audit](reviews/current2011-beta-byte-binding-independent/README.md)
also compares that recipe with both recorded compressed payloads externally.
For MC, a separate [six-run digit recipe theorem](research/current2011-mc-byte-binding/README.md)
identifies its canonical base-256 decoding with the third Lean port; an
[independent audit](reviews/current2011-mc-byte-binding-independent/README.md)
reconstructs the value and compares both retained payloads externally. Lean
does not read those files. For K, an explicit [physical-order selector recipe](research/current2011-kernel-byte-recipe/README.md)
is proved in Lean to decode to port 1, and an [independent audit](reviews/current2011-kernel-byte-recipe-independent/README.md)
reconstructs and compares the recorded bytes externally. Thus all four ports
have symbolic Lean byte-decoding theorems plus separate external payload
comparisons; none is a Lean theorem about gzip or filesystem contents. The
four decoders have also been joined in two [checked pairs](research/current2011-four-port-byte-pairs/README.md).
A [fully parametric assembly lemma](research/current2011-four-port-byte-generic/README.md)
and a [concrete four-port tuple theorem](research/current2011-four-port-byte-tuple/README.md)
now check in Lean; an [independent audit](reviews/current2011-four-port-tuple-success-independent/README.md)
verifies the recorded source, predecessor objects and successful exit. Three
earlier tuple attempts failed at the memory cap and remain recorded.
For shifted MF, [partial diagnostics](research/current2011-mf-byte-binding/README.md)
check the unshifted digit and beta identities in Lean and compare the once-
shifted recipe with both payloads externally. The [independent review](reviews/current2011-mf-partial-binding-independent/README.md)
confirms the remaining shifted-port composition did not pass within the
recorded memory limit. A later [split decoder](research/current2011-mf-decoder-explicit-term/README.md),
[independently audited](reviews/current2011-mf-decoder-independent/README.md),
checks the once-shifted symbolic byte-list decoding to port 3 in Lean. The
comparison of that recipe with the two compressed files is still external.
On the historical provider, a [translated-consistency client](research/current2011-unscaled66-translated/README.md)
also checks the standard-iPRA equivalence with Foundation's mapped
Gödel–Gentzen consistency sentence, with an [independent audit](reviews/current2011-unscaled66-translated-independent/README.md).
The same formulation has since been checked on the [current14 base](research/current2011-unscaled66-fresh-translated/README.md)
and independently audited [there](reviews/current2011-unscaled66-fresh-translated-independent/README.md).
A [joint current-base client](research/current2011-unscaled66-vs106-fresh/README.md)
checks that the 66/138 and 67/106 shifted expressions have the same zeros
at each valuation in every IΣ₁ model, as well as a separate ring identity
showing their values coincide when the strong norm is one. Its [review](reviews/current2011-unscaled66-vs106-fresh-independent/README.md)
covers the recorded direct inputs and successful run.

For the distinct 12-variable, 95-operation free-J graph, a bounded author
build now checks an [unconditional all-model equivalence](research/ordinary12-ipra-bridge/compact44-symbolic-model-unconditional-iff-prototype/README.md):
in each model of IΣ₁, its fixed symbolic positive-zero predicate is
equivalent to the encoded machine's internal halting predicate. All four
symbolic port projections are discharged, including the single beta shift in
the high port. A [source review](reviews/compact44-symbolic-model-unconditional-iff-source-review/README.md)
checks the final join, with disclosed overlap in authorship and without a
fresh replay or complete ancestry audit.

**In the Lean tree (3 November 2026).** That equivalence's 472-module
closure was [promoted into `Lean/DiophantineConsistency/Compact44/`](reviews/compact44-source-promotion/README.md):

- the copies change only import lines, and each is hash-pinned to its research
  source;
- the closure builds against current sources;
- [`Compact44/IPRAOrdinary12`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary12.lean)
  joins it to the positive-model adapter.

The result is native, standard and equality-only iPRA proofs that the shifted
12-variable graph has no zero iff ZFC is consistent. Each proof reports only
`propext`, `Classical.choice` and `Quot.sound`. This is an author build, not a
paired replay. The binding of the Lean literal to the retained payload bytes
and the PDF stays external, as below.

**Smaller 12-variable graphs in the tree (3 November 2026).** The 94-, 92-,
91-, 90- and 89-operation graphs described below now have native, standard and
equality-only iPRA endpoints in
[`Compact44/IPRAOrdinary12Chain`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary12Chain.lean).
Their exact degrees are 84, 164, 172, 172 and 172.

- Their 87-module research closure was
  [promoted the same way](reviews/ordinary12-chain-source-promotion/README.md).
- All 15 endpoints report only `propext`, `Classical.choice` and `Quot.sound`.

This supersedes the "not yet established" and "not yet compiled" remarks
below for these five graphs. It is still an author build, and the JSON/PDF
binding remains external.

A [12-variable, 94-operation variant](research/ordinary12-sum-of-squares-candidate/README.md)
replaces the final unit-factor product with a sum of three residual squares.
Lean checks same-valuation zero equivalence to the 95-operation expression in
every IΣ₁ model, and a separate [model client](research/ordinary12-sum-squares-model-bridge/README.md)
checks both positive-coordinate and shifted byte-recipe zero iff internal
halt. An external exact-degree check gives 84, versus the parent's stated 70;
94 counts the unshifted positive-coordinate evaluator, not the separate
`x+1` substitutions. The JSON/source and file/PDF correspondence remain
external, and an iPRA derivation for this variant is not yet established.
An [independent source and arithmetic review](reviews/ordinary12-sum-squares-independent-review/README.md)
checks the same-valuation model reduction, the 94-row graph, and the degree
calculation within the stated provider limits; it is not a fresh Lean replay.
[Standalone decimal displays](research/ordinary12-ipra-bridge/compact44-free-j-display-v2/README.md)
and their [independent review](reviews/ordinary12-decimal-displays-v2-independent-review/README.md)
cover the 94- and 95-operation variants. These are external finite checks,
not Lean proofs of PDF or file semantics. A proposed [94-operation iPRA
client](research/ordinary12-sum-squares-ipra-endpoint-draft/README.md) has
not yet been compiled on a coherent provider.
A proposed [92-operation quotient graph](research/ordinary12-qcube92-candidate/README.md)
replaces the old positive witness `Y` by `q³s` and divides the first
residual by `q⁶`. An [independent finite audit](reviews/ordinary12-qcube92-independent/README.md)
checks its graph, polynomial scaling identities and fixed-coefficient exact
degree 164. A bounded author Lean check now proves the [three residual
identities](research/ordinary12-qcube92-candidate/ALGEBRA.md) over arbitrary
commutative rings, with the inherited-provider limits recorded there. An
independently reviewed [source and artifact check](reviews/ordinary12-qcube92-algebra-independent/README.md)
compares all 92 Lean graph rows and the recorded identities. A separate
[model theorem](research/ordinary12-qcube92-candidate/MODEL.md) proves that
the new zero is equivalent to an old zero at the transformed valuation in
every IΣ₁ model, for arbitrary natural ports. A further bounded Lean check
proves [positive-zero existence equivalence](research/ordinary12-qcube92-candidate/EXISTENCE.md)
between the 92- and 95-operation graphs in every IΣ₁ model, for natural ports
with positive β, using the existing `q³ ∣ Y` theorem. An [independent review](reviews/ordinary12-qcube92-existence-independent/README.md)
checks the witness maps, hypotheses and retained provider evidence. A
separately checked [fixed-port halt join](research/ordinary12-qcube92-candidate/HALT.md)
now establishes the symbolic, shifted and closed Lean byte-recipe model
equivalences; its [independent audit](reviews/ordinary12-qcube92-halt-independent/README.md)
checks the selected provider and recorded result. Full inherited ancestry
remains open, as do the 92-operation graph's iPRA endpoint and formal PDF
binding. The [proposed iPRA client](research/ordinary12-qcube92-ipra-endpoint-draft/README.md)
has not yet been compiled. A [standalone decimal display](research/ordinary12-qcube92-decimal-display/README.md)
has external checks of all 92 rows, fixed-coefficient recipes and selector
blocks; these do not constitute a Lean theorem about the PDF.

A proposed [91-operation graph](research/ordinary12-xq91-candidate/README.md)
replaces another positive witness `X` by `q w` and factors two expressions.
The [independent graph and degree audit](reviews/ordinary12-xq91-independent/README.md)
checks all live rows and gives an external exact degree of 172. A bounded
Lean check establishes the [three residual identities](research/ordinary12-xq91-candidate/ALGEBRA.md)
over arbitrary commutative rings. A [fixed-port model halt join](research/ordinary12-xq91-candidate/HALT.md)
now uses the checked symbolic alignment theorem for the converse witness
map and establishes positive, shifted and closed Lean byte-recipe forms in
every IΣ₁ model. It is an author build with the recorded inherited-ancestry
limits, not yet an internal iPRA derivation. An [independent audit](reviews/ordinary12-xq91-halt-independent/README.md)
checks its theorem, fixed-port assumptions and selected union. The [iPRA client](research/ordinary12-xq91-ipra-endpoint-draft/README.md)
remains an unchecked draft. A [standalone decimal display](research/ordinary12-xq91-decimal-display/README.md)
and its [independent review](reviews/ordinary12-xq91-decimal-independent/README.md)
externally check the 91 rows and fixed-coefficient recipes; these are not
Lean theorems about PDF or filesystem semantics.

A [90-operation direct-main graph](research/ordinary12-direct-main-probe/GRAPH.md)
replaces `gamma+w` with a single positive input. Lean now checks its
[positive-zero equivalence](research/ordinary12-direct-main-probe/EQUIVALENCE.md)
to the 91-operation graph under the stated port bounds and its fixed-port
[all-model halt bridge](research/ordinary12-direct-main-probe/HALT.md),
including shifted and closed Lean byte-recipe forms. The graph and exact
degree 172 are externally checked. The [iPRA client](research/ordinary12-direct90-ipra-endpoint-draft/README.md)
passed a guarded [author join](research/ordinary12-direct90-ipra-join/ATTEMPT03.md),
with an [independent receipt audit](reviews/ordinary12-direct90-ipra-join-independent/README.md).
It states no-premise derivability in the standard and equality-only theories,
for both the mapped native refutation negation and the selected translated
consistency sentence. The audit is not a fresh Lean replay; package-transitive,
dynamic and complete historical source-to-object ancestry remain inherited.
The [decimal display](research/ordinary12-direct90-decimal-display/README.md)
has external graph, payload and PDF checks; no Lean PDF semantics is claimed.

An [89-operation absorbed-first-root draft](research/ordinary12-absorb89-probe/README.md)
has an externally checked live gate count and Lean-checked forward algebraic
comparison. Its graph-specific model lemmas obtain both signed first-root
branches, transport divisibility, negative-branch reflection at the first
root, and a positive-branch growth bound conditional on a Pell index at least
3. A [six-stage index chain](research/ordinary12-absorb89-probe/INDEX_CHAIN.md)
now derives an index of at least 13 from an actual graph zero with the stated
port bounds. A [positive-branch theorem](research/ordinary12-absorb89-probe/POSITIVE_BRANCH.md)
uses that index to prove the absorbed witness exceeds `s`; a separate
[model reflection](reviews/ordinary12-absorb89-reflection-independent/README.md)
preserves the full graph output in the negative branch. Their
[existence-equivalence join](research/ordinary12-absorb89-probe/EQUIVALENCE.md)
now proves that the 89- and 90-row graphs have positive zeros in the same
IΣ₁ models under those port bounds. An [independent receipt audit](reviews/ordinary12-absorb89-equivalence-independent/README.md)
checks the theorem scope and selected provider without replaying Lean. A subsequent [fixed-port halt bridge](research/ordinary12-absorb89-probe/HALT.md)
checks the positive, shifted and byte-port forms. A guarded [iPRA join](research/ordinary12-absorb89-ipra-join/README.md)
now proves the standard and equality-only equivalences for the shifted Lean
byte-port graph, and an [independent receipt audit](reviews/ordinary12-absorb89-ipra-join-independent/README.md)
has passed without an independent Lean replay. Package-transitive, dynamic,
and complete historical source-to-object ancestry remain inherited. A
[base-10 decimal display](research/ordinary12-absorb89-decimal-display/README.md)
externally checks the 89 rows, coefficient payloads and exact degree 172;
there is no Lean parser or theorem about the TeX or PDF.

An [88-operation absorbed-root draft](research/ordinary12-absorb88-probe/README.md)
has an externally checked live graph and Lean-checked forward ring identities.
The [first-factor extraction](research/ordinary12-absorb88-probe/FIRST.md)
is now checked in models, including a positive Pell root when beta is positive.
The [signed-root alternatives](research/ordinary12-absorb88-probe/SIGNS.md)
and [positive-branch witness bound](research/ordinary12-absorb88-probe/GAP.md)
are checked conditional on the unresolved transport bound.
Lean also checks [restricted existence equivalence](research/ordinary12-absorb88-probe/RESTRICTED.md):
a positive 89 zero exists exactly when an 88 zero exists that satisfies the
explicit transport bound.
Its reverse argument is open: exact first-factor examples show the needed
transport positivity cannot be derived from that factor alone, including one
under the abstract port bounds. Neither example is a full-graph counterexample.
An external [symmetry argument](reviews/ordinary12-absorb88-transport-obstruction/README.md)
further shows that, if a fixed-port 89 zero exists, there is a full 88 zero
with negative transport. This rules out a universal positivity proof under
that condition, but does not settle existential equivalence.
A [two-norm bound](research/ordinary12-absorb88-main-root-draft/README.md)
now applies to actual positive 88 zeros with positive beta, giving
`eta+zeta >= 8XY^2+4` without a transport-sign assumption; it has a
separate [source review](reviews/absorb88-two-norm-gap-independent/README.md).
A [main-root orientation inequality](research/ordinary12-absorb88-negative-main-orientation-draft/README.md)
is checked under explicit ordered-ring bounds. On the negative-transport
branch, a separate [actual-graph signed-rank bound](research/ordinary12-absorb88-negative-rank-bound-draft/README.md)
now supplies the needed lower-bound form. Their [checked graph composition](research/ordinary12-absorb88-negative-main-graph-draft/README.md)
proves positivity of the expanded signed main expression on that branch.
A [later Lean binding](research/ordinary12-absorb88-main-evaluation-draft/README.md)
identifies it with the evaluated main register and transfers the positivity.
A further [oriented Pell balance](research/ordinary12-absorb88-main-balance-draft/README.md)
selects the positive scaled root on the negative branch, with an independent
[source review](reviews/absorb88-main-balance-independent/README.md). These
results inherit temporary providers. A further [checked signed-rank congruence](research/ordinary12-absorb88-signed-rank-congruence-draft/README.md)
derives `q^4 ∣ (k−R−1)` on the negative branch, in the model difference
ring. A further [first-index binding](research/ordinary12-absorb88-signed-early-index-draft/README.md)
obtains `n≥2` and `q^4 ∣ (2n−R−1)` without identifying `n` with the rank.
An [exact partial-factor example](research/ordinary12-absorb88-normalization-obstruction/README.md)
shows that the first factor, these scalar bounds and the signed congruence
alone do not force `G`-preserving positive transport; its other graph
residuals do not vanish. A [guarded normalization](research/ordinary12-absorb88-guarded-normalization-draft/README.md)
constructs an 89 zero from an 88 zero when explicit decomposition and
positivity witnesses exist. Deriving those witnesses from every relevant
negative-branch zero, the rank window and an unconditional 89 witness remain
open. A [checked necessary-condition theorem](research/ordinary12-absorb88-normalization-guard-obstruction-draft/README.md)
shows that this particular guard requires `F≥q` and `alpha≥1+b²`. An
[external conditional construction](research/ordinary12-absorb88-one-step-conditional-obstruction/README.md)
would produce a full 88 zero violating the guard from a positive 89 zero
with an additional divisibility property; existence of such a zero has not
been established. This does not rule out another transformation or
existence equivalence. No 88-operation halt or iPRA endpoint is claimed.

A more aggressive [86-operation signed experiment](research/ordinary12-absorb86-probe/README.md)
has externally checked liveness and Lean ring identities for the transformed
residuals; an [independent audit](reviews/ordinary12-absorb86-signed-graph-independent/README.md)
checks those selected artifacts without replaying Lean. Its proposed input map can be negative even on positive inputs;
positive-zero equivalence, halt and iPRA remain unproved.

For the separate ten-positive 84- and 85-operation proposals, a
[Pell-doubling prototype](research/ten-positive-ipra-doubling-prototype/README.md)
proves coprimality of abstract doubled radicands in every IΣ₁ model, using
explicit Bézout certificates. A subsequent [product-root theorem](research/ten-positive-ipra-product-root-prototype/README.md)
combines that result with scaled-square extraction to recover positive roots
from the exact abstract cross-multiplied relation. It is not yet bound to
either graph; full root recovery, the machine bridge and an iPRA endpoint
remain open.

The [79-row coordinate probe](research/ten-positive-79-mask-coordinate-probe/README.md)
replaces the third positive unknown by the mask C and has an external all-ring
substitution identity to the 80-row graph. A [Lean ring client](research/ten-positive-79-ring-probe/README.md)
now checks that identity for arbitrary commutative rings and ports, with an
external row comparison. An [independent ring audit](reviews/ten-positive-79-ring-independent/README.md)
checks the row mapping, direct provider and theorem scope without replaying
Lean. Its reverse positive map requires
`F+C<q`, which is not established; it is not a proved smaller consistency
equation or iPRA endpoint. A [guarded model client](research/ten-positive-79-guarded-model-probe/README.md)
now proves 79-zero implies 80-zero when that inequality is supplied explicitly;
the unguarded implication remains open. A [guarded iff](research/ten-positive-79-guarded-model-probe/FORWARD.md)
also constructs the other direction and proves 80 positive-zero existence
equivalent to 79 positive-zero existence *with* that guard, for positive beta.
An [independent guarded audit](reviews/ten-positive-79-guarded-and-bfs-cyclic-independent/README.md)
checks that premise and the separate cyclic-field receipts without replaying Lean.
A [follow-up iff/parity audit](reviews/ten-positive-79-forward-bfs-parities-independent/README.md)
checks both guarded directions and the BFS field-parity receipts; it also does
not replay Lean or eliminate the guard.
A separate [74-row trace probe](research/trace74-mask-coordinate-probe/README.md)
applies the same substitution to the upstream 75-row BFS-kernel chart. Its
[Lean ring identity](research/trace75-mask-coordinate-ring-probe/README.md)
is checked for arbitrary ports, with JSON comparison external. The parent
trace75 now has a [fixed-symbolic-port iPRA proof-existence assembly](research/trace75-bfs-ipra-final-assembly-plan/RUNNER.md)
on its compatible captured provider, with the external payload and inherited
ancestry qualifications described in the [trace75 status](research/ten-positive-ipra/PLAN.md).
An [external degree certificate](research/trace74-degree-check/README.md)
establishes exact degree 402 for its pinned coefficients; an [independent audit](reviews/trace74-ring-coordinate-independent/README.md)
checks that certificate and the row/identity receipts without replaying Lean.
A [guarded trace model iff](research/trace75-mask-coordinate-ring-probe/GUARDED.md)
equates positive 75 and 74 zeros only with **both** respective coordinate
guards explicit (`F+alpha<q` on the old side, `F+C<q` on the new side).
Neither guard is derived within that guarded iff. A later [model theorem](research/trace75-root-probe/TO74.md)
derives the old-chart guard from a positive trace75 zero and obtains its
equivalence with a positive trace74 zero **with the new-chart guard**. The
guard for an arbitrary positive fixed-port trace74 zero remains open, as do
its unguarded iPRA endpoint and formal external-file binding. The newer
[trace74 status](research/trace74-mask-coordinate-probe/README.md) records
the checked guard-free signed-rank, projection and index-window results.
An [independent trace-guard audit](reviews/trace74-guarded-iff-independent/README.md)
checks the original guarded directions and selected provider evidence without replaying Lean.
A [proposed fixed-port coupled-Pell witness](research/trace74-symbolic-coupled-pell-strategy/README.md)
would violate the guard if its explicit external gcd and binding assumptions
hold; the complete zero is not kernel checked. Recent model-level components
connect a [CRT-updated natural tuple to the first Pell inputs](research/trace74-positive-carrier/Trace74CRTPellFactorJoin.md)
and verify a [binary Pell residue evaluator](research/trace74-pell-bitlist-checker/README.md).
The concrete coprimality certificates, CRT modulus and rank binding, full
positive witness, and unguarded equivalence remain open. These Lean checks
inherit prebuilt-provider ancestry.

The later ten-positive 80-operation, degree-750 descendant has an
[80-row Lean syntax and model-root theorem](research/ten-positive-80-model-binding-prototype/README.md).
For arbitrary natural ports with positive beta, any positive zero yields the
two positive doubled-factor roots; the graph rows are compared to the stored
JSON externally. A [further model theorem](research/ten-positive-80-pell-prototype/README.md)
derives the first Pell index, the doubled strong-Pell identity and a required
divisibility from such a zero. An [independent receipt and source audit](reviews/ten-positive-80-root-pell-independent/README.md)
checks these statements and their selected inputs without replaying Lean.
At this initial stage adjacent-Pell descent, the machine bridge, iPRA
derivability and formal JSON/PDF binding were open; later progress and the
distinction between original and BFS kernels are recorded below. The 81-, 83- and 84-operation
descendants share the externally checked finalizer shape but are distinct
graphs. A separate [adjacent-Pell denominator lemma](research/ten-positive-adjacent-descent-prototype/README.md)
proves that a reduced denominator's square divides the corresponding
coefficient under the stated cross-multiplied equation. It does not yet prove
the descent or denominator integrality required by the 80-row argument. A
[separate step theorem](research/ten-positive-adjacent-preserve-prototype/README.md)
establishes reducedness of the transformed numerator, integrality of the
transformed first coordinate and a ring norm identity. A subsequent
[complete descent step](research/ten-positive-adjacent-step-prototype/README.md)
proves a positive strictly smaller coordinate at the same reduced denominator.
An [internal least-number theorem](research/ten-positive-adjacent-complete-prototype/README.md)
now proves that the denominator is one under the reduced norm hypotheses.
An [integral-quotient theorem](research/ten-positive-adjacent-integer-prototype/README.md)
constructs the reduced representation from the abstract scaled norm, without
assuming divisibility. The [80-row adjacent join](research/ten-positive-80-adjacent-prototype/README.md)
now derives the required positive integral quotient and adjacent Pell norm
from an actual positive graph zero. An [independent adjacent-chain audit](reviews/ten-positive-80-adjacent-independent/README.md)
checks the seven source/receipt stages and their provider limits without a Lean
replay. A [strong/auxiliary index theorem](research/ten-positive-80-folding-prototype/README.md)
now supplies the strong and odd adjacent indices without assuming the main
norm. A [graph-specific signed congruence](research/ten-positive-80-residue-binding-prototype/README.md)
is checked and [joined to the same magnitude witness](research/ten-positive-80-folding-joined-prototype/README.md)
as the indices. A [folding-input corollary](research/ten-positive-80-folding-consequences-prototype/README.md)
then gives `c≤I` and the signed congruence between `c` and the auxiliary
ordinate. An [independent audit](reviews/ten-positive-80-indices-residue-independent/README.md)
checks the common witness and noncircular source dependencies without replaying
Lean. A separate [noncircular all-index recovery theorem](research/pell-all-index-recovery-prototype/README.md)
now proves ordinate recovery in every IΣ₁ model under explicit strict size
bounds, using internal antiperiodicity and odd-index folding. A subsequent
[graph-specific fold](research/ten-positive-80-folding-complete-prototype/README.md)
derives those bounds and the odd main ordinate from a positive 80-row zero,
without assuming its main Pell norm. An [independent fold audit](reviews/pell-all-index-recovery-independent/README.md)
checks the same witnesses, noncircular source dependencies and receipts
without a Lean replay. A [main-norm corollary](research/ten-positive-80-main-norm-prototype/README.md)
derives that norm as a conclusion. Rank decoding, machine calibration and the
iPRA endpoint remain open. A [signed rank-index theorem](research/ten-positive-80-rank-index-prototype/README.md)
now derives the actual graph rank's signed congruence to its odd auxiliary
index without assuming a rank sign. A [rank-reduction join](research/ten-positive-80-rank-main-prototype/README.md)
relates the signed graph rank to the recovered odd main index modulo `c`;
the [conditional equality theorem](research/ten-positive-80-rank-equality-prototype/README.md)
derives rank equality if `2|R|<c`. A [corrected scaled-growth lemma](research/ten-positive-80-scaled-growth-prototype/MINUS.md)
handles the graph's main parameter but still assumes index alignment and the
stated size bounds. Its [graph application](research/ten-positive-80-scaled-growth-prototype/GRAPH.md)
obtains the two Pell equations from an actual zero but keeps alignment and
`X≥16` as explicit premises; a [size lemma](research/ten-positive-80-scaled-growth-prototype/SIZE.md)
derives the latter from `beta≥15`. A separate [first-index theorem](research/ten-positive-80-scaled-growth-prototype/INDEX_ONE.md)
derives index at least two from a positive zero at positive beta, without
assuming rank, transport or alignment. This yields the actual graph bound
[`X<c`](research/ten-positive-80-scaled-growth-prototype/C_ABOVE_X.md) and a
positive correction gap. A [model carrier lemma](research/ten-positive-carrier-transport-prototype/README.md)
checks a conditional negative-transport contradiction. The exact graph
[carrier identity](research/ten-positive-80-carrier-identity-prototype/README.md),
[signed integral carrier](research/ten-positive-80-signed-carrier-prototype/README.md),
and [conditional graph transport theorem](research/ten-positive-80-transport-conditional-prototype/README.md)
are now checked. An [offset bound](research/ten-positive-80-offset-bound-prototype/README.md)
supplies one of its two size estimates from positive inputs; a separate
[carrier estimate](research/ten-positive-80-carrier-estimate-prototype/README.md)
supplies the other for its returned graph witnesses. The [same-witness transport join](research/ten-positive-80-transport-model-prototype/README.md)
now proves nonnegative transport and the strict mask gap for every positive
graph zero with positive beta, without assuming signs. An [independent receipt audit](reviews/ten-positive-80-transport-independent/README.md)
checks the same-witness composition and selected producers without replaying
Lean. Fixed-port rank bounds,
machine soundness and the iPRA endpoint remain open. A further
[rank-orientation theorem](research/ten-positive-80-rank-orientation-prototype/README.md)
derives positivity of the signed graph rank from this transport result, and
a [natural-rank binding](research/ten-positive-80-natural-rank-prototype/README.md)
identifies its exact positive natural value. A [rank-window packet](research/ten-positive-80-rank-window-prototype/README.md)
proves the symbolic window and `2R<c` under the stated port bounds and mask
gap. The [exact rank join](research/ten-positive-80-rank-exact-prototype/README.md)
uses those bounds to identify the natural rank with the positive odd main
Pell index. An [independent audit](reviews/ten-positive-80-rank-window-independent/README.md)
checks the universal representation argument and stated port assumptions
without replaying Lean. Fixed-byte recipe calibration, machine equivalence
and iPRA remain open. The graph's signed
carrier additionally supplies [`μ² ∣ h*e`](research/ten-positive-80-carrier-cancel-h-prototype/README.md)
after an explicit cancellation of `H`; canceling `h` still requires the
separate radix-parity/unit argument. A [graph parity packet](research/ten-positive-80-rank-parity-prototype/README.md)
constructs that unit certificate under the port bounds and an explicit
odd-beta witness. A [symbolic fixed-beta parity join](research/ten-positive-80-rank-parity-prototype/FIXED.md)
discharges beta positivity and oddness for `CompactFixedBeta.betaNat` while
retaining the low/high port inequalities. A separate [signed cancellation join](research/ten-positive-80-offset-divisibility-prototype/README.md)
now derives `μ² ∣ e` under explicit positive-beta, low/high and odd-beta
assumptions. A [first-index residue theorem](research/ten-positive-80-first-index-residue-prototype/README.md)
uses this to obtain `2n ≡ rank+1 (mod μ²)` for an actual first Pell index.
A [noncircular alignment theorem](research/ten-positive-80-index-alignment-prototype/README.md)
now excludes other residue representatives and proves `2n=rank+1` under the
explicit symbolic port and odd-beta assumptions. Fixed-recipe composition
remains separate. A subsequent [exact offset theorem](research/ten-positive-80-offset-exact-prototype/README.md)
uses the full first recurrence to derive a nonnegative offset and the stronger
signed divisibility `(μ²Y²) ∣ e`, without assuming coprimality of `Y` and `h`.
A [positive-offset theorem](research/ten-positive-80-positive-offset-prototype/README.md)
further obtains a positive natural quotient of `e` by `μ²` under those
symbolic assumptions.

The [80-row height theorem](research/ten-positive-80-scaled-growth-prototype/POWER.md)
combines the actual alignment and scaled-growth lemmas to derive `2^rank<Y`
from a positive graph zero, with beta size/oddness and symbolic low/high bounds
explicit. An [independent audit](reviews/ten-positive-80-index-alignment-independent/README.md)
checks the same alignment witness, quotient bound and selected producers
without replaying Lean. A separate [projection-divisibility theorem](research/ten-positive-80-projection-divisibility-prototype/README.md)
derives `H ∣ h*Kpos` in the difference ring; a [natural projection theorem](research/ten-positive-80-natural-projection-prototype/README.md)
now transfers that divisibility back to the model's natural elements. A
[Pell projection join](research/ten-positive-80-projection-pell-prototype/README.md)
packages the natural divisor and main coordinate identities at the checked
rank. An [abstract whole-product theorem](research/ten-positive-80-projection-product-prototype/README.md)
derives the corresponding ring divisibility without canceling the carrier
factor. Its [graph binding](research/ten-positive-80-projection-product-prototype/GRAPH.md)
now proves the same signed divisibility for actual positive zeros under the
symbolic port bounds. An [independent projection audit](reviews/ten-positive-80-projection-independent/README.md)
checks the retained factor and selected receipts without replaying Lean.
A [conditional final step](research/ten-positive-80-projection-product-prototype/HEIGHT.md)
proves `X=2^rank` if the entire product is strictly smaller than `H`. A
[variable-base height theorem](research/ten-positive-80-variable-height-prototype/README.md)
now derives `X^(r+1)<H` for an actual zero with `rank=2r+1` under the symbolic
port and oddness assumptions. The [graph power join](research/ten-positive-80-projection-product-prototype/GRAPH_POWER.md)
now bounds the complete product and proves `X=2^rank` under explicit beta-size,
oddness and low/high port bounds. An [independent power audit](reviews/ten-positive-80-height-power-independent/README.md)
checks its common witness, retained carrier factor and selected providers
without replaying Lean. A [symbolic specialization](research/ten-positive-80-fixed-symbolic-power-prototype/README.md)
derives the power and aligned indices from three explicit port equalities. A
separate [radix alignment](research/ten-positive-80-projection-product-prototype/RADIX.md)
obtains the power-of-two block form under an explicit beta identity. Full
fixed tuple/file binding and machine/iPRA equivalence remain separate.
The [repunit join](research/ten-positive-80-repunit-prototype/README.md)
recovers `J` using the same block-count witness. A preliminary
[scaled Pell sandwich](research/pell-scaled-sandwich-prototype/README.md)
checks the lower ratio inequality and shifted coefficient gap; a
[graph join](research/ten-positive-80-sandwich-lower-prototype/README.md)
applies that lower bound to actual positive graph zeros. A separate
[upper sandwich](research/pell-scaled-sandwich-upper-prototype/README.md)
and [rounding theorem](research/ten-positive-scaled-rounding-prototype/README.md)
are checked under explicit inequalities. A [population join](research/ten-positive-80-population-sandwich-prototype/README.md)
derives the half-binomial identity and population bound if both strict
sandwiches hold for the same graph index. A subsequent [graph sandwich join](research/ten-positive-80-sandwich-both-prototype/README.md)
now derives both strict inequalities for one actual graph index. The
[population composition](research/ten-positive-80-population-model-prototype/README.md)
uses that witness to derive the half-binomial identity and population bound
from an actual zero, without assuming either sandwich or the identity. Its
symbolic beta and radix hypotheses remain explicit. An [independent audit](reviews/ten-positive-80-both-sandwich-independent/README.md)
checks the same-index joins and selected receipts without replaying Lean;
machine decoding and iPRA remain separate. A [saturation theorem](research/ten-positive-80-saturation-prototype/README.md)
derives the two no-carry conclusions for the same repunit length, conditional
on explicit repeated-mask arithmetic facts. A [symbolic-mask specialization](research/ten-positive-80-fixed-saturation-prototype/README.md)
now discharges those facts under three explicit port equalities; external
tuple/file binding and machine decoding remain separate. An [independent audit](reviews/ten-positive-80-saturation-independent/README.md)
checks the same-length saturation and selected mask facts without replaying
Lean. A [fixed-digit join](research/ten-positive-80-fixed-digits-prototype/README.md)
adds the exact natural transport, origin digit and bounded low-mask digits
for the same graph zero and radix length. A [slotwise join](research/ten-positive-80-fixed-slots-prototype/README.md)
extends the low-mask no-carry conclusion to every nonzero slot. An [independent audit](reviews/ten-positive-80-fixed-digits-independent/README.md)
checks these witnesses and the locally compiled increment proof without a Lean
replay. A [fixed congruence join](research/ten-positive-80-fixed-congruence-prototype/README.md)
reconciles the digit and radix lengths and derives the transport congruence.
The [rank-phase theorem](research/ten-positive-80-rank-phase-prototype/README.md)
now derives rank `≡3 (mod 4)` under the symbolic port equalities. A separate
[indexed-carry join](research/ten-positive-80-indexed-carry-prototype/README.md)
reaches the generic compact carry interface with all four port equalities.
**Kernel mismatch:** the retained 80-row JSON fixes its `K0` to the directly
indexed BFS payload (raw SHA-256 `0a86821a704294199c2e1a50379d242c96840a3366e9d965689ba3d74605203f`),
whereas the existing external transcription of `paramKernel rho` matches the
original-order K payload (raw SHA-256 `c6d523bd32af8dd0345db843cdadf6932bfcad186912a6d112314b60657c554e`).
Those payloads differ. Therefore the decoder results requiring
`p 1 = paramKernel rho` cannot currently be instantiated to the retained
80-row JSON's K0. Either adapt the decoder to the directly indexed kernel or
construct and separately verify an original-kernel graph specialization.
The three-port fresh-Pell results below leave `p 1` arbitrary; this mismatch
does not by itself affect those statements. The external transcription is not
a Lean theorem identifying either file's bytes with the symbolic term.
A separately labeled [original-kernel 80-row candidate](research/ten-positive-80-original-kernel-variant/README.md)
retains the same row schedule with the complete original coefficient tuple;
it is a candidate only, with its file binding, machine theorem and iPRA endpoint
still to be established. Its degree 750 has a separate external modular
diagonal-witness check and an [independent candidate review](reviews/ten-positive-80-original-kernel-variant-independent/README.md),
not a Lean degree theorem. The BFS instance also
remains a target. A separate [direct-BFS symbolic kernel](research/direct-bfs-lean-kernel-prototype/README.md)
now checks its 943-row data and model casts in Lean, with an external byte
comparison to the BFS K. It does not yet provide row/color conjugacy, a
complete graph decoder, controller calibration, or a Lean file-binding
theorem. A [local selector decoder](research/direct-bfs-lean-decoder-prototype/README.md)
also checks the generic no-carry decoding equivalence for the BFS rows; it
does not yet connect those local facts to a graph band. A
[finite mass calculation](research/direct-bfs-lean-mass-prototype/README.md)
and [model lift](research/direct-bfs-lean-model-mass-prototype/README.md)
check the direct coefficient-family bounds needed for carry estimates. The
[BFS band/carry theorem](research/direct-bfs-lean-band-carry-prototype/README.md)
and [graph carry join](research/direct-bfs-80-carry-prototype/README.md)
now derive the indexed carry family from the actual positive 80 graph under
the direct-BFS symbolic kernel port and the other three symbolic port
equalities. These author checks do not prove the external port/file binding,
selected-column decoding or machine/color conjugacy. An
[80-graph support join](research/direct-bfs-80-support-prototype/README.md)
reconciles the radix length with the kernel-independent low-mask support and
Boolean facts. A [coefficient decoder](research/direct-bfs-lean-coefficient-decoder-prototype/README.md)
connects the direct selector coefficients to the local no-carry decoder,
and a [raw-column theorem](research/direct-bfs-lean-raw-column-prototype/README.md)
expresses the full carry column with the direct tile payloads. The selected
graph-column and machine conclusions are still separate. A receipt audit
found that the coefficient-decoder runner did not individually pin its direct
`ArithmeticWindowCarry.olean` import; a post-hoc hash does not establish its
compile-time bytes. A corrected author runner and fresh raw-column, raw-parity
and graph-parity checks have since passed with bit-identical objects. An
[independent v2 audit](reviews/direct-bfs-carry-decoder-v2-independent/README.md)
checks the selected direct inputs and provider edges without replaying Lean.
A [selected-origin lemma](research/direct-bfs-lean-selected-origin-prototype/README.md)
proves the direct table's index-zero tile agrees with the corresponding old
origin tile and reuses the generic origin occupancy conclusion after that
tile is selected; it does not identify the full tables or kernels. A
[direct-BFS occupancy join](research/direct-bfs-80-occupied-anchor-prototype/README.md)
now derives all seven origin slots from the actual graph under the direct-BFS
symbolic port equalities, and an [alignment join](research/direct-bfs-80-aligned-shift-prototype/README.md)
proves the temporal shift divisible by 67. A [whole-cell join](research/direct-bfs-80-cell-shift-prototype/README.md)
derives the cell offset modulo the cycle, and a [uniform reset join](research/direct-bfs-80-uniform-reset-prototype/README.md)
derives the selected temporal and carry resets at the same length. These are
author checks; complete window and machine decoding remain separate. An
independent receipt check found that the cell-shift runner did not
individually pin its direct `SymbolicKBandDraft.olean` import. Its post-hoc
hash is not evidence of the compile-time bytes. Corrected cell-shift and
reset author checks now pin and preflight all direct imports, and produce
bit-identical objects; an [independent v3 audit](reviews/direct-bfs-cell-reset-v3-independent/README.md)
checks all selected direct imports and producer edges without replaying Lean. The
[independent receipt review](reviews/direct-bfs-cell-and-80-source-data-independent/README.md)
records this gap and checks the source-data witness scope without replaying
Lean. An
[arbitrary-phase local decoder](research/direct-bfs-lean-uniform-decoder-prototype/README.md)
and [actual-graph join](research/direct-bfs-80-uniform-decoder-prototype/README.md)
now establish the direct-table selector/copy decoding at every designated
band phase under the direct symbolic ports. A [field-bits join](research/direct-bfs-80-field-bits-prototype/README.md)
derives the vertical and horizontal parity families at the same length. An
[independent review](reviews/direct-bfs-uniform-and-positive-seed-independent/README.md)
checks the two uniform-decoder receipts and the generic positive seed without
replaying Lean; a [field-bit audit](reviews/direct-bfs-field-bits-independent/README.md)
checks its generic and graph receipts and same-length scope. Full Wang-window
and machine/color conjugacy remain open. An
[edge-field theorem](research/direct-bfs-lean-tile-fields-prototype/README.md)
identifies all four binary payload slices with the direct table's typed edge
labels in the stated models. A [direct occupied-orbit lemma](research/direct-bfs-lean-block-orbit-prototype/README.md)
propagates occupancy under explicit decoder, marker and edge hypotheses; its
binding to an actual graph zero and full tile window remain separate. An
[independent orbit audit](reviews/direct-bfs-tile-fields-orbit-independent/README.md)
checks the selected receipts and distinguishes the generic arbitrary-step
orbit premise from the separately proved unit-successor step, without a Lean
replay. An
[marker-parity lemma](research/direct-bfs-lean-marker-parity-prototype/README.md)
handles the direct selector family under explicit support and alignment
assumptions. A separate axiom-free [color-bounds check](research/direct-bfs-lean-color-bounds-prototype/README.md)
shows both tables stay inside the finite color domains, without proving the
maps are permutations or all rows match. An
[actual-graph marker join](research/direct-bfs-80-field-markers-prototype/README.md)
derives the direct vertical and horizontal field equalities including their
marker bits under the four explicit direct-BFS symbolic port equalities. An
[independent marker/color audit](reviews/direct-bfs-markers-colors-independent/README.md)
checks selected direct inputs and the shared graph witness without replaying
Lean. A [spatial-successor join](research/direct-bfs-80-spatial-successor-prototype/README.md)
derives an occupied base and cyclic next-block propagation from an actual
graph zero. An [all-block join](research/direct-bfs-80-all-blocks-prototype/README.md)
propagates it to a selected direct tile at every internal block. These are
author checks; an [independent all-blocks audit](reviews/direct-bfs-spatial-all-blocks-independent/README.md)
checks the common length and unit-successor propagation without replaying Lean.
The [represented-word client](research/direct-bfs-80-all-block-word-prototype/README.md)
constructs one internal base-1024 word of selected direct tile indices at
every block, using a [direct orbit word](research/direct-bfs-lean-orbit-row-prototype/README.md).
An [independent word audit](reviews/direct-bfs-orbit-row-word-independent/README.md)
checks the same-index representation and selected receipts without Lean replay.
A [field-slice theorem](research/direct-bfs-lean-field-slices-prototype/README.md)
and [graph tile-matching join](research/direct-bfs-80-tile-match-prototype/README.md)
then derive cyclic horizontal and aligned temporal vertical edge matching
for that direct-table word under explicit symbolic ports. This is not yet
the model-level color/machine interpretation, converse, iPRA or file binding.
An [independent edge audit](reviews/direct-bfs-field-slices-tile-match-independent/README.md)
checks the same N,W,s, selected indices and eight direct imports without a
Lean replay; it does not assert `s>0` or boundary/machine behavior. An
[internal local-word join](research/direct-bfs-80-local-word-prototype/README.md)
now composes represented direct rows, origin/exclusion facts and local edge
equalities at one length. Translating this direct-table word to the original
machine table, the converse, iPRA and formal file binding remain open. A
[model-valued inverse index map](research/direct-bfs-model-index-map-prototype/README.md)
preserves represented bounded sequences, and [finite edge reflection](research/direct-bfs-lean-edge-reflection-prototype/README.md)
maps matching direct edges back to the original typed colors. These author
results are joined by a [model word-transfer theorem](research/direct-bfs-model-word-transfer-prototype/README.md)
that maps a direct local word to an original-table local word, preserving
origin, exclusion and both edge equalities. An [actual-graph word join](research/direct-bfs-80-original-word-prototype/README.md)
applies that transfer to a positive 80 zero at the direct-BFS symbolic ports.
A [BFS graph-to-halt join](research/direct-bfs-80-model-halt-prototype/README.md)
composes the transferred word with selected machine soundness providers to
derive an internal halt time under four direct-BFS symbolic port equalities.
This author check has not yet established a coherent full provider closure,
the converse, or external byte binding. A [selected-header scan](research/direct-bfs-80-model-halt-serialized-audit/README.md)
captures 739 project modules, reconciles 529 with the prior 90-provider
record and checks the 59 conjugacy chunks; full historical, package-transitive
and dynamic ancestry remains outside its scope. An [independent scan audit](reviews/direct-bfs-model-halt-serialized-independent/README.md)
rechecks the selected paths, companions and reported overlaps without replaying Lean.
The reverse path now has [finite edge transport](research/direct-bfs-lean-edge-forward-prototype/README.md),
a [model forward index map](research/direct-bfs-model-forward-map-prototype/README.md),
and a [model forward-word theorem](research/direct-bfs-model-forward-word-prototype/README.md)
that transfers the original local tiling predicate to the direct table.
An [internal halt-to-direct-word join](research/direct-bfs-halt-word-prototype/README.md)
now produces that direct local word from an internal halt and the existing
power-based geometry. A [model payload lookup](research/direct-bfs-model-payload-prototype/README.md)
adds definable direct-table fields and identifies them with the symbolic tile
payload on standard row indices. The direct-family packing and graph-witness
construction are still separate. A [cell-digit theorem](research/direct-bfs-cell-digit-prototype/README.md)
adds jointly definable Boolean selector, dummy and payload-copy digits; it
does not itself construct packing. A [represented-cell theorem](research/direct-bfs-packed-cell-prototype/README.md)
now packs and recovers those digits in a bounded definable family; global
packing and its carry/mask conditions remain open. A [constructed-word theorem](research/direct-bfs-constructed-word-prototype/README.md)
now packs arbitrary definable row/dummy families and recovers selectors and
copies with Boolean and origin bounds. The global packing input's low/high
mask and carry conditions still need proof. A [halt-to-packed-word join](research/direct-bfs-halt-packed-word-prototype/README.md)
and [definable dummy-pulse extension](research/direct-bfs-halt-packed-pulse-prototype/README.md)
construct such words from internal halt while preserving normalized dummy
digits. A [same-row pulse family](research/direct-bfs-halt-packed-family-prototype/README.md)
keeps one halt-derived row and geometry while quantifying over the pulses;
an [independent ingredient audit](reviews/direct-bfs-halt-packing-ingredients-independent/README.md)
checks this quantifier order and the conditional transport premises without
replaying Lean. A [local low-mask lemma](research/direct-bfs-cell-low-pulse-prototype/README.md)
handles normalized pulses for non-forbidden rows. Global origin, high-mask
and rank calibration remain separate. A [word low-mask join](research/direct-bfs-word-low-fields-prototype/README.md)
proves the positive origin and low-mask fields for a direct local word when
the dummy at the origin is even. A [conditional packing adapter](research/direct-bfs-conditional-packing-prototype/README.md)
combines those fields with explicitly assumed transport/high-mask conditions;
those conditions and calibrated graph witnesses remain open. A [direct-cell size bound](research/direct-bfs-cell-size-prototype/README.md)
proves a smaller upper bound under non-forbidden-row and Boolean-dummy
assumptions. A [sharp-cell refinement](research/direct-bfs-cell-sharp-size-prototype/README.md)
provides the bound needed for high-mask padding. A [direct kernel bound](research/direct-bfs-kernel-bound-prototype/README.md)
now proves the symbolic kernel is below the stated power without expansion;
a [kernel divisibility theorem](research/direct-bfs-kernel-divisibility-prototype/README.md)
also proves radix divisibility and the resulting model mod-four fact;
a [lower-part theorem](research/direct-bfs-kernel-lower-bound-prototype/README.md)
separates the distinguished high term and bounds the remainder, as a
prerequisite for high-mask arguments; a [lower-mass refinement](research/direct-bfs-kernel-lower-mass-prototype/README.md)
and its [exact-definition alias](research/direct-bfs-kernel-lower-mass-alias-prototype/README.md)
supply a stronger bound needed for [high-padding size](research/direct-bfs-high-padding-size-prototype/README.md).
A [phase-zero theorem](research/direct-bfs-phase-zero-high-prototype/README.md)
proves high-mask no-carry for that phase; a [padding-tail theorem](research/direct-bfs-high-padding-prototype/README.md)
handles the terminal zero digits. An [active-phase packing reduction](research/direct-bfs-active-phase-packing-prototype/README.md)
reduces the remaining high-mask proof to six explicitly listed phase classes,
which remain assumptions. This is not yet completeness;
the [constructed carry](research/direct-bfs-constructed-carry-prototype/README.md)
and [temporal carry](research/direct-bfs-temporal-constructed-carry-prototype/README.md)
clients provide the direct cyclic product-carry inputs from explicit word
bounds, without assuming carry vanishes. A [Boolean stencil theorem](research/direct-bfs-stencil-zero-carry-prototype/README.md)
proves zero cyclic carry when its explicit Boolean-family and carry-input
premises hold; an [aligned-word join](research/direct-bfs-aligned-zero-carry-prototype/README.md)
now establishes zero carry for the constructed direct-BFS word and temporal
term. A [physical-column theorem](research/direct-bfs-physical-column-prototype/README.md)
identifies each physical block digit with its direct raw column using this
zero-carry result. A [cyclic field theorem](research/direct-bfs-word-field-cyclic-prototype/README.md)
derives matching payload bits and source digits from a direct local word; its
runner automatically enforces only the final two of six captured axiom reports.
A [physical field-parity theorem](research/direct-bfs-word-field-parity-prototype/README.md)
derives evenness at nine vertical and eight horizontal field phases without a
high-mask assumption. A [marker-parity client](research/direct-bfs-word-marker-parity-prototype/README.md)
adds the adjacent marker positions, covering both full field ranges; the
[field no-carry join](research/direct-bfs-word-field-high-prototype/README.md)
now proves the required high-mask condition on both ranges. The four anchor
and target phases were separate; an [anchor client](research/direct-bfs-word-anchor-high-prototype/README.md)
now proves no-carry at 2195 and 3296. Only target phases 4393 and 5495 remain
open. An [occupied-aggregate theorem](research/direct-bfs-word-occupied-prototype/README.md)
computes the direct selector/copy sum as `1+2^51` for each local-word row;
the [target-phase join](research/direct-bfs-marked-target-prototype/README.md)
uses it to prove no-carry at both 4393 and 5495. All listed phase lemmas have
now been checked separately. A [constructed-word packing theorem](research/direct-bfs-word-packing-prototype/README.md)
assembles them into `PackingInput` with no remaining high-mask premise, under
explicit direct local word, definability, origin-dummy, geometry and scalar
mask bounds. An [independent packing audit](reviews/direct-bfs-word-packing-independent/README.md)
checks these same-witness assumptions and selected phase receipts without
replaying Lean. A [canonical halt-packing client](research/direct-bfs-halt-canonical-packing-prototype/README.md)
now derives the direct packing family from internal halt under three explicit
scalar mask bounds, keeping one row and geometry for all admissible dummies.
Calibrated rank and graph witnesses remain separate. A [controller residue check](research/direct-bfs-controller-residue-audit/README.md)
externally confirms that the BFS kernel's residue differs from the original
kernel's, while its candidate Γ residue is a unit. Neither this arithmetic nor
the BFS file-to-symbolic identity is yet a Lean calibration theorem. A
[symbolic residue theorem](research/direct-bfs-symbolic-k-residue-prototype/README.md)
now checks the BFS Lean kernel's residue itself. A [finite Γ-order theorem](research/direct-bfs-gamma-order-prototype/README.md)
checks the modular order identity; the model-level Γ unit and full rank
calibration remain separate. An [independent packing/residue audit](reviews/direct-bfs-canonical-packing-residue-independent/README.md)
checks the same-row quantifiers, scalar premises and external residue arithmetic
without replaying Lean;
a [predecessor lemma](research/direct-bfs-origin-predecessor-prototype/README.md)
shows the relevant vertical predecessor is not the marker and its packed cell
is divisible by four. An [origin-block reduction](research/direct-bfs-origin-block-residue-prototype/README.md)
uses this to derive the adjusted high-origin field from an explicit all-index
ordinary high-mask condition. A [high-only packing join](research/direct-bfs-high-only-packing-prototype/README.md)
discharges the checked size and positivity fields but retains that all-index
high-mask premise and scalar geometry; the premise remains open;
a [cell-product client](research/direct-bfs-cell-product-prototype/README.md)
uses it and the cell bound to prove the conditional `hi_lt` field for a
non-forbidden normalized cell. A [four-field adapter](research/direct-bfs-four-fields-packing-prototype/README.md)
discharges that product field while retaining explicit cell/block sum, origin
and both high-mask assumptions. A [block-size theorem](research/direct-bfs-kernel-block-size-prototype/README.md)
now proves the cell-sum field for a suitably bounded direct cell family and
identifies the high-product split. A [block-positivity theorem](research/direct-bfs-word-block-positive-prototype/README.md)
proves positive blocks for a direct local word and normalized dummy; the
high-mask calibration remains separate. An [independent bounds audit](reviews/direct-bfs-packing-bounds-residue-independent/README.md)
checks the selected receipts and explicit size/stride/high-mask premises
without replaying Lean. An
[array-shape check](research/direct-bfs-lean-conjugacy-shape-prototype/README.md)
proves the candidate row/color map sizes and selected distinguished entries,
but not the full inverse maps or row correspondences. A
[bounded conjugacy sweep](research/direct-bfs-lean-conjugacy-coverage-prototype/README.md)
has independently reviewed coverage and successful endpoint pilots; its
full 59-stage Lean author run has exited successfully with all ranges accepted.
An [independent sweep audit](reviews/direct-bfs-conjugacy-full-sweep-independent/README.md)
checks all 59 receipts, objects and required axiom reports without replaying Lean.
The first [aggregate attempt](research/direct-bfs-lean-conjugacy-aggregate-prototype/README.md)
failed, but a separate [retry](research/direct-bfs-lean-conjugacy-aggregate-retry-prototype/README.md)
has checked all seven range-aggregate Boolean declarations with outer exit 0.
An [independent accepted-aggregate audit](reviews/direct-bfs-conjugacy-aggregate-accepted-independent/README.md)
checks its selected 60 direct providers and axiom reports without replaying
Lean. A [pointwise finite client](research/direct-bfs-lean-conjugacy-lift-prototype/README.md)
then extracts row matching and bijections on the typed finite row/color
indices, with original-to-direct orientation explicit. It remains an author
check; an [independent finite-lift audit](reviews/direct-bfs-conjugacy-lift-independent/README.md)
checks its mapping direction, aggregate provider and selected receipts without
replaying Lean. The internal word and tiling lift remain separate.
The [sweep audit](reviews/direct-bfs-conjugacy-sweep-v2-independent/README.md)
documents its single-run discipline, pinned inputs and explicit limits. An
[independent graph-carry audit](reviews/direct-bfs-80-carry-independent/README.md)
checks the selected producer receipts and same-length interface without
replaying Lean. An
[independent audit](reviews/direct-bfs-lean-kernel-decoder-independent/README.md)
checks selected kernel/decoder/mass receipts and reconstructs the BFS K bytes
externally; it does not replay Lean.
An [independent mismatch review](reviews/ten-positive-80-alignment-fresh-projection-independent/README.md)
checks the two payloads and the selected alignment and fresh-projection
receipts; it does not replay Lean.
An [independent audit](reviews/ten-positive-80-phase-indexed-carry-independent/README.md)
checks these phase and carry receipts and their stated witness and port boundaries;
it does not replay Lean or establish the complete decoder.
A [support/carry join](research/ten-positive-80-support-carry-prototype/README.md)
adds the compact support and Boolean digit facts at the same length. A
[parity join](research/ten-positive-80-simple-parity-prototype/README.md)
derives both compact anchor-column carry parities, and a separate
[clean-carry theorem](research/ten-positive-80-clean-carry-prototype/README.md)
finds a band position with zero incoming carry and an exact output digit.
These are guarded author checks, with no independent Lean replay; full window
decoding and machine soundness remain open. An [occupied-anchor join](research/ten-positive-80-occupied-anchor-prototype/README.md)
derives all seven origin slots, and an [alignment join](research/ten-positive-80-aligned-shift-prototype/README.md)
derives divisibility of the temporal shift by 67 for the same length. The
subsequent [cell-shift join](research/ten-positive-80-cell-shift-prototype/README.md)
places the shift on a whole cell at that length. These are author checks;
the full window and machine soundness still remain open.
A [half-binomial join](research/ten-positive-80-half-binomial-prototype/README.md)
obtains the identity at the actual graph rank under the beta bounds, without
assuming fixed symbolic ports or a radix exponent. The generic
[shared-floor lemma](research/ten-positive-pell-sandwich-floor-prototype/README.md)
retains a scaled sandwich's small remainder. A subsequent
[fresh-interval theorem](research/ten-positive-80-fresh-interval-prototype/README.md)
uses it to prove the unscaled Pell pair lies strictly between consecutive
multiples of the actual graph's Y, at the same rank. This does not identify
the fresh ordinate with the graph's scaled ordinate.
The [positive interval join](research/ten-positive-80-fresh-first-main-prototype/README.md)
and [fresh norm join](research/ten-positive-80-fresh-pell-norms-prototype/README.md)
construct positive first/main Pell witnesses and their norm equations at the
same rank, X and Y. A [fresh projection](research/ten-positive-80-fresh-projection-prototype/README.md)
adds the positive main-root projection, and a [fresh offset](research/ten-positive-80-fresh-main-offset-prototype/README.md)
derives its natural divisibility remainder without assuming it is positive.
A [factor identity](research/ten-positive-fresh-main-algebra-prototype/README.md)
and [90-row main-factor client](research/ten-positive-90-main-factor-prototype/README.md)
show a conditional residual zero for the selected source graph under explicit
projection and norm hypotheses. A later [80-to-90 main-factor join](research/ten-positive-80-to-90-main-prototype/README.md)
discharges those hypotheses with one positive 12-coordinate valuation from
an actual 80-row zero, while leaving p₁ arbitrary. Only its main factor is
proved zero; compatible witnesses for the other factors and a whole-graph
source zero remain open.
A [flexible main-factor join](research/ten-positive-80-to-90-main-flexible-prototype/README.md)
keeps its fresh main witnesses fixed while allowing any positive choices for
the four coordinates unused by the main factor. An audit found that the
earlier fresh-offset runner did not individually pin its direct
`ArithmeticPellCongruences.olean` import; its compile-time bytes are not
authenticated by the later path/hash observation. A corrected runner and
both dependent rechecks have now passed with the missing import individually
pinned and bit-identical output objects. An [independent v2 audit](reviews/ten-positive-80-to-90-main-v2-independent/README.md)
checks these selected receipts and direct inputs without replaying Lean. The
[independent main-factor review](reviews/ten-positive-80-to-90-main-independent/README.md)
records the historical limitation and checks the flexible witness scope
without replaying Lean.
A [positive transport join](research/ten-positive-80-positive-transport-prototype/README.md)
derives `q < v₅` and a strictly positive natural transport quotient from the
actual positive 80-graph zero, still with p₁ arbitrary. This is a prerequisite
for constructing further source factors, not a source-zero theorem.
A [fresh first-coordinate join](research/ten-positive-80-fresh-first-coordinate-prototype/README.md)
adds a positive first-coordinate witness and first Pell norm to the same
unscaled main witnesses and positive transport quotient. Its abstract
[inequality lemma](research/ten-positive-first-coordinate-prototype/README.md)
and the graph join do not yet establish the actual first-factor zero. An
independent receipt check found that the abstract lemma's runner did not
individually pin its direct `ArithmeticPellFirstNorm.olean` import; its
post-hoc object hash cannot establish the earlier compile-time bytes. A
corrected author run and dependent recheck have now passed with bit-identical
objects; an [independent v2 audit](reviews/ten-positive-80-fresh-first-coordinate-v2-independent/README.md)
checks the selected inputs and rebuilt provider edges without replaying Lean. See the
[independent first-coordinate review](reviews/ten-positive-80-fresh-first-coordinate-independent/README.md).
A subsequent [first/main join](research/ten-positive-80-to-90-first-main-prototype/README.md)
zeros both selected 90-graph factors using one positive valuation from the
same actual 80 zero, with three other positive coordinates still arbitrary
and p₁ unrestricted. A [source-data join](research/ten-positive-80-to-90-source-data-prototype/README.md)
exposes the exact unscaled Pell data for the same witnesses to support the
remaining construction. An [independent first/main audit](reviews/ten-positive-80-to-90-first-main-independent/README.md)
checks selected receipts, same-witness scope and the BFS occupancy client
without replaying Lean. A later [ordinary-factor identity](research/ten-positive-90-ordinary-factor-prototype/README.md)
and [three-factor join](research/ten-positive-80-to-90-full-zero-prototype/README.md)
construct one positive 90 valuation that zeros all three selected factors.
The [output wrapper](research/ten-positive-80-to-90-output-prototype/README.md)
then proves, in every stated IΣ₁ model, that an actual positive 80 Lean graph
zero implies a positive selected 90 Lean graph output zero at the **same**
arbitrary p₁, under the three symbolic β/low/high port assumptions. These
are guarded author checks; an [independent receipt audit](reviews/ten-positive-80-to-90-full-zero-independent/README.md)
checks their direct inputs and same-output witness without replaying Lean. They do not prove
the reverse direction, equate the distinct external K payloads, bind either
file to Lean, or establish a halt or iPRA theorem.
A separate [forward halt join](research/ten-positive-80-symbolic-halt-forward-prototype/README.md)
composes the 80-to-90 result with the selected 90-row halt theorem. It assumes
the three β/low/high equalities **and** an explicit equality of the entire
integer port tuple to the original-kernel 90-row symbolic tuple. Thus it is a
model-level zero-to-halt implication under those assumptions, not a theorem
for the distinct retained BFS K0, a reverse implication, or an iPRA endpoint.
A [two-way model join](research/ten-positive-80-symbolic-model-iff-prototype/README.md)
now composes both directions: in each stated IΣ₁ model the positive 80 graph
zero is equivalent to machine halt, with explicit natural β/low/high port
equalities, the complete integer tuple equality, and a separate p₁ model-cast
equality. These hypotheses remain in the theorem. It does not establish an
internal iPRA proof or a binding to the distinct retained BFS coefficient.
A subsequent [port-projection client](research/ten-positive-80-symbolic-model-iff-prototype/PROJECTION.md)
discharges the tuple and model-cast hypotheses using exactly the four natural
symbolic port equalities. This author-checked result remains model-level and
does not bind the external BFS coefficient or prove an internal iPRA theorem.
An [independent iff/port audit](reviews/symbolic-model-iff-row-transfer-independent/README.md)
checks these premises, direct providers and the separate finite row transfer
without replaying Lean.
A [parameterized 80-row iPRA client](research/ten-positive-80-symbolic-ipra-client-prototype/README.md)
now applies the existing completeness adapters to that model bridge. Under
the four natural original-kernel symbolic port equalities it constructs Lean
terms asserting derivability in standard and equality-only iPRA, for the
once-shifted graph and both mapped-refutation-negation and translated source
consistency formulations. This is a guarded author check; a concrete tuple
specialization, full provider-closure review and external file binding remain
separate, and it does not cover the distinct retained BFS kernel.
A [fixed symbolic-port client](research/ten-positive-80-symbolic-ipra-client-prototype/FIXED.md)
now specializes the four hypotheses and provides no-premise Lean statements
of the four standard/reference derivability equivalences for the once-shifted
80-row graph with the original symbolic kernel. The accepted author check is
not yet a complete selected-transitive closure/source-object audit or an
external JSON/PDF binding; it is not a theorem for the different retained
BFS coefficient. An [independent endpoint audit](reviews/direct80-symbolic-ipra-client-independent/README.md)
checks the four theorem statements, positive shift, named theories and selected
direct providers without replaying Lean.
An author-side [serialized-closure scan](reviews/ten-positive-80-fixed-ipra-serialized-closure/README.md)
records 1,765 selected project ancestors with no differing selected-project
overlap. Its producer audit found explicit full direct pins for only 25 of the
157 fresh-header objects; the other producer-time edges, full source ancestry,
package-transitive imports and dynamic dependencies remain unverified. A
[historical producer comparison](reviews/ten-positive-80-nine-prefix-producer-audit/README.md)
found nine direct-import hash drifts across five older producer receipts,
including `ModelArithmetic` versus `ModelDifferenceRing`. A matching
present-day search-path overlap does not establish producer-time compatibility;
the initially observed reverse-dependency cone had 114 modules. Two additional
drifts in [byte-matching adaptive producer records](reviews/ten-positive-80-adaptive-producer-drift/README.md)
expand the combined provisional cone to 122 modules; those historical records
are not proven to be unique origins. Further unmatched producers could enlarge
it. A coherent rebuild or stronger audit is
needed; the hashes alone do not show mathematical unsoundness. A [source preflight](reviews/ten-positive-80-rebuild-source-preflight/README.md)
matches all 114 candidate source hashes to retained producer pins and their
explicit import names to the captured headers. An [expanded preflight](reviews/ten-positive-80-expanded-rebuild-preflight/README.md)
does the same for all 122 provisional cone modules. Neither is a rebuild, and
source-byte matches do not establish unique producer origins. An [independent drift review](reviews/ten-positive-80-producer-drift-independent/README.md)
rechecks the eleven recorded mismatches and provisional reachability without
replaying Lean. A [guarded rebuild runner](research/ten-positive-80-coherent-rebuild/README.md)
was prepared for 122 modules but is superseded and held: a further historical
[comparison](reviews/ten-positive-80-ha87-producer-drift/README.md) found
eleven additional recorded direct-import differences, including one outside
Foundation object, and expanded the provisional cone to 127 modules.
An [independent HA87 review](reviews/ten-positive-80-ha87-drift-independent/README.md)
confirms the comparisons and reachability without replaying Lean. A
[127-module preflight](reviews/ten-positive-80-127-rebuild-preflight/README.md)
matches its sources and import names; it is not a rebuild or package-ancestry
authentication. The [independent v2 prelaunch review](reviews/ten-positive-80-rebuild-v2-prelaunch-independent/README.md)
found memory-guard and diagnostic-matching blockers. A corrected v3 passed
[independent static review](reviews/ten-positive-80-rebuild-v3-prelaunch-independent/README.md)
was followed by one guarded attempt. It stopped with outer exit 1 at stage 3
because the strict policy rejected three deprecation warnings; Lean itself
exited 0 for that stage. The retained diagnostic is being checked against a
historical baseline and a source modernization is under consideration. An
[independent stop audit](reviews/ten-positive-80-rebuild-attempt01-independent/README.md)
confirms that the entire path-normalized warning log matches the historical
source-specific baseline; it does not turn the rejected run into a pass. Only
A [v4 retry](research/ten-positive-80-coherent-rebuild/V4.md) admits only the
exact pinned module/source/full normalized warning log and remains strict
elsewhere. An [independent v4 review](reviews/ten-positive-80-rebuild-v4-prelaunch-independent/README.md)
checks its policy and outer wrapper. The fresh v4 attempt stopped with outer
exit 1 at stage 5 after accepting the exact stage-3 baseline; its three new
warnings match a separate historical source-specific baseline. An
[independent stop audit](reviews/ten-positive-80-rebuild-attempt02-independent/README.md)
checks both stages and records that the attempt remains failed. A separately
reviewed [v5 retry policy](reviews/ten-positive-80-rebuild-v5-prelaunch-independent/README.md)
allowed exactly those two source-specific complete warning logs. Its fresh
attempt stopped at stage 13, `ModelRatioBounds`, with outer exit 1 because of
four warnings; a source-specific historical comparison is in progress. No
attempt has passed. An [independent attempt audit](reviews/ten-positive-80-rebuild-attempt03-independent/README.md)
checks the twelve preceding outputs, both accepted exceptions and the exact
historical stage-13 warning log without replaying Lean. A [v6 prelaunch audit](reviews/ten-positive-80-rebuild-v6-prelaunch-independent/README.md)
checks a third exact module/source/full-log exception, with strict diagnostics
elsewhere. The fresh v6 attempt has now completed all 127 stages with final
PASS and outer exit 0, and an [independent post-run audit](reviews/ten-positive-80-rebuild-attempt04-postrun-independent/README.md)
checks source/direct input snapshots, all outputs and headers, exact warning
exceptions and the four endpoint axiom reports without replaying Lean. The
fresh endpoint object matches the earlier endpoint hash; five of the 127
rebuilt objects differ. This scoped observed-cone replay does not authenticate
unrebuilt historical, package-transitive or dynamic ancestry or external files.
A [post-merge pin check](reviews/ten-positive-80-post-merge-source-check/README.md)
rechecked the 127 source pins and recorded replay/closure inputs after the
origin/main merge; it is not a new Lean replay or a full workspace diff.
A [fresh-union header rescan](reviews/ten-positive-80-coherent-rebuilt-closure/README.md)
reads all 1,765 selected project headers and reconstructs the same project and
outside reachability; an [independent audit](reviews/ten-positive-80-rebuilt-closure-independent/README.md)
checks the captured logs, objects and companions without replaying Lean. The
other 1,638 project source histories and outside-transitive ancestry remain
inherited, and the scan has no separately captured outer-process receipt.
The [historical warning inventory](reviews/ten-positive-80-warning-inventory/README.md)
identifies a further recorded policy at planned stage 13, but does not
pre-approve its output under the fresh provider. An [independent inventory review](reviews/ten-positive-80-warning-inventory-independent/README.md)
checks its source and evidence scope without treating it as a fresh-warning prediction.
Those
byte-matched records are not proven unique producer
origins. No replay is yet claimed. A
[staged-producer follow-up](reviews/ten-positive-80-staged-producer-audit/README.md)
matches seven previously unmatched fresh helper objects to multi-stage
receipts, while explicitly retaining the producer-time pin limitations and
24 remaining unmatched older batch objects. A
[base-10 decimal display](research/ten-positive-80-original-kernel-display/README.md)
uses ten distinct unknown names and the original coefficient tuple. Its
graph, payload and PDF checks are external, not a Lean file-binding theorem.
An [independent display audit](reviews/ten-positive-80-decimal-display-independent/README.md)
compares all rows against Lean source and JSON, the complete payloads and
extracted PDF text, without proving those file correspondences in Lean. A
[checked explicit-row theorem](research/ten-positive-80-explicit-rows-binding/README.md)
also identifies an explicitly listed 80-register Lean expression with the
graph output for arbitrary integer ports; the JSON/PDF and coefficient
correspondences in that packet remain external. An [independent row audit](reviews/ten-positive-80-displayed-rows-independent/README.md)
checks the arbitrary-port scope and selected graph object without replaying Lean.
A subsequent [explicit-row client](research/ten-positive-80-explicit-rows-binding/README.md#explicit-row-ipra-endpoints)
checks all four standard and equality-only iPRA derivability statements for
that same Lean row expression with the fixed symbolic ports and one positive
shift. An [independent source and receipt review](reviews/ten-positive-80-displayed-ipra-independent/README.md)
checks the four conclusions and selected direct providers without a Lean
replay. The client uses the selected 127-module rebuilt provider and inherits its
remaining ancestry limits; the printed constant and file correspondences are
still external.
A generic [scaled-from-unscaled Pell theorem](research/ten-positive-scaled-from-unscaled-prototype/README.md)
constructs the scaled interval at the same X,Y,r from explicit source
interval, power and size hypotheses. The generic result alone does not derive
its hypotheses from a 90 zero; later reverse graph and halt joins under
explicit symbolic assumptions are described below.
A [fresh scaled-witness join](research/ten-positive-scaled-witness-from-unscaled-prototype/README.md)
adds positive η′ and ζ′ for the scaled pair, explicitly distinct from the
unscaled source witnesses. This is still a conditional model theorem. A
[reverse-construction survey](reviews/ten-positive-90-to-80-reverse-plan/README.md)
maps the shared graph coordinates, distinct Pell bases, internal period lemma,
and outstanding carrier and provider obligations. A later [scaled strong-seed theorem](research/ten-positive-scaled-strong-seed-prototype/README.md)
uses the internal arbitrary-modulus Pell result to construct positive seed
indices and doubled coordinates for any positive c and τ. It is not yet
joined to a 90 zero or the remaining 80 carriers. A separate
[unbounded divisible-ordinate theorem](research/ten-positive-pell-ordinate-above-prototype/README.md)
chooses an internal divisible Pell index above any internal bound; it remains
to be used to establish the required carrier positivity. A
[strong-seed extension](research/ten-positive-scaled-strong-seed-above-prototype/README.md)
combines that bound with the doubled seed coordinates. An
[independent audit](reviews/ten-positive-scaled-strong-above-independent/README.md)
checks the selected receipts and notes the bound is on the index m, not
directly on i or f; it does not replay Lean. An
[independent receipt audit](reviews/ten-positive-scaled-reverse-and-halt-forward-independent/README.md)
checks the conditional forward halt, scaled-interval, fresh-witness and first
strong-seed results without replaying Lean.
A [generalized auxiliary-seed theorem](research/ten-positive-general-auxiliary-seed-prototype/README.md)
constructs positive auxiliary Pell witnesses for a supplied strong root under
explicit norm, divisibility and phase assumptions, including the essential
`c = ycoord(R,a)` identity. It does not itself assume a graph zero.
A [scaled auxiliary join](research/ten-positive-scaled-auxiliary-seed-prototype/README.md)
now combines the strong and auxiliary witnesses in one tuple and makes the
strong root f exceed any given internal bound. It retains explicit phase,
ordinate and positivity assumptions; graph and carrier binding remain open.
A [generic positive carrier quotient](research/ten-positive-scaled-kappa-generic-prototype/README.md)
derives the needed projection divisibility from `X=2^R` and `X<ycoord(R,a)`
without assuming a graph zero. Its hypotheses and the remaining transport
equation still need to be bound to the same source witnesses.
A [generic scaled offset](research/ten-positive-scaled-offset-generic-prototype/README.md)
constructs the natural μ² quotient of the first-Pell index residue without
an 80-zero hypothesis; it does not assert that quotient is positive.
A [reverse-start join](research/ten-positive-scaled-reverse-start-prototype/README.md)
combines the fresh scaled interval, positive first root, offset and projection
quotients at one X,Y,r under explicit unscaled source hypotheses. It still
does not establish those hypotheses from a 90 zero or a positive 80 valuation.
An [independent start audit](reviews/ten-positive-scaled-reverse-start-independent/README.md)
checks the shared tuple and distinguishes the unscaled `Y*(X+1)` Pell base
from the scaled `(μY)*(X+1)-1` base, without replaying Lean.
A [conditional positive carrier theorem](research/ten-positive-reverse-carrier-prototype/README.md)
uses the two quotients and an explicit `κ<f` bound to construct n>0 and prove
the signed carrier identity. It does not yet bind that identity to the actual
80 graph evaluation or prove its output zero. An [independent ingredient audit](reviews/ten-positive-reverse-carrier-ingredients-independent/README.md)
checks the selected receipts, assumptions and direct inputs without replaying Lean.
A [reverse cross identity](research/ten-positive-reverse-cross-prototype/README.md)
and [actual 80-output binding](research/ten-positive-80-reverse-output-parts-prototype/README.md)
show the selected output vanishes from explicit coherent scalar-part
equalities and the auxiliary norm. The positive valuation and those graph-part
equalities are still hypotheses to be constructed, not yet a reverse proof.
An [independent cross/output audit](reviews/ten-positive-reverse-cross-output-independent/README.md)
checks the selected receipts and exact hypothesis scope without replaying Lean.
A [coherent reverse-data join](research/ten-positive-scaled-reverse-data-prototype/README.md)
now assembles one fresh positive scaled tuple satisfying the first interval,
both quotient identities, strong/auxiliary norms and signed carrier parts,
under explicit unscaled interval, power, size and phase hypotheses. Its
transport inputs remain arbitrary; actual graph syntax and source-zero
binding were separate at that stage. An [independent reverse-data audit](reviews/ten-positive-scaled-reverse-data-independent/README.md)
checks the selected direct inputs and shared existential scope without
replaying Lean; I and ρ are not asserted positive.
A [conditional reverse-graph theorem](research/ten-positive-scaled-reverse-graph-prototype/README.md)
now binds the scalar parts to the actual selected 80 graph and constructs a
positive zero under explicit source interval, rank, power, size, phase and
transport hypotheses. It exports existence, not retained-coordinate equalities.
An [independent graph audit](reviews/ten-positive-scaled-reverse-graph-independent/README.md)
checks these premises and selected receipts without replaying Lean. Deriving
the hypotheses from an actual 90 zero remains open.
A [packing/seed adapter](research/ten-positive-packing-reverse-graph-prototype/README.md)
now derives the graph mask, rank, X, Y and transport bindings from one
coherent packing and seed tuple, yielding a positive 80 zero under its
explicit port, positivity, phase, power and size assumptions. This is an
author check; an [independent packing audit](reviews/ten-positive-packing-reverse-graph-independent/README.md)
checks its exact premises and direct providers without replaying Lean.
A [halt-to-80 join](research/ten-positive-packing-reverse-graph-prototype/HALT.md)
now obtains one packing and seed from the internal halt constructor and
derives the remaining phase and size assumptions, yielding a positive 80
zero under all four explicit model port equalities. In particular the kernel
port is the original symbolic `paramKernel rho`; this author check is not
yet an iPRA theorem or a binding of the distinct retained BFS payload. An
[independent halt-reverse audit](reviews/ten-positive-halt-reverse-graph-independent/README.md)
checks its selected providers and same packing/seed witness without replaying Lean.
A generic [positive ordinary-seed theorem](research/ten-positive-pell-positive-seed-prototype/README.md)
constructs the needed positive Pell coordinates from an explicit rank phase;
it has not yet been bound to the same source graph valuation.
A separate [receipt audit](reviews/direct-bfs-raw-column-positive-transport-independent/README.md)
records the coefficient-decoder import-pin gap and the positive transport
scope; it does not replay Lean.
A separate [canonical-bounds theorem](research/ten-positive-80-canonical-bounds-prototype/README.md)
proves `rank > 3*q` and `q^3 ∣ Y` under explicit beta and positivity bounds,
without assuming a graph zero. An [independent audit](reviews/ten-positive-80-carry-fresh-interval-independent/README.md)
checks nine selected carry and fresh-interval author receipts, without a Lean
replay. The full compact window, source graph zero and machine theorem are
not yet established.

A [signed-V orientation theorem](research/ten-positive-80-v-positive-prototype/README.md)
derives positivity of the 80 graph's signed `V` from an actual zero under
positive beta and low/high port bounds, without assuming beta oddness. The
rank phase follows under the symbolic fixed ports as described above; machine
decoding and the iPRA endpoint remain open.
After power recovery, an [unweighted projection](research/ten-positive-80-projection-product-prototype/UNWEIGHTED.md)
derives `H ∣ Kpos` directly from the Pell norm, without canceling `b` or the
power, and obtains a positive natural quotient under the same port bounds.
The [integral transport join](research/ten-positive-80-transport-integral-graph-prototype/README.md)
then derives a natural quotient for the actual signed transport under explicit
beta-size, oddness and low/high port assumptions, without assuming `Y` is
coprime to `b`. An [independent audit](reviews/ten-positive-80-integral-transport-independent/README.md)
checks the unweighted projection, cancellation and selected receipts without
replaying Lean. A [natural transport join](research/ten-positive-80-natural-transport-prototype/README.md)
uses the proven mask gap to recover the exact positive mask equation.
A [serialized-import preflight](research/ordinary12-sum-squares-endpoint-import-preflight/README.md)
and its [independent review](reviews/ordinary12-sum-squares-endpoint-import-preflight-independent/README.md)
find no member of the 425-module rebuild cone among the recorded selected-project
ancestors of the 94-operation model join. This does not authenticate inherited
package ancestry or replace a coherent compilation of the final client.

The earlier 94- and 95-operation compact graphs do not yet have a checked iPRA
endpoint. A separately checked
[generic positive-model adapter](research/ordinary12-ipra-bridge/positive-model-ipra-adapter-prototype/README.md)
was subsequently combined with the 90-operation graph using the guarded
rebuild described below. The symbolic coefficients are
also not formally bound to retained payload bytes or a PDF. In particular,
as documented in the [display boundary](research/ordinary12-ipra-bridge/positive-shift-display-boundary/README.md),
`equation12.pdf` displays a separate 26-variable graph, and `equation.pdf`
displays the separate 14-variable equation. The adapter's positive shift
substitutes `x + 1`; a different same-named function substitutes `x - 1`.
For the first symbolic port, a [checked byte-recipe theorem](research/ordinary12-ipra-bridge/compact44-retained-beta-byte-prototype/README.md)
now identifies beta with a simple little-endian base-256 digit list; an
external check separately matches that list to the retained compressed
payload. For the MC port, a [guarded author build](research/ordinary12-ipra-bridge/compact44-low-byte-assembly-attempt2/README.md)
now proves that a closed 73,759-entry Lean byte recipe decodes to the
symbolic low mask. A separate [shifted-MF reconstruction](research/ordinary12-ipra-bridge/compact44-mf-byte-assembly-prototype/README.md)
proves that a closed byte recipe decodes to beta plus the symbolic high mask,
with beta added once. A [four-port Lean theorem](research/ordinary12-ipra-bridge/compact44-four-port-byte-assembly2/README.md)
now joins closed beta, K, MC and shifted-MF byte recipes to the exact symbolic
tuple. External pinned checks compare recipe transcriptions with the retained
parent payloads; Lean does not yet establish those file or gzip
correspondences. A separate [all-model client](research/ordinary12-ipra-bridge/compact44-byte-ports-model-iff-prototype/README.md)
uses those naturally decoded recipes in the generated 95-gate Lean expression
and proves shifted zero iff internal machine halt in each IΣ₁ model. This is
not yet an internal iPRA derivation; its [source and selected-provider review](reviews/compact44-byte-ports-model-iff-source-review/README.md)
is not a fresh replay or a full ancestry audit. The supplement's missing
binding and payloads have been [restored from exact manifest-pinned sources](research/ordinary12-ipra-bridge/supplement-pinned-restoration/README.md),
and external checks establish the parent-to-supplement byte correspondence.
The Lean file/gzip and JSON transcriptions and PDF correspondence remain open. The
[serialized-import inventory](research/ordinary12-ipra-bridge/compact12-ipra-object-import-prototype/README.md)
also supports the initial 59-module rebuild within its scoped namespace,
without certifying all other project or package ancestry. A guarded
[15-stage author prefix](research/ordinary12-ipra-bridge/compact12-ipra-incremental-rebuild-merged-batch03/README.md)
has since compiled, but a broader serialized-import reverse-impact scan
finds a [425-module endpoint ancestor cone](research/ordinary12-ipra-bridge/compact12-ipra-expanded-cone-preflight/README.md): the original 59 omissions plus
366 affected nine-provider objects. The first 15 rebuilt stages have
unresolved affected ancestors and must be treated as provisional until
those predecessors and the stages themselves are rebuilt coherently. The
source files for the enlarged cone are identifiable; their historical
source-to-object origins remain incompletely authenticated. A fresh,
guarded [expanded-cone build](research/ordinary12-ipra-bridge/compact12-ipra-expanded-cone-rebuild-stage420/README.md)
has rebuilt all 425 selected modules. A missing declaration in a
historical provider required a checked local source repair at stage 276;
further source repairs were required at later stages, and inherited provider
freshness remains open. At stage 64 a warning-bearing
attempt was rejected; the minimal unused-argument correction was separately
re-pinned and checked. Later unchanged theorem interfaces required three
separately source-pinned, exact-warning baselines, with further baselines at
stages 197, 224, 263, 270 and 272 to preserve existing interfaces and at stages
250–251, 266 and 268 for source-pinned style warnings. Stage 95's initial
three-minute attempt timed out; a separately guarded longer retry passed.
The final 90-operation client has since passed the guarded author join described
above. A separately checked
[conditional adapter](research/ordinary12-ipra-bridge/positive-model-ipra-standard-adapter-prototype/README.md)
also supplies standard and equality-only iPRA conclusions for any positive
all-model bridge; it has now been joined to the 90-operation compact bridge in a coherent
build.

A read-only [current-base source survey](research/nine-variable-current-base-source-survey/README.md)
identifies 995 shared modules and a 217-module extension for both nine-variable
endpoints and the check client; the base records and sources were rehashed.
This is not a Lean rebuild or a package-transitive compatibility check. A
[bounded external-dependency probe](research/nine-variable-external-matrix-preflight/README.md)
resolved direct seeds and visited 64 serialized headers, but 199 frontier
modules remain; Matrix compatibility and full package reachability are still
unresolved. Its independent audit also identifies process-cleanup requirements
for any extended traversal. A [revised runner review](reviews/nine-variable-header-resume-prelaunch-v3-independent/README.md)
records passing synthetic controls but an unresolved numeric-PID reuse risk;
a separately reviewed process-handle prototype is not production-ready. No
continuation traversal has been launched.

The newly merged [nine-variable endpoint](Lean/DiophantineConsistency/IPRAExplicitZFCFinal.lean)
states native, standard and equality-only iPRA equivalences without hypotheses;
the separate [CURRENT2011 nine-variable endpoint](Lean/DiophantineConsistency/IPRANineCurrent.lean)
does the same for a different equation. Both have now passed a
[104-stage incremental author-side replay](reviews/nine-variable-ipra-complete-author-ledger/README.md)
on a historical provider; the endpoint packets retain the 15 CURRENT2011 and
four ExplicitZFC named axiom reports. A separate guarded peer has now also
completed all 104 stages. Its [aggregate audit](reviews/nine-variable-ipra-complete-peer-ledger/README.md)
records matching endpoint outputs and named reports but 20 differing object
hashes and 31 differing direct-input pairs, so this is not an exact
full-chain paired replay or a complete inherited-ancestry audit.
A [lightweight quartic bridge](research/nine-current-lightweight-quartic-probe/README.md),
[independently reviewed](reviews/nine-current-lightweight-quartic-independent/README.md),
now checks on a captured source-built provider while avoiding an unrelated
current14-specific square-sum dependency. It is a generic IΣ₁-model bridge,
not yet a fresh nine-variable encoding or iPRA endpoint.
A subsequent [20-stage Jones model build](research/nine-current-lightweight-jones-probe/README.md),
[independently audited](reviews/nine-current-lightweight-jones-independent/README.md),
checks the generic nine-coordinate Jones correspondence over that provider.
The [concrete current-equation client](research/nine-current-lightweight-endpoint-retry/README.md),
[independently audited](reviews/nine-current-lightweight-endpoint-independent/README.md),
now checks native and standard iPRA mapped-refutation endpoints and the mapped
Gödel–Gentzen standard endpoint, with five explicit axiom reports. Its nine
coordinates range over naturals including zero; no literal graph, operation
count, degree or file semantics is established by this client. A [symbolic
ring evaluator](research/nine-current-symbolic-ring-generic/README.md) and
[readable equation](research/nine-current-symbolic-ring-generic/EQUATION.md)
make the finite-sum/power recipe explicit; their [review](reviews/nine-current-symbolic-ring-independent/README.md)
checks the recorded theorem and transcription without claiming a Lean
Markdown or filesystem interpretation. An [external structural count](research/nine-current-seed-count-diagnostic/README.md),
[independently checked](reviews/nine-current-seed-count-independent/README.md),
finds 8,446,685 nodes on each natural split and 16,893,385 quartic witnesses.
These are source-structure counts, not a Lean numerical equality or a count
of operations in the resulting nine-variable equation.
A later [unique-namespace Jones client](research/nine-current-fresh-jones-client/README.md)
and [endpoint](research/nine-current-fresh-endpoint/README.md) avoid the
alternate provider's duplicate names; their [independent endpoint review](reviews/nine-current-fresh-endpoint-independent/README.md)
checks the theorem and recorded source/provider scope. A separate [ring
client](research/nine-current-fresh-symbolic-ring/README.md) checks the
finite-sum formula for that unique-namespace expression.
A [sharing-aware quartic seed candidate](research/nine-sharing-quartic67-candidate/README.md)
compiles the current 67/94 graph into 97 quadratic residuals with 110 natural
witnesses, compared with the tree compiler's externally counted 16,893,385.
Its [independent review](reviews/nine-sharing-quartic67-independent/README.md)
checks every gate identity, degree bound and guard externally. The all-model
zero bridge, Lean normalization and degree proofs, and new Jones/iPRA endpoint
remain open; the count does not describe the final nine-variable graph.
A further [affine-inlined seed candidate](research/nine-sharing-quartic65-59-candidate/README.md),
[independently audited](reviews/nine-sharing-quartic65-59-independent/README.md),
works directly from the current 65-gate graph. It has 59 natural witnesses
and 46 quadratic residuals; the first residual is nonzero at zero witnesses,
so its normalization needs no separate guard. These are external finite
checks. Its Lean degree and normalization proofs, all-model zero bridge and
Jones/iPRA endpoint remain open, and no final graph size is asserted.
An [explicit Lean source draft](research/nine-sharing-seed59-lean-draft/README.md)
and [independent transcription review](reviews/nine-sharing-seed59-lean-draft-independent/README.md)
cover the 46 residual expressions, but the draft has not been compiled and
its tentative degree and normalization proofs are not yet checked.
A [delayed-materialization seed](research/nine-sharing-quartic65-54-candidate/README.md)
reduces the same 65-gate source to 54 natural witnesses and 41 quadratic
residuals, by leaving selected quadratic intermediates inlined. Its [independent
audit](reviews/nine-sharing-quartic65-54-independent/README.md) checks every
gate identity, exact fixed-byte ports, residual degree and normalization
externally. The 54-witness Lean model bridge, degree and normalization proofs,
and Jones/iPRA endpoint remain open; this is not a minimality or final graph
size claim.
The corresponding [Lean source draft](research/nine-sharing-seed54-lean-draft/README.md)
has an [independent residual transcription audit](reviews/nine-sharing-seed54-lean-draft-independent/README.md),
but its tentative theorems have not been compiled.
A [bounded cut search](research/nine-sharing-quartic65-cut-search/README.md)
subsequently produced a [52-witness seed candidate](research/nine-sharing-quartic65-52-candidate/README.md)
with 39 quadratic residuals. Its [independent audit](reviews/nine-sharing-quartic65-52-independent/README.md)
checks the exact signed-pair identities, degree bound, fixed ports and
normalization externally. This is not a minimum, Lean model bridge or new
Jones/iPRA endpoint.
Its [Lean transcription draft](research/nine-sharing-seed52-lean-draft/README.md)
has an [independent source-only audit](reviews/nine-sharing-seed52-lean-draft-independent/README.md);
the tentative theorems remain uncompiled.
A [five-norm seed candidate](research/nine-sharing-quartic65-norm38-candidate/README.md)
uses the existing positive-domain norm characterization in place of the
65-gate product finalizer. An [independent finite audit](reviews/nine-sharing-quartic65-norm38-independent/README.md)
checks 38 natural witnesses, 29 quadratic residuals, the fixed bytes and the
scaled-strong-norm identity. This count is conditional on a Lean bridge using
the norm theorem's ordered-model hypotheses and natural representatives for
all four ports; that bridge, degree and normalization proofs, and Jones/iPRA
endpoint have not yet been established.
The 38-witness [Lean seed draft](research/nine-sharing-seed38-lean-draft/README.md)
and [natural witness constructor](research/nine-sharing-forward38-draft/README.md)
have separate source-only [residual](reviews/nine-sharing-seed38-lean-draft-independent/README.md)
and [constructor](reviews/nine-sharing-forward38-draft-independent/README.md)
audits; neither draft has been compiled or supplies the model bridge.
An [uncompiled 38-witness model-bridge draft](research/nine-sharing-norm38-model-bridge-draft/README.md)
and [independent symbolic alignment review](reviews/nine-sharing-norm38-model-bridge-draft-independent/README.md)
match its static assignment, all 60 graph gates and 29 residuals externally;
the Lean trace, source evaluation, port casts and theorem transfer remain open.
An [uncompiled slot-extraction draft](research/nine-sharing-norm38-slot-extraction-draft/README.md),
[independently inspected](reviews/nine-sharing-norm38-slot-extraction-independent/README.md),
maps the 29 vanishing seed residuals to the static gate and five norm
conditions. Its [guarded Lean attempt](research/nine-sharing-norm38-slot-extraction-check/README.md),
[independently audited](reviews/nine-sharing-norm38-slot-extraction-terminal-independent/README.md),
timed out after reporting unresolved `Fin.cons` goals; no extraction theorem
was produced. The subsequent graph bridge also remains open.
A [single-slot diagnostic](research/nine-sharing-norm38-slot00-retry02/README.md),
[independently audited](reviews/nine-sharing-norm38-slot00-terminal-independent/README.md),
then checked the first residual identity after explicit finite-index rewrites;
the other 28 identities and their assembly remain unproved.
A [batched check](research/nine-sharing-norm38-slots-batched-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-slots-batched-terminal-independent/README.md),
subsequently compiled slots 0–5 before group 02 failed on unsimplified model
numeral casts. The later slots and final assembly were not checked.
A [numeral-cast retry](research/nine-sharing-norm38-slots-batched-retry01/README.md),
[independently audited](reviews/nine-sharing-norm38-slots-batched-retry01-terminal-independent/README.md),
compiled all 29 individual conditional identities. Its final assembly timed
out without output, so no `seed_zero_static` theorem is yet established.
An [isolated indexed-residual client](research/nine-sharing-norm38-each-slot-retry01/README.md),
[independently audited](reviews/nine-sharing-norm38-each-slot-terminal-independent/README.md),
subsequently checked that a model seed zero makes every one of the 29 literal
residual evaluations zero. The gate/norm assembly remains separate.
An [uncompiled five-norm assembly draft](research/nine-sharing-norm38-five-norms-draft/README.md),
[independently inspected](reviews/nine-sharing-norm38-five-norms-independent/README.md),
isolates the five terminal conditions, assuming the pending indexed residual
zero theorem; no delta cancellation is needed for this part.
A [producer-guarded client](research/nine-sharing-norm38-five-norms-check-v2/README.md),
[independently audited](reviews/nine-sharing-norm38-five-norms-v2-terminal-independent/README.md),
now checks that a seed zero implies all five static norm targets under the
IΣ₁-model and four port-cast hypotheses. Static gate recovery and the source
graph bridge remain separate.
A [gate-batch build](research/nine-sharing-norm38-gates-batched-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-gates-batched-terminal-independent/README.md),
compiled all 60 individual conditional gate constraints. Its final `gatesHold`
assembly failed on an omitted trivial conjunct, so the conjunction and source
graph bridge remain open.
A [corrected assembly](research/nine-sharing-norm38-gates-assembly-retry/README.md),
[independently audited](reviews/nine-sharing-norm38-gates-assembly-terminal-independent/README.md),
then checked seed-zero implies `gatesHold` under the same model and port-cast
hypotheses. The concrete source-graph and reverse-direction bridges remain open.
A [one-way reference-graph draft](research/nine-sharing-norm38-reference-draft/README.md),
[independently inspected](reviews/nine-sharing-norm38-reference-independent/README.md),
proposes recovering the original 65-gate zero from those static conditions;
the source topology, port casts and proof scripts remain unchecked by Lean.
A [conditional reference client](research/nine-sharing-norm38-reference-static-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-static-terminal-independent/README.md),
hit Lean's interpreter memory limit before producing an object; its dependency
scan alone does not establish the combined import or the concrete bridge.
A [smaller reference-base retry](research/nine-sharing-norm38-reference-base-retry02/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-base-terminal-independent/README.md),
then checked topology of the actual 60-gate list from its 21 initial nodes.
Reference gate equations, carrier fields and the model bridge remain open.
A [batched reference-gate build](research/nine-sharing-norm38-reference-gates-batched-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-gates-batched-terminal-independent/README.md),
subsequently checked all 60 reference equations and their universal assembly
over arbitrary commutative rings. Initial static/reference agreement and the
resulting source-equation bridge remain open.
An [unsplit initial-agreement attempt](research/nine-sharing-norm38-reference-initial-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-initial-timeout-terminal-independent/README.md),
timed out without producing a Lean object or axiom report.
A [split initial-agreement build](research/nine-sharing-norm38-reference-initial-split-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-initial-split-terminal-independent/README.md),
subsequently recorded successful Lean scans and compiles for all eight stages
and the initial-agreement axiom report. The author's observed PASS output did
not retain a numeric outer exit; no such exit is inferred. A subsequent
[terminal-agreement client](research/nine-sharing-norm38-reference-terminals-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-terminals-terminal-independent/README.md),
checks that the static gate constraints identify all six required terminal
values with their reference nodes in IΣ₁ models. Its author observed outer
exit 0; the inherited initial producer's numeric outer exit remains uncaptured.
A later checked composition derives the carrier zero, and a generic-port
client translates it to source-expression zero under explicit cast hypotheses.
The reverse source/seed construction remains separate.
A [separate field client](research/nine-sharing-norm38-reference-fields01-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-fields01-terminal-independent/README.md),
checks that reference nodes 61 and 44 equal the original P and Q fields over
any commutative ring. The other fields and graph/source bridge remain open.
Separate [U/W](research/nine-sharing-norm38-reference-fields02-check/README.md)
and [Z/delta](research/nine-sharing-norm38-reference-fields03-check/README.md)
clients both hit the interpreter memory limit before producing objects; their
[failure evidence](reviews/nine-sharing-norm38-reference-fields02-03-terminal-independent/README.md)
was independently audited.
Subsequent isolated [W](research/nine-sharing-norm38-reference-w-check/README.md)
and [delta](research/nine-sharing-norm38-reference-delta-check/README.md)
clients compiled; their [independent audit](reviews/nine-sharing-norm38-reference-w-delta-terminal-independent/README.md)
checks both provider routes and axiom reports. The U and Z field identities
remain open.
A [factored U-edge client](research/nine-sharing-norm38-reference-u-edges-retry01/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-u-edges-terminal-independent/README.md),
checks three reference DAG edge identities after a bounded recursion-depth
adjustment. These support but do not establish the U field identity.
A [factored field client](research/nine-sharing-norm38-reference-u-factored-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-u-factored-terminal-independent/README.md),
then checked the V, S and U reference projections over any commutative ring.
A [factored Z client](research/nine-sharing-norm38-reference-z-factored-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-z-factored-terminal-independent/README.md),
also checks the last of the six needed reference-field projections. Their
combination and the graph/source bridge remain open.
A [two-stage combination attempt](research/nine-sharing-norm38-reference-fields-combine-check/README.md),
[independently audited](reviews/nine-sharing-norm38-reference-fields-combine-terminal-independent/README.md),
compiled the six-field conjunction. Its following conditional Carrier65
implication failed on a local `let` rewrite and was not accepted.
A [qualified-name retry](research/nine-sharing-norm38-static-carrier-retry02/README.md),
[independently audited](reviews/nine-sharing-norm38-static-carrier-retry02-terminal-independent/README.md),
then checked that agreement of the six static terminals with their reference
nodes, together with the five static norms, implies a Carrier65 zero in an
IΣ₁ model. A later client checks the terminal-agreement hypotheses from the
static gate constraints. A [composition client](research/nine-sharing-norm38-static-carrier-compose-check/README.md),
[independently audited](reviews/nine-sharing-norm38-static-carrier-compose-terminal-independent/README.md),
then checks that the static gates and five norms imply a Carrier65 zero at
the same shifted witness coordinates. A [generic-port client](research/nine-sharing-norm38-static-source-check/README.md),
[independently audited](reviews/nine-sharing-norm38-static-source-terminal-independent/README.md),
translates this to source-expression zero under four explicit model port casts.
The source-to-seed construction remains open; the initial-agreement producer's
numeric outer exit remains uncaptured.
A [forward-bridge draft](research/nine-sharing-norm38-forward-bridge-draft/README.md),
[independently inspected](reviews/nine-sharing-norm38-forward-bridge-independent/README.md),
proposes constructing seed witnesses from an original zero under explicit
port-cast and positivity hypotheses; this direction is also uncompiled.
Adapted [five-norm and source-to-seed drafts](research/nine-sharing-norm38-forward-five-norms-draft/README.md)
have passed a [source review](reviews/nine-sharing-norm38-forward-five-norms-draft-independent/README.md).
A [two-stage check](research/nine-sharing-norm38-forward-source-check/README.md),
[independently audited](reviews/nine-sharing-norm38-forward-source-terminal-independent/README.md),
compiled the five-norm theorem for the generated witnesses, but its subsequent
source-zero-to-seed stage timed out. The final whole-run provider recheck did
not run, and no source-to-seed theorem was produced.
A [staged retry](research/nine-sharing-norm38-source-to-seed-staged/README.md),
[independently audited](reviews/nine-sharing-norm38-source-to-seed-staged-terminal-independent/README.md),
compiled the source-zero-to-carrier-zero step, but the next model unit-norm
extraction timed out without output or an object. Its final composition and
whole-run provider recheck did not run.
A [further norm split](research/nine-sharing-norm38-unit-norms-split/README.md),
[independently audited](reviews/nine-sharing-norm38-unit-norms-split-terminal-independent/README.md),
also timed out without output on the first, generic-input stage; its shifted
stage and final survey were not reached. The timeout's cause is not known.
A [fixed-current-port norm client](research/nine-sharing-norm38-fixed-port-norms/README.md),
[independently audited](reviews/nine-sharing-norm38-fixed-port-norms-terminal-independent/README.md),
subsequently checked that a Carrier65 zero gives all five unit norms for
positive ring inputs at the current symbolic ports. It uses the local
irreducibility setup of an earlier checked completion. The source-to-seed
composition has since been checked by a [fixed-current client](research/nine-sharing-norm38-current-source-to-seed/README.md),
[independently audited](reviews/nine-sharing-norm38-current-source-to-seed-terminal-independent/README.md):
given the four explicit model port casts, it constructs a 38-witness seed zero
from a source-expression zero at shifted inputs. A [four-cast specialization](research/nine-sharing-norm38-current-source-cast-instantiation/README.md),
[independently audited](reviews/nine-sharing-norm38-current-source-cast-instantiation-terminal-independent/README.md),
then checks this construction for the actual current model ports without a
cast hypothesis. A [conditional existential composition](research/nine-sharing-norm38-current-existential-iff-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-current-existential-iff-terminal-independent/README.md),
checks both seed/source and nine-variable/source existential equivalences
under an explicit universal port-cast assumption. A [cast-free composition](research/nine-sharing-norm38-current-castfree-iff-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-current-castfree-iff-terminal-independent/README.md),
then checks both equivalences in IΣ₁ models for the actual current symbolic
ports and shifted source coordinates.
An [iPRA endpoint draft](research/nine-sharing-norm38-ipra-endpoint-draft/README.md)
has passed a [source-only review](reviews/nine-sharing-norm38-ipra-endpoint-draft-independent/README.md);
it follows the existing all-model bridge and native/standard transfer pattern.
Its cast-free provider and a [guarded endpoint client](research/nine-sharing-norm38-ipra-endpoint-check/README.md)
have since compiled and passed an [independent terminal audit](reviews/nine-sharing-norm38-ipra-endpoint-terminal-frontier-independent/README.md).
A [forward-constructor gate build](research/nine-sharing-norm38-forward-gates-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-forward-gates-terminal-independent/README.md),
checks all 60 gate conditions and their conjunction for the generated witness
assignment over a commutative semiring mapped into a ring. It does not yet
establish the five norms or the seed-zero conclusion.
A [prefix client](research/nine-sharing-norm38-forward-prefix-check/README.md),
[independently audited](reviews/nine-sharing-norm38-forward-prefix-terminal-independent/README.md),
also checks that the first fourteen constructed witnesses equal the original
inputs over any commutative semiring.
A [static-conditions-to-seed attempt](research/nine-sharing-norm38-static-to-seed-check/README.md),
[independently audited](reviews/nine-sharing-norm38-static-to-seed-terminal-independent/README.md),
failed at the final list-index identification and produced no theorem.
A [targeted retry](research/nine-sharing-norm38-static-to-seed-retry01/README.md),
[independently audited](reviews/nine-sharing-norm38-static-to-seed-retry01-terminal-independent/README.md),
then checked that static gate and norm conditions imply a seed zero under the
IΣ₁-model and four port-cast hypotheses. Source correspondence remains open.
A [combined client](research/nine-sharing-norm38-seed-static-iff-check/README.md),
[independently audited](reviews/nine-sharing-norm38-seed-static-iff-terminal-independent/README.md),
checks the same-valuation biconditional between seed zero and the conjunction
of static gates and norms under those hypotheses. It does not yet relate them
to Carrier65 or prove an iPRA endpoint.
A [seed-to-source composition](research/nine-sharing-norm38-seed-source-composition-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-seed-source-composition-terminal-independent/README.md),
subsequently checks that a seed zero gives a source-expression zero at the
same shifted witness coordinates under the four generic port-cast assumptions.
A [concrete-port specialization](research/nine-sharing-norm38-current-seed-source-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-current-seed-source-terminal-independent/README.md),
then discharges those casts using the four separately checked current-port
projections, without expanding the coefficients. The converse and iPRA transfer
remain separate.
A [current-port specialization attempt](research/nine-sharing-norm38-current-ports-check/README.md),
[independently audited](reviews/nine-sharing-norm38-current-ports-terminal-independent/README.md),
hit Lean's kernel memory limit in the four-cast proof. Its failed axiom reports
are not proof evidence; actual model-port casts remain open.
A [split-port check](research/nine-sharing-norm38-current-ports-split-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-current-ports-split-terminal-independent/README.md),
then checked all four individual casts, but the universal `Fin 4` assembly
again hit the kernel memory limit and the specialization did not run.
A further [abstract assembly retry](research/nine-sharing-norm38-current-ports-abstract-retry/README.md),
[independently audited](reviews/nine-sharing-norm38-current-ports-abstract-terminal-independent/README.md),
checked a generic finite-function lemma but still hit kernel memory when
instantiated with the concrete ports; the universal cast remains open.
A [port-parametric client](research/nine-sharing-norm38-four-variable-ports-check/README.md),
[independently audited](reviews/nine-sharing-norm38-four-variable-ports-terminal-independent/README.md),
nevertheless checks the seed/static equivalence from four separate pointwise
cast hypotheses without expanding the concrete coefficients. It does not by
itself instantiate those hypotheses at the actual current ports.
A [direct four-cast client](research/nine-sharing-norm38-current-four-cast-instantiation-check/README.md),
[independently audited](reviews/nine-sharing-norm38-current-four-cast-terminal-independent/README.md),
then checked that instantiation and the same-valuation seed/static equivalence
at the actual symbolic current tuple, without constructing the memory-heavy
universal cast. The source equation bridge and iPRA endpoint remain open.
A [prepared six-stage source check](research/nine-sharing-norm38-check-sequence/README.md)
has passed a [no-Lean preflight and independent runner review](reviews/nine-sharing-norm38-check-sequence-independent/README.md).
The first run failed on unavailable update-lemma names. A [corrected retry](research/nine-sharing-norm38-check-retry01/README.md),
[independently audited](reviews/nine-sharing-norm38-terminal-independent/README.md),
compiled the generic gate algebra and forward-constructor definition before
the seed module timed out; it proved no seed or model bridge theorem.
A [split build](research/nine-sharing-seed38-split-draft/README.md),
[independently audited](reviews/nine-sharing-seed38-split-terminal-independent/README.md),
subsequently checked the 38-seed syntax and its normalization for any positive
first port and arbitrary distinguished input. Its separate weighted-degree
proof failed with unsolved goals; the polynomial-degree theorem and remaining
model stages did not run.
A [targeted weighted-degree retry](research/nine-sharing-seed38-weighted-retry/README.md),
[independently audited](reviews/nine-sharing-seed38-weighted-terminal-independent/README.md),
then passed all ten stages. It checks total degree at most four, normalization
assuming a positive first port, and equivalence between seed zero and vanishing
of its 29 residuals in the indicated IΣ₁ models. It does not yet identify
those residuals with the current graph, instantiate the actual port, or prove
the Jones/iPRA endpoint; no axiom reports were captured in this build.
A [current-port Jones client](research/nine-sharing-seed38-current-jones-retry01/README.md),
[independently audited](reviews/nine-sharing-seed38-current-jones-terminal-independent/README.md),
then checked positivity, degree, normalization and the all-model equivalence
between the nine-natural-variable expression's zero and this 38-witness seed
at input one. It does not supply the seed/current-equation bridge or an iPRA
consistency endpoint.
A [Jones/static client](research/nine-sharing-norm38-current-jones-static-check-v2/README.md),
[independently audited](reviews/nine-sharing-norm38-current-jones-static-v2-terminal-independent/README.md),
checks that the nine-natural-variable expression has a zero iff some
38-coordinate valuation satisfies the current static conditions in each
indicated IΣ₁ model. A [one-way Jones/source client](research/nine-sharing-norm38-current-nine-source-draft/README.md),
[independently audited](reviews/nine-sharing-norm38-current-nine-source-terminal-independent/README.md),
then checks that a zero of this expression yields a zero of the current source
expression at the shifted first fourteen seed coordinates. The later cast-free
equivalence and iPRA endpoint are described above.
A separate [conditional composition draft](research/nine-sharing-norm38-compose-draft/README.md),
[independently inspected](reviews/nine-sharing-norm38-compose-draft-independent/README.md),
assembles the prospective seed/current equivalence from explicit extraction
and construction hypotheses. Those hypotheses, the provider route and the
draft's Lean elaboration remain unverified.
A [33-witness sign-compressed variant](research/nine-sharing-quartic65-sign33-candidate/README.md),
[independently audited](reviews/nine-sharing-quartic65-sign33-independent/README.md),
has 24 quadratic residuals. Its forward construction requires five sign
implications for every relevant model solution, with nontrivial port and
natural-subtraction transports; these remain unproved. It is therefore a
conditional candidate, not a completed reduction or iPRA endpoint.
A [generated Lean syntax draft](research/nine-sharing-sign33-seed-syntax-draft/README.md),
[independently source-audited](reviews/nine-sharing-sign33-seed-syntax-frontier-independent/README.md),
matches the 24 external residual ASTs and their Fin34 coordinate convention.
A [syntax-only Lean check](research/nine-sharing-sign33-seed-syntax-check/README.md),
[independently audited](reviews/nine-sharing-sign33-seed-syntax-terminal-frontier-independent/README.md),
then compiled those definitions. The JSON comparison remains external, and no
source-zero bridge or iPRA endpoint for this candidate follows yet.
A [normalization and degree build](research/nine-sharing-sign33-seed-degree-normalize-check/README.md),
[independently audited](reviews/nine-sharing-sign33-seed-degree-normalize-terminal-frontier-independent/README.md),
then checked total degree at most four and the required normalization under
the stated positive first-port assumption. Its compile recorded two
unused-simp warnings. This is not an exact degree or a source-zero bridge.
A [generic square-sum client](research/nine-sharing-sign33-seed-squares-check/README.md),
[independently audited](reviews/nine-sharing-sign33-seed-squares-terminal-frontier-independent/README.md),
checks that a 33-seed zero is equivalent to all 24 residuals vanishing at the
same valuation, for arbitrary symbolic integer ports in the indicated IΣ₁
models. It does not identify those residuals with the concrete source gates.
A [first residual-to-cut attempt](research/nine-sharing-sign33-first-cut-check/README.md),
[independently audited](reviews/nine-sharing-sign33-first-cut-terminal-frontier-independent/README.md),
failed on a list-membership proof after the first declaration's clean axiom
report; the failed module produced no object and its second `sorryAx` report
is not proof evidence.
A [membership-term retry](research/nine-sharing-sign33-first-cut-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-first-cut-retry01-terminal-frontier-independent/README.md),
then checks the first `q²` cut under the stated port-0 cast and the same
seed valuation. The other 23 residual links remain separate.
A [24-row batch inventory](research/nine-sharing-sign33-residual-batch-plan/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch-plan-frontier-independent/README.md),
records the residual order, syntactically occurring ports, signed-cut
orientations and Fin34-to-Fin33 positions for a proposed bounded proof. It
is an external inventory, not a proof of minimal casts or graph equivalence.
A [first three-row residual client](research/nine-sharing-sign33-residual-batch00-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch00-terminal-frontier-independent/README.md),
checks the `q²`, `q³` and `X` cut identities at one seed-zero valuation under
the stated port-0 cast. The other 21 residual links remain separate.
A [second residual client](research/nine-sharing-sign33-residual-batch01-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch01-terminal-frontier-independent/README.md),
checks the `Y`, `E` and `kY` cut identities at the same kind of valuation
without port-cast hypotheses. Eighteen residual links remain separate.
A [third residual client](research/nine-sharing-sign33-residual-batch02-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch02-terminal-frontier-independent/README.md),
checks the `ell`, `Delta` and main-root cuts without port casts. Its compile
records five unused-simp warnings; 15 residual links remain separate.
A [fourth residual client](research/nine-sharing-sign33-residual-batch03-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch03-terminal-frontier-independent/README.md),
checks two more cuts and the first norm, again without port casts. Its compile
records three unused-simp warnings; 12 residual links remain separate.
A [fifth residual client](research/nine-sharing-sign33-residual-batch04-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch04-terminal-frontier-independent/README.md),
checks the positive gap/tau cuts and next norm under the stated port-0,
port-2 and port-3 casts. Its source header incorrectly claims no casts; the
packet records the erratum. One unused-simp warning remains, and nine
residual links are still separate.
A [sixth residual client](research/nine-sharing-sign33-residual-batch05-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch05-terminal-frontier-independent/README.md),
checks the transport relation, `f²` and positive `cT−r` cut. Its combined
theorem assumes all four port casts; six residual links remain separate.
A [seventh residual client](research/nine-sharing-sign33-residual-batch06-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch06-terminal-frontier-independent/README.md),
checks the positive `V`, normalized `S` and `S²` cuts without port casts.
Its compile records three unused-simp warnings; three residual links remain.
An [eighth residual client](research/nine-sharing-sign33-residual-batch07-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-batch07-terminal-frontier-independent/README.md),
checks the negative-oriented `y²−V²` cut and final two norms without port
casts. Its compile records three unused-simp warnings. All 24 row consequences
are now checked separately. An [eight-batch assembly](research/nine-sharing-sign33-residual-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-assembly-terminal-frontier-independent/README.md),
then checks that a seed zero implies all 24 grouped conditions at the same
valuation under all four port casts. A [nine-stage converse](research/nine-sharing-sign33-residual-converse-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-converse-terminal-frontier-independent/README.md),
checks the reverse implication under the same hypotheses. Its group logs
contain 24 unused cast-variable warnings; the final stage has none. An
[iff composition](research/nine-sharing-sign33-residual-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign33-residual-iff-terminal-frontier-independent/README.md),
then checks the biconditional at the same valuation under those casts. The
source graph bridge and iPRA transfer remain separate.
A [33-to-38 coordinate lift](research/nine-sharing-sign33-lift38-check/README.md),
[independently audited](reviews/nine-sharing-sign33-lift38-terminal-frontier-independent/README.md),
checks the input prefix, signed slots and signed-value extraction. It does not
prove the lifted assignment satisfies the 38-seed componentwise gates: those
conditions are stronger than the signed-value equalities available here.
Ring-value gate replay requires a separate proof. Its compile records two
unused-section-variable warnings.
A [conditional double-topology client](research/nine-sharing-sign33-ring-topology-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-topology-terminal-frontier-independent/README.md),
checks agreement of a ring-value assignment and reference on completed nodes
when both satisfy the same topological gate equations. A [first gate client](research/nine-sharing-sign33-ring-gates00-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates00-terminal-frontier-independent/README.md),
checks ring-value gate targets 21–23 from the lifted valuation and static
conditions. A [second gate client](research/nine-sharing-sign33-ring-gates01-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates01-terminal-frontier-independent/README.md),
checks targets 24–26 under the same grouped conditions. A [third gate client](research/nine-sharing-sign33-ring-gates02-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates02-terminal-frontier-independent/README.md),
checks targets 27–29; its compile records one unused-simp warning.
A [six-gate client](research/nine-sharing-sign33-ring-gates03-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates03-terminal-frontier-independent/README.md),
checks targets 30–35; its compile records five unused-simp warnings. A [further
six-gate client](research/nine-sharing-sign33-ring-gates04-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates04-terminal-frontier-independent/README.md),
checks targets 36–41; its compile records two unused-simp warnings. Another
[six-gate client](research/nine-sharing-sign33-ring-gates05-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates05-terminal-frontier-independent/README.md),
checks targets 42–47; its compile records 15 simp/tactic linter warnings. A
[signed-gap client](research/nine-sharing-sign33-ring-gates06-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates06-terminal-frontier-independent/README.md),
checks targets 48–53, including the gap equality at the ring-value level. Its
compile records 18 simp/tactic warnings. A [signed-tau client](research/nine-sharing-sign33-ring-gates07-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates07-terminal-frontier-independent/README.md),
checks targets 54–59, including the tau equality at the ring-value level. Its
compile records 17 simp/tactic warnings. An [inline-gate client](research/nine-sharing-sign33-ring-gates08-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates08-terminal-frontier-independent/README.md),
checks targets 60–65 and records 17 simp/tactic warnings. A [further signed
client](research/nine-sharing-sign33-ring-gates09-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates09-terminal-frontier-independent/README.md),
checks targets 66–71 and records ten simp/tactic warnings. A [fifth signed-cut
client](research/nine-sharing-sign33-ring-gates10-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates10-terminal-frontier-independent/README.md),
checks targets 72–77, including the negative fifth-pair orientation. Its compile
records 12 simp/tactic warnings. The [final gate client](research/nine-sharing-sign33-ring-gates11-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates11-terminal-frontier-independent/README.md),
checks targets 78–80 and records ten simp/tactic warnings; its unchanged source
header incorrectly says six equations rather than three. All 60 individual
gate equations are now checked under their stated hypotheses. A [gate assembly](research/nine-sharing-sign33-ring-gates-assembly-check/README.md),
[independently audited](reviews/nine-sharing-sign33-ring-gates-assembly-terminal-frontier-independent/README.md),
checks that `AllCuts` implies all 60 ring-value gate equations for the same
lifted valuation; its compile records two unused-simp warnings. A [five-norm
client](research/nine-sharing-sign33-five-norms-check/README.md),
[independently audited](reviews/nine-sharing-sign33-five-norms-terminal-frontier-independent/README.md),
checks that the same `AllCuts` hypothesis implies the five ring-value norms
for that lift. Its individual stages record 17 warnings; the assembly has none.
A [replay-to-source-value client](research/nine-sharing-sign33-lift-source-value-check/README.md),
[independently audited](reviews/nine-sharing-sign33-lift-source-value-terminal-frontier-independent/README.md),
then checks that `AllCuts` implies zero `Carrier65` value at the corresponding
shifted inputs and model ports. A [source-syntax client](research/nine-sharing-sign33-allcuts-source-check/README.md),
[independently audited](reviews/nine-sharing-sign33-allcuts-source-terminal-frontier-independent/README.md),
transfers this implication to the source expression under four explicit port
casts and the shifted coordinates. A [two-stage seed composition attempt](research/nine-sharing-sign33-seed-current-source-check/README.md),
[independently audited](reviews/nine-sharing-sign33-seed-current-source-failure-frontier-independent/README.md),
compiled the generic seed-zero implication, but the current-port stage failed
with a Lean interpreter memory exception under `-M2800`; it produced no
current-port object. A [factored retry](research/nine-sharing-sign33-seed-current-source-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-seed-current-source-retry01-terminal-frontier-independent/README.md),
then checks that current-port 33-seed zero implies source-expression zero at
the same shifted inputs. A [forward constructor client](research/nine-sharing-sign33-forward-constructor-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-constructor-terminal-frontier-independent/README.md),
checks coordinate projections for a 33-witness vector built from the 38-seed
positive cuts and five supplied signed representatives. It does not yet prove
the required `AllCuts` conditions or seed zero. A [first forward-cut client](research/nine-sharing-sign33-forward-group00-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-group00-terminal-frontier-independent/README.md),
checks its first three cut equations for arbitrary representatives; its compile
records five unused-simp warnings. A [second forward-cut client](research/nine-sharing-sign33-forward-group01-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-group01-terminal-frontier-independent/README.md),
checks the next three positive cuts under the same conditions. The source-zero
witness construction remains incomplete. A [third forward-cut client](research/nine-sharing-sign33-forward-group02-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-group02-terminal-frontier-independent/README.md),
checks the next three positive cuts for arbitrary representatives. The inherited
initial-stage numeric outer exit remains uncaptured. A [fourth positive-cut
client](research/nine-sharing-sign33-forward-group03-positive-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-group03-positive-terminal-frontier-independent/README.md),
checks the two positive cuts in group 03; its source-dependent norm is excluded.
A [late positive-cut client](research/nine-sharing-sign33-forward-late-positive-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-late-positive-terminal-frontier-independent/README.md),
checks `f²` and the normalized `S` and `S²` cuts. The signed fields and five
source-dependent constructor norms remain separate. A [core-norm extraction](research/nine-sharing-sign33-current-core-norms-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-core-norms-terminal-frontier-independent/README.md),
checks that current source zero yields the five corresponding core norms;
matching them to the constructed witness coordinates remains to be proved. A
[natural-source bridge](research/nine-sharing-sign33-current-natural-core-norms-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-natural-core-norms-terminal-frontier-independent/README.md),
applies the checked positive-shift equivalence to obtain those five core norms
from zero of the natural source expression.
A [conditional forward-gap client](research/nine-sharing-sign33-forward-gap-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-gap-terminal-frontier-independent/README.md),
checks the constructor's gap field assuming the corresponding core
representative equation. It records four simp/tactic warnings and does not
itself construct the representative from source zero. A [current-source gap
composition](research/nine-sharing-sign33-current-forward-gap-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-forward-gap-terminal-frontier-independent/README.md),
then supplies five representatives and the constructor gap field under source
zero and an explicit universal current-port cast. Four other representative
equalities and the remaining constructor conditions still need to be applied.
A [conditional forward-tau client](research/nine-sharing-sign33-forward-tau-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-tau-terminal-frontier-independent/README.md),
checks the constructor's tau field from the generic gap and tau representative
equalities; it records two warnings and does not supply those hypotheses. A
[conditional inner-cut client](research/nine-sharing-sign33-forward-inner-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-inner-terminal-frontier-independent/README.md),
checks the constructor's inner field from gap and inner representative
equalities; it also records two warnings. A [value/negative attempt](research/nine-sharing-sign33-forward-value-negative-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-value-negative-failure-frontier-independent/README.md),
failed to elaborate the dependent `Fin.cons` valuation; neither theorem nor
an object was produced, and the final postflight did not run. A [typed retry](research/nine-sharing-sign33-forward-value-negative-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-value-negative-retry01-terminal-frontier-independent/README.md),
checks both value and negative signed fields conditional on their core
representative equalities; its compile records eight simp/tactic warnings.
A [first Q-norm mapping attempt](research/nine-sharing-sign33-forward-norm-q-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-q-failure-frontier-independent/README.md),
failed with a Lean interpreter memory exception under `-M2800`; it produced no
theorem or object and did not reach final provider postflight. A [factored
retry](research/nine-sharing-sign33-forward-norm-q-retry02/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-q-retry02-terminal-frontier-independent/README.md),
checks the constructor Q field assuming the generic core Q norm, using the
checked 38-witness reference terminal. It records one unused-simp warning. A
[W-norm mapping](research/nine-sharing-sign33-forward-norm-w-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-w-terminal-frontier-independent/README.md),
checks the constructor W field assuming generic core W=1; its second stage
records four simp/tactic warnings. A [P-norm mapping attempt](research/nine-sharing-sign33-forward-norm-p-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-p-failure-frontier-independent/README.md),
failed with a Lean interpreter memory exception in its first stage; it produced
no object and did not run its second stage or final postflight. The remaining
norm mappings are separate. A [factored P attempt](research/nine-sharing-sign33-forward-norm-p-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-p-retry01-failure-frontier-independent/README.md),
failed on a tau cast-shift mismatch, with no object or postflight; its `sorryAx`
report is not proof evidence. A [targeted P retry](research/nine-sharing-sign33-forward-norm-p-retry02/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-p-retry02-terminal-frontier-independent/README.md),
checks the constructor P field assuming core P=1 and the tau representative.
A [strong-norm mapping attempt](research/nine-sharing-sign33-forward-norm-strong-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-strong-partial-frontier-independent/README.md),
compiled its conditional 38-terminal stage, but its second stage failed on
recursion depth and produced no object; its `sorryAx` report is not proof
evidence and final postflight did not run. An [explicit-coordinate retry](research/nine-sharing-sign33-forward-norm-strong-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-strong-retry01-partial-frontier-independent/README.md),
again compiled stage one but its second stage timed out after 120.224 seconds
without an object or final postflight; the cause of the timeout is unknown.
A [split-coordinate attempt](research/nine-sharing-sign33-forward-norm-strong-split-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-strong-split-partial-frontier-independent/README.md),
compiled stage one but hit Lean's 200000-heartbeat limit at coordinate 22;
later stages and final postflight did not run, and its `sorryAx` report is not
proof evidence. An [abstract projection client](research/nine-sharing-sign33-abstract-projection22-check/README.md),
[independently audited](reviews/nine-sharing-sign33-abstract-projection22-terminal-frontier-independent/README.md),
then checks coordinate 22 while keeping the 38-coordinate tuple abstract. It
does not establish the strong norm. An [additional projection client](research/nine-sharing-sign33-abstract-projections28-32-check/README.md),
[independently audited](reviews/nine-sharing-sign33-abstract-projections28-32-terminal-frontier-independent/README.md),
checks the corresponding abstract projections for coordinates 28 and 32;
their application to the strong norm is checked by a [factored retry](research/nine-sharing-sign33-forward-norm-strong-retry02/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-strong-retry02-terminal-frontier-independent/README.md).
It derives the constructor strong field assuming core strong=1 and records one
unused-simp warning; composition with source zero remains separate.
A [node-76 client](research/nine-sharing-sign33-node76-check/README.md),
[independently audited](reviews/nine-sharing-sign33-node76-terminal-frontier-independent/README.md),
checks the conditional topology equality and generic reference `V²−y²`
identity. The sign reversal and constructor binding needed for the U norm
remain separate. A [negative-sign attempt](research/nine-sharing-sign33-negative-node76-check/README.md),
[independently audited](reviews/nine-sharing-sign33-negative-node76-failure-frontier-independent/README.md),
failed because `dsimp` made no progress; it produced no object or final
postflight, and its `sorryAx` report is not proof evidence. A [tactic-only retry](research/nine-sharing-sign33-negative-node76-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-negative-node76-retry01-terminal-frontier-independent/README.md),
checks the sign relation assuming the explicit `y²−V²` representative; the
33-coordinate and U-norm applications remain separate. A [node-78 factor](research/nine-sharing-sign33-node78-factor-check/README.md),
[independently audited](reviews/nine-sharing-sign33-node78-factor-terminal-frontier-independent/README.md),
checks a generic graph identity with one tactic-sequencing warning; its U-norm
application is checked by a [conditional U client](research/nine-sharing-sign33-forward-norm-u-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-norm-u-terminal-frontier-independent/README.md).
It derives the constructor U field assuming core U=1 and the negative
representative equation, with one tactic-sequencing warning. All five
conditional norm mappings are now checked; their assembly with source-derived
representatives remains separate. A [conditional forward AllCuts assembly](research/nine-sharing-sign33-forward-all-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign33-forward-all-cuts-terminal-frontier-independent/README.md),
checks all eight groups for the same constructed valuation assuming the five
core norms and five representative equalities. Supplying those hypotheses
from source zero is checked by a [current-source AllCuts client](research/nine-sharing-sign33-current-forward-all-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-forward-all-cuts-terminal-frontier-independent/README.md):
natural source zero yields an existential AllCuts witness under an explicit
universal current-port cast. A [source-to-seed client](research/nine-sharing-sign33-current-source-seed-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-source-seed-terminal-frontier-independent/README.md),
then derives a 33-seed zero with distinguished input 1 under the same explicit
universal cast. A [four-cast specialization](research/nine-sharing-sign33-current-source-seed-casts-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-source-seed-casts-terminal-frontier-independent/README.md),
discharges that hypothesis for the current ports: natural source zero yields
an existential 33-seed zero with leading 1 in each indicated IΣ₁ model.
A [source/seed equivalence](research/nine-sharing-sign33-current-seed-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-seed-iff-terminal-frontier-independent/README.md),
composes both directions: existence of a natural source zero is equivalent to
existence of a current 33-seed zero with leading 1 in those models, without
explicit port-cast hypotheses. Jones transfer and iPRA proof existence remain
separate. An [independent 33-seed Jones client](research/nine-sharing-sign33-current-jones-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-jones-terminal-frontier-independent/README.md),
checks the symbolic nine-variable Jones zero iff 33-seed existential zero in
those models. A [Jones/source composition](research/nine-sharing-sign33-current-jones-source-iff-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-jones-source-iff-terminal-frontier-independent/README.md),
checks both directions between this nine-variable zero and source zero in the
indicated IΣ₁ models. The iPRA endpoint and numeric export remain separate.
A [generic reference-ell client](research/nine-sharing-sign33-reference-ell-check/README.md),
[independently audited](reviews/nine-sharing-sign33-reference-ell-terminal-frontier-independent/README.md),
checks the ring-level node 30 identity used by a proposed P-norm route; it
records one tactic-sequencing warning. A [constructor-ell attempt](research/nine-sharing-sign33-constructor-ell-check/README.md),
[independently audited](reviews/nine-sharing-sign33-constructor-ell-failure-frontier-independent/README.md),
timed out after 120.206 seconds with an empty log and no object or final
postflight; the cause is unknown. Its model-topology and constructor connections
remain separate. A [node-30 topology client](research/nine-sharing-sign33-static-node30-check/README.md),
[independently audited](reviews/nine-sharing-sign33-static-node30-terminal-frontier-independent/README.md),
checks the relevant same-valuation equality conditional on `gatesHold`; its
constructor application remains separate. A [factored constructor attempt](research/nine-sharing-sign33-constructor-ell-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-constructor-ell-retry01-partial-frontier-independent/README.md),
checked its coordinate projections but failed its second stage on a
cast-of-successor mismatch; that stage has no object, its `sorryAx` report is
not proof evidence, and final postflight did not run. A [ring-map retry](research/nine-sharing-sign33-constructor-ell-retry02/README.md),
[independently audited](reviews/nine-sharing-sign33-constructor-ell-retry02-terminal-frontier-independent/README.md),
then checks the constructor's `v21` against shifted core `ell`, recording one
unused-simp warning. The P-norm mapping remains separate.
An [uncompiled sign draft](research/nine-sharing-sign33-signs-draft/README.md),
[independently inspected](reviews/nine-sharing-sign33-signs-draft-independent/README.md),
uses the maintained first-index theorem directly and derives the sign
implications from explicit bounds. Their natural-to-ring transfer, port casts
and connection to the seed norms remain open.
A [standalone ordered-ring client](research/sign33-ordered-ring-standalone-check/README.md),
[independently audited](reviews/sign33-ordered-ring-terminal-root/README.md),
checks the three conditional lemmas that imply those five signs from the
explicit intermediate inequalities and auxiliary norm. It does not derive
their hypotheses for model solutions or construct the 33 witnesses.
A [model strong-norm client](research/nine-sharing-sign33-strong-f-check/README.md),
[independently audited](reviews/nine-sharing-sign33-strong-f-failure-frontier-independent/README.md),
failed on the final `1+1 ≤ f` versus `2 ≤ f` numeral normalization. It
produced no object; the resulting `sorryAx` report is not proof evidence.
A [targeted numeral retry](research/nine-sharing-sign33-strong-f-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-strong-f-retry01-terminal-frontier-independent/README.md),
then checked that the strong norm and the four stated positivity/equality
hypotheses imply `2 ≤ f` in IΣ₁ models. Its compile has one linter suggestion;
the remaining sign transports and 33-witness zero bridge are still open.
A [scalar and first-index window attempt](research/nine-sharing-sign33-windows-check/README.md),
[independently audited](reviews/nine-sharing-sign33-windows-failure-frontier-independent/README.md),
failed because the `absdiff` identifier was not in scope. It produced no
successful object; the reported `sorryAx` is a failed-declaration artifact.
A [namespace-only retry](research/nine-sharing-sign33-windows-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-windows-retry01-terminal-frontier-independent/README.md),
then checked the scalar and first-index window conclusions under the full
explicit positivity, mask, transport and four norm hypotheses. Deriving
those hypotheses and transferring the windows to the signed cuts remain
separate. A [current-source window client](research/nine-sharing-sign33-current-windows-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-windows-terminal-frontier-independent/README.md),
then derives the three natural windows from a shifted current-source zero,
using the once-shifted high port. Binding them to the concrete seed cuts
remains open.
A [gap/tau ring-transport attempt](research/nine-sharing-sign33-gap-tau-ring-check/README.md),
[independently audited](reviews/nine-sharing-sign33-gap-tau-ring-failure-frontier-independent/README.md),
failed because `ModelArithmetic` was unavailable in the combined `open`
command; its cascading errors and `sorryAx` are not proof evidence.
A [namespace retry](research/nine-sharing-sign33-gap-tau-ring-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-gap-tau-ring-retry01-failure-frontier-independent/README.md),
passed name resolution but failed on two addition-order mismatches; it also
produced no theorem or successful final survey.
A [second targeted retry](research/nine-sharing-sign33-gap-tau-ring-retry02/README.md),
[independently audited](reviews/nine-sharing-sign33-gap-tau-ring-retry02-terminal-frontier-independent/README.md),
checks the two gap/tau signs in the difference ring under explicit natural
window and positivity hypotheses. It does not yet bind the rank expression or
recover those hypotheses from a source zero.
An [inner/V transport client](research/nine-sharing-sign33-inner-v-ring-check/README.md),
[independently audited](reviews/nine-sharing-sign33-inner-v-ring-terminal-frontier-independent/README.md),
checks the other two signs from the explicit positive-input, half-window and
strong-norm hypotheses. Source-zero premise recovery and the final auxiliary
sign/33-witness bridge remain separate.
A [P72/sign33 provider survey](research/sign33-p72-provider-mismatch/README.md),
[independently audited](reviews/sign33-p72-provider-mismatch-frontier-independent/README.md),
records one differing `ModelDifferenceRing` object among 1,007 overlapping
paths. The initially reported half-index mismatch was a mistaken comparison
to a different module; the correct half-index objects match. The differing
bytes are not a proof of semantic incompatibility.
A [fresh local absolute-difference square identity](research/nine-sharing-sign33-absdiff-square-check/README.md),
[independently audited](reviews/nine-sharing-sign33-absdiff-square-terminal-frontier-independent/README.md),
has since been checked against the current model provider without injecting
the historical P72 object. It does not by itself establish the auxiliary sign.
A [conditional auxiliary-sign attempt](research/nine-sharing-sign33-aux-ring-check/README.md),
[independently audited](reviews/nine-sharing-sign33-aux-ring-failure-frontier-independent/README.md),
elaborated the mapped norm and square rewrite but failed because the
`linear_combination` tactic was unavailable. It produced no sign theorem.
A [no-new-import retry](research/nine-sharing-sign33-aux-ring-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-aux-ring-retry01-terminal-frontier-independent/README.md),
then checked the nonpositive auxiliary squared-difference sign from explicit
positive `S,y` and the natural absolute-difference norm. All five sign
consequences now have conditional ring-transport lemmas; source-zero premise
recovery and the 33-witness zero bridge remain open.
A [five-witness assembly](research/nine-sharing-sign33-five-witnesses-check/README.md),
[independently audited](reviews/nine-sharing-sign33-five-witnesses-terminal-frontier-independent/README.md),
then constructs five model-natural representatives under the explicit window,
positivity and norm hypotheses. Their identification with the concrete 33-seed
cuts remain open. A [current-source witness client](research/nine-sharing-sign33-current-five-witnesses-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-five-witnesses-terminal-frontier-independent/README.md),
subsequently derives those five representatives from a shifted current-source
zero. The remaining 33-seed witness and gate assembly is separate.
A [carrier-cut binding attempt](research/nine-sharing-sign33-current-core-cuts-check/README.md),
[independently audited](reviews/nine-sharing-sign33-current-core-cuts-failure-frontier-independent/README.md),
failed on three local map-add and expression-matching goals; it produced no
binding theorem. The external seed indices and graph remain separate.
A [normalization retry](research/nine-sharing-sign33-current-core-cuts-retry01/README.md),
[independently audited](reviews/nine-sharing-sign33-current-core-cuts-retry01-terminal-frontier-independent/README.md),
then checks the five representative equalities against the current
Carrier65 core fields. The external 33-seed graph and remaining coordinate
assembly are still unbound in Lean.
An [uncompiled generic gate-model draft](research/nine-sharing-gate-model-draft/README.md),
[independently inspected](reviews/nine-sharing-gate-model-draft-independent/README.md),
separates signed-pair algebra and conditional trace replay from generated
forward witnesses for the 52- and 54-witness seeds. The actual trace,
port-image and source-graph proofs are not yet supplied.
A [generic topology client](research/nine-sharing-norm38-topology-check/README.md),
[independently audited](reviews/nine-sharing-norm38-topology-terminal-independent/README.md),
checks conditional topological replay and the static-assignment fixed point;
it does not establish the concrete graph/source correspondence.
A [checked source-to-port join](research/nine-current-fresh-port-join-retry/README.md),
[independently reviewed](reviews/nine-current-fresh-port-join-independent/README.md),
identifies the current natural expression used by the endpoint with the
positive-shifted expression at all four symbolic decoded ports. This does not
formalize gzip or PDF contents. An [independent source-level count linkage](reviews/nine-current-fresh-seed-count-link-independent/README.md)
also checks that the namespace-safe renaming preserves the previously counted
tree shapes; the numerical count remains external to Lean.
An additional equal-length-root replay has completed
[all 104 stages](reviews/nine-variable-ipra-equal-length-stages-102-104-monitored/README.md):
84 output objects match byte-for-byte, and 20 match after one equal-length
source-path substitution per object. Differing direct hashes are mapped only
to previously checked predecessors. Both endpoint objects and their named
axiom reports match. This is not a Lean object-format theorem or a complete
ancestry audit.
A new guarded peer has compiled its first ten stages, with evidence for
[stages 1–5](reviews/nine-variable-ipra-peer-first-five/README.md) and
[6–10](reviews/nine-variable-ipra-peer-stages-six-ten/README.md). Several
objects differ in bytes: the stage-two difference is localized to a source
pathname, while a stage-six size/layout discrepancy remains unexplained by
any proved Lean serialization semantics. These prefixes do not establish a
matched endpoint replay.
The same peer has since compiled and compared
[stages 11–15](reviews/nine-variable-ipra-peer-stages-eleven-fifteen/README.md),
[16–20](reviews/nine-variable-ipra-peer-stages-sixteen-twenty/README.md), and
[21–25](reviews/nine-variable-ipra-peer-stages-twentyone-twentyfive/README.md).
These remain scoped prefix observations with some differing object bytes.
The [26–30 peer stages](reviews/nine-variable-ipra-peer-stages-26-30/README.md)
match their author output objects, source hashes and recorded direct guards;
the complete endpoints and inherited ancestry remain unchecked by that packet.
The subsequent scoped peer comparisons through
[stages 61–65](reviews/nine-variable-ipra-peer-stages-61-65/README.md) also
match their output objects and recorded direct guards. In
[stages 66–70](reviews/nine-variable-ipra-peer-stages-66-70/README.md), four
outputs match and the last differs in its embedded source pathname while
importing earlier objects with differing hashes.
The original peer also compiled the CURRENT2011 endpoint and its
[axiom-report client](reviews/nine-variable-ipra-peer-stage-81/README.md),
but earlier differing-hash imports prevent an exact full-chain match claim.
A separate [source-evidence inspection](reviews/nine-variable-ipra-endpoint-source-evidence/README.md)
checks the endpoint statements and the source-level expression binding; it
does not reproduce the reported builds or interpret the document's bytes.
A [build preflight](research/nine-variable-ipra/bounded-build-preflight/README.md)
identifies 103 missing project modules across the two source-declared closures
on the selected historical provider. Existing object availability and the
sampled source comparisons do not authenticate its full dependency closure.
The first five author-side stages of the resumable build passed independent
artifact checks: [stages 1–2](reviews/nine-variable-ipra-first-two-stages-author-audit/README.md)
and [stages 3–5](reviews/nine-variable-ipra-stages-3-5-author-audit/README.md).
The second uses a source-bound warning baseline and has an earlier rejected
object with a different unexplained hash. These are intermediate results, not
a replay of either endpoint. The later [stages 6–9](reviews/nine-variable-ipra-stages-6-9-author-observation/README.md)
also passed on the same author overlay; their source, log, receipt and warning
baseline hashes were retained in an author-side observation. The same is true
for [stages 10–14](reviews/nine-variable-ipra-stages-10-14-author-observation/README.md);
and for [stages 15–17](reviews/nine-variable-ipra-stages-15-17-author-observation/README.md)
and [18–20](reviews/nine-variable-ipra-stages-18-20-author-observation/README.md).
The author observations for [stages 21–23](reviews/nine-variable-ipra-stages-21-23-author-observation/README.md)
cover model packing, master and nine-variable reduction. Observations for
[stages 24–30](reviews/nine-variable-ipra-stages-24-30-author-observation/README.md),
[31–35](reviews/nine-variable-ipra-stages-31-35-author-observation/README.md)
and [36–40](reviews/nine-variable-ipra-stages-36-40-author-observation/README.md)
cover subsequent syntax and representation modules. The author observations
for [stages 41–50](reviews/nine-variable-ipra-stages-41-50-author-observation/README.md)
include the fixed syntax and quartic model bridge; [stages 51–60](reviews/nine-variable-ipra-stages-51-60-author-observation/README.md)
cover equality-only theory-transfer modules. The author observations for
[stages 61–69](reviews/nine-variable-ipra-stages-61-69-author-observation/README.md)
include the endpoint reduction under two model obligations, while
[stages 70–74](reviews/nine-variable-ipra-stages-70-74-author-observation/README.md)
include the internal Jones reduction.
These observations do not establish a paired replay or full closure.

The newer [13-variable degree-36 equation](equation36.pdf) has an
87-operation evaluator. Its exact fixed-port literal now has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRASquareSumsNative.lean): the
candidate native theory proves its no-zero sentence equivalent to the
negation of the mapped Foundation ZFC refutation predicate. Both focused
six-module suffix replays and their independently run guarded comparisons
match; see the [comparison](reviews/ipra-square-sums-native-verification/README.md).
The theorem uses an all-model same-valuation zero equivalence to the previously
checked 86-operation construction. The comparison checks the six rebuilt
sources, full selected overlay, direct inputs and companions, but does not
establish a full current-source closure. Its original 258/848 project ancestry,
package-transitive ancestry and dynamic imports remain inherited.

The [14-variable degree-30 equation](equation30.pdf) has a 91-operation
evaluator. Its exact fixed-port literal also has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRASquareWitness14Native.lean)
in the candidate theory. The model argument gives an arity-changing
no-zero equivalence with the degree-36 expression, and the generic bridge
transfers the endpoint. Both focused eight-module suffix replays and their
independently run guarded comparisons match; see the
[comparison](reviews/ipra-square14-native-verification/README.md). These checks
are on the historical model-provider chain, not a full current-source closure;
the original 258/848 project, package-transitive and dynamic-import ancestry
remains inherited.

The [direct-square degree-30 variant](equation30-direct.pdf) uses 14 positive
variables and a 90-operation evaluator. Its exact shifted fixed-port literal
has a no-premise [native endpoint](Lean/DiophantineConsistency/IPRASquareWitnessDirect14Native.lean)
in the candidate theory. Both focused eight-module suffix replays and two
independent guarded comparisons match; see the
[comparison](reviews/ipra-square14-direct-native-verification/README.md).
The result uses the checked fixed-port model equivalence and the generic
arity-changing no-zero bridge. The checks are on the historical model-provider
chain rather than a full current-source closure; 258/848 project,
package-transitive and dynamic-import ancestry remains inherited.

The exact direct-square native endpoint also occurs in the independently
audited fresh AQ29 parent pair. A subsequent [five-module historical author extension](reviews/ipra-standard-direct14-guarded-author/README.md)
compiled its standard-iPRA client and selected translated-consistency
comparison and passed an [independent artifact audit](reviews/ipra-standard-direct14-guarded-author-independent-audit/README.md).
A later [historical paired extension](reviews/ipra-direct14-historical-pair-terminal/README.md)
matched all five additions and passed an [independent complete-result audit](reviews/ipra-direct14-historical-pair-independent-audit/README.md).
The separate [finite display binding](reviews/direct14-pdf-historical-lean-binding/README.md)
retains the manual decoder and rank-recipe boundary.

The 13-variable degree-36 and degree-56 equations also have a [joint guarded
historical author extension](reviews/ipra-standard-13-frontier-guarded-author/README.md)
with native and standard-iPRA endpoint clients. An [independent artifact audit](reviews/ipra-standard-13-frontier-guarded-author-independent-audit/README.md)
passed. A later [historical pair](reviews/ipra-frontier13-historical-pair-terminal/README.md)
matched all eight additions and passed an [independent complete-result audit](reviews/ipra-frontier13-historical-pair-independent-audit/README.md).
Their [finite display binding](reviews/frontier13-pdf-historical-lean-binding/README.md)
has a separate review and retains the decoder and rank-recipe boundary.

A distinct [13-variable, 69-operation candidate](research/thirteen69-model-bridge/PLAN.md)
has exact degree 174 and a different phase-split2471 four-port tuple. An
[independently audited model seed](reviews/thirteen-model-strong-seed-independent-audit/README.md)
supplies the required extra Pell divisibility factor, but the candidate's
all-model reverse construction, full tuple calibration and iPRA endpoint
remain open. The previously checked 13-variable endpoints do not by
themselves establish this candidate's equivalence. A distinct instance using
the 2011 tuple now has an [audited 69-row model binding](reviews/thirteen69-dag-binding-independent-audit/README.md)
and [independently checked degree 174](reviews/thirteen69-degree2011-independent-audit/README.md).
One model direction has a [paired, independently reviewed fixed-port theorem](reviews/thirteen-model-exact-port-independent-audit/README.md).
Newly merged source declares both model directions and iPRA endpoints, but
their subsequent 338-module coherent successor pair and 69-node semantic
binding have now passed an [independent artifact audit](reviews/thirteen-model-endpoint-successor-pair-independent-audit/README.md).
This verifies the endpoint declarations for their own expression and a
model-level zero equivalence to the 69-node graph, subject to the audit's
inherited provider and dynamic-loading qualifications. A separate [internal
iPRA client for the exact 69-node syntax](research/thirteen-model-dag-ipra-followup/README.md)
has since passed a paired replay and [independent artifact and statement audit](reviews/thirteen-model-dag-ipra-independent-audit/README.md).
It includes native, standard and reference theory endpoints, and the standard
endpoint for the Gödel–Gentzen translation of the selected Foundation ZFC
consistency sentence. The 69-operation count is for the positive-coordinate
DAG; its object no-zero syntax uses the positive shift. A [decimal-seed
display](equation69-2011.pdf) and its [external transcription check](reviews/equation69-2011-display/README.md)
are separate from the Lean theorem and retain the fixed-recipe interpretation
boundary. A separate [independent display review](reviews/equation69-2011-display-independent-audit/README.md)
passed, including PDF reproducibility and exact graph-row comparisons.

The later-source [lower-degree suffix](research/thirteen-model-lowdegree-suffix/README.md)
also has paired and independently audited native, standard and reference
iPRA endpoints for nine current-2011 source expressions. Their separate
JSON-graph bindings, reported evaluator sizes and exact degrees have not yet
been independently established, and translated-consistency clients remain
separate obligations for the full family. Two instances have since received
separate exact graph and iPRA audits: [75 operations, degree 96](reviews/thirteen75-model-binding-independent-audit/README.md)
and [84 operations, degree 92](reviews/thirteen84-model-binding-independent-audit/README.md),
both at the 2011 ports. Their named DAG clients include the selected
translated-consistency comparison. The [75-operation display](equation75-2011.pdf)
passed a separate [external transcription and PDF audit](reviews/equation75-2011-display-independent-audit/README.md),
and the [84-operation display](equation84-2011.pdf) passed its own
[independent review](reviews/equation84-2011-display-independent-audit/README.md),
with the same fixed-recipe interpretation boundary as the 69-operation page.

A [guarded historical author extension](reviews/ipra-selected-verifier-guarded-author/README.md)
compiled an existentially selected primitive-recursive checker for a common
bound in the chosen Foundation refutation encoding, and internal native and
standard-iPRA equivalences linking no output 1 to both 13-variable no-zero
sentences. Its independent artifact audit passed, and a later [historical pair](reviews/ipra-selected-checker-historical-pair-terminal/README.md)
matched all ten additions and passed an [independent complete-result audit](reviews/ipra-selected-checker-historical-pair-independent-audit/README.md).
An [extension](research/ipra-selected-native-bit/README.md) also compiled
native and standard iPRA bit sentences for the same code, including in a
[guarded historical author run](reviews/ipra-selected-native-bit-guarded-author/README.md).
Its [independent artifact audit](reviews/ipra-selected-native-bit-guarded-author-independent-audit/README.md)
passed. A later [historical pair](reviews/ipra-native-bit-historical-pair-terminal/README.md)
matched all 11 additions and passed an [independent complete-result audit](reviews/ipra-selected-native-bit-historical-pair-independent-audit/README.md). No comparison with an
independently specified checker is claimed.

The [15-variable degree-26 equation](equation26.pdf) uses a 93-operation
evaluator. Its exact shifted fixed-port literal has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAScaleWitness15Native.lean)
in the candidate theory, transported through the checked 15-to-14-variable
no-zero equivalence. Both focused ten-module suffix replays and independently
observed guarded comparisons match; see the
[comparison](reviews/ipra-scale15-native-verification-peer/README.md). The
original author comparator's wrapper exit was not observed, so a separate
author confirmation supplies that observation. This remains a historical
model-provider result, with full current-source closure and inherited 258/848,
package-transitive and dynamic-import ancestry limitations.

The [16-variable degree-24 equation](equation24.pdf) uses a 96-operation
evaluator. Its exact shifted fixed-port literal has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAMainScaleWitness16Native.lean)
in the candidate theory, using the checked 16-to-15-variable no-zero
equivalence. Both focused twelve-module suffix replays and independently run
guarded comparisons match; see the
[comparison](reviews/ipra-main16-native-verification/README.md). This remains
a focused historical model-provider result, with full current-source closure
and inherited 258/848, package-transitive and dynamic-import ancestry
limitations.

The [17-variable degree-20 equation](equation20.pdf) uses a 99-operation
evaluator. Its exact shifted fixed-port literal has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRARankWitness17Native.lean)
in the candidate theory, using the checked 17-to-16-variable no-zero
equivalence. Both focused fourteen-module suffix replays and independently run
guarded comparisons match; see the
[comparison](reviews/ipra-rank17-native-verification/README.md). This remains
a focused historical model-provider result, with full current-source closure
and inherited 258/848, package-transitive and dynamic-import ancestry
limitations.

The [22-variable degree-16 equation](equation16.pdf), the
[26-variable degree-12 equation](equation12.pdf), and the
[33-variable degree-8 equation](equation8.pdf) have no-premise native iPRA
endpoints for their exact shifted fixed-port literals. Their constructions
successively name positive expressions and represent signed expressions with
positive pairs. The model equivalences and native endpoints have matching
focused replays; see the [22-variable comparison](reviews/ipra-named22-native-verification/README.md),
[26-variable comparison](reviews/ipra-named26-native-verification/README.md),
and [33-variable comparison](reviews/ipra-named33-native-verification/README.md).
These endpoints use the mapped Foundation refutation predicate. Their
comparisons retain the stated historical project, package-transitive and
dynamic-import ancestry, including the author-only 848-module ancestor; they
are not complete current-source closure replays. Their exact degrees and
displayed circuit checks are separate finite computations.

The [42-variable degree-6 equation](equation6.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRANamedValues42Native.lean)
for its exact shifted fixed-port literal. The [focused guarded comparison](reviews/ipra-named42-native-verification/README.md)
matched both native runs and the separately replayed model source. This is a
historical-provider result using the mapped Foundation refutation predicate;
the 848-module author-only ancestor and package-transitive and dynamic-import
ancestry remain inherited. Display binding and exact degree are checked by
separate finite computations.

The [40-variable degree-6 equation](equation6-40.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ40Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](reviews/adaptive-aq40-native-replay/README.md)
matched ten modules, including all eight rebuilt model objects, on the
historical 42-variable native provider. The author-only ancestor and inherited
package-transitive and dynamic-import ancestry remain qualifications. The
display and exact degree have separate finite checks.

The [36-variable degree-6 equation](equation6-36.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ36Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](reviews/adaptive-aq36-native-replay/README.md)
matched nine modules and all seven rebuilt model objects. The general model
theorem assumes a nonnegative first port, which the fixed port satisfies.
The historical provider and inherited ancestry qualifications remain; exact
degree and display are checked by separate finite computations.

The [35-variable degree-6 equation](equation6-35.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ35Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](reviews/adaptive-aq35-native-replay/README.md)
matched ten modules and all eight rebuilt model objects. The model transport
proves the needed zero-dependent positivity; the earlier first-port condition
is discharged at the fixed port. Historical provider and inherited ancestry
qualifications remain; exact degree and display have separate finite checks.

The [34-variable degree-6 equation](equation6-34.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ34Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](reviews/adaptive-aq34-native-replay/README.md)
matched 15 modules and all 13 rebuilt model objects, including the two
orientation helpers. The historical-provider and inherited-ancestry
qualifications remain; exact degree and display have separate finite checks.

The [33-variable degree-6 equation](equation6-33.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ33Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](reviews/adaptive-aq33-native-replay/README.md)
matched 12 modules and all ten rebuilt model objects. The model comparison
uses natural ports and the checked cast at the fixed ports. Historical provider
and inherited-ancestry qualifications remain; exact degree and display have
separate finite checks.

The [31-variable degree-6 equation](equation6-31.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ31Native.lean) for the
exact shifted fixed-port literal. Its [focused paired replay receipt](reviews/adaptive-aq31-native-final-replay/receipt.json)
matched 23 modules and 16 selected prior model objects. The proof constructs an
oriented witness from a halting run; it does not claim every parent zero is
oriented. Historical provider and inherited ancestry qualifications remain;
the exact degree and displayed circuit have separate finite checks.

The [43-variable quartic equation](equation4-43.pdf) and [32-variable
degree-6 equation](equation6-32.pdf) have no-premise native endpoints for
their exact shifted fixed-port literals. Their [quartic](reviews/adaptive-square-sums43-native-replay/README.md)
and [degree-six](reviews/adaptive-aq32-native-replay/README.md) paired replays
matched 11 and 12 modules, respectively. Both general model comparisons require
natural ports with first port at least 2; fixed-port corollaries discharge
that bound. Historical provider and inherited ancestry qualifications remain;
exact degree and display have separate finite checks.

The [42-variable quartic equation](equation4-42.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAQV42Native.lean) for its
exact fixed-port literal. Its [focused paired replay](reviews/adaptive-qv42-native-final-replay/README.md)
matched five modules and the three previously accepted sign-transport objects.
It uses the final 31-native provider with missing objects from the conditional
quartic provider; overlapping transitive, package and dynamic ancestry remain
inherited. The degree and display have separate finite checks.

The [30-variable degree-eight equation](equation8-30.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAAQ30Native.lean) for its
exact shifted fixed-port literal. Its [focused paired replay](research/adaptive-aq30-proof/NATIVE.md)
matched eleven modules and all nine rebuilt model objects. The model theorem
proves the needed W positivity from the actual zero for arbitrary natural port
vectors. Historical provider and inherited ancestry qualifications remain;
the exact degree and display have separate finite checks.

The [41-variable quartic equation](equation4-41.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRAQF41Native.lean) for its
exact fixed-port literal. Its [focused paired replay](reviews/adaptive-qf41-native-replay/README.md)
matched eight modules and all six rebuilt model objects. The quotient model
comparison holds for arbitrary integer ports. The parent carries inherited
provider overlap, transitive project/package and dynamic ancestry; exact degree
and display have separate finite checks.

The [29-variable degree-eight candidate](research/adaptive-square-sums29-degree8/README.md)
has finite substitution and degree checks and a matched model replay for
arbitrary integer ports. The initial focused native replay failed because of
broken historical-provider symlinks. A later fresh project-source pair
completed the native endpoint, matched all 1,210 rows and passed an
[independent artifact audit](reviews/fresh-project-pair-independent-audit/README.md),
with the historical and provider qualifications recorded below. A [standard-theory AQ29 extension](research/ipra-standard-aq29/README.md)
also completed one author-only guarded run and an independent artifact audit;
its separate paired Lean replay remains open. The
[28-variable](research/adaptive-square-sums28-degree8/README.md),
[27-variable](research/adaptive-square-sums27-degree8/README.md) and
[26-variable](research/adaptive-square-sums26-degree8/README.md) degree-eight
reductions have finite exact residual and degree checks. Their Lean model
transports and native endpoints completed one [author-only extension](reviews/aq26-author-trial-v2/README.md)
and passed an [independent artifact audit](reviews/aq26-author-independent-audit/README.md).
On 3 November 2026 they, the AQ22 chain and the standard AQ26/AQ29 clients
were [promoted byte for byte into the Lean tree](reviews/aq22-28-current-source-promotion/README.md)
and built there against current sources (35 modules, author build, clean
named axiom reports); the historical runs below remain the paired evidence. The [standard-theory AQ26 client](research/ipra-standard-aq26/README.md)
also completed one author-only single-overlay run and a separate artifact
audit; the later AQ22 pair includes this entire 26-variable chain. The
[22-variable degree-ten candidate](research/adaptive-square-sums22-degree10/README.md)
has independently checked finite substitution and degree calculations and a
[guarded historical author run](reviews/ipra-aq22-guarded-author/README.md)
of its model transport and native and standard iPRA endpoints, with a separate
artifact audit. A later [historical paired run](reviews/ipra-aq22-historical-pair-terminal/README.md)
matched all 37 additions and passed an [independent complete-result audit](reviews/ipra-aq22-historical-pair-independent-audit/README.md).
The standard endpoint uses the
Gödel–Gentzen translation of the selected embedded Foundation consistency
sentence. The
[40-variable quartic candidate](research/adaptive-square-sums40-quotient-quartic/README.md)
has finite substitution and degree checks. A [bounded author-side run](reviews/adaptive-qm40-native-bounded-replay/README.md)
compiled its six model modules, but timed out on the native client. A later
[incremental author-side run](reviews/adaptive-qm40-native-incremental-author/README.md)
compiled the native endpoint and its checks on that model provider; a separate
[artifact audit](reviews/adaptive-qm40-native-incremental-author-artifact-audit/README.md)
passed. A paired replay and complete authenticated closure remain open. A [separate source review](reviews/adaptive-qm40-model-mathematical-source-review/README.md)
found no defect in the inspected model witness maps or residual coverage.
Its [standard-iPRA client](research/ipra-standard-qm40/README.md)
also compiled in a guarded author-side extension on the native provider,
including the selected translated Foundation consistency sentence. A separate
[artifact audit](reviews/ipra-standard-qm40-author-artifact-audit/README.md)
passed; a paired replay and formal PDF-byte interpretation remain open.

For the missing converse of the ordinary 12-variable candidate, a
[single-author compact cell-digit prototype](research/ordinary12-ipra-bridge/compact44-cell-digit-prototype/README.md)
now proves the desired selector, dummy and copy values and Σ₁ definability
uniformly in the row, dummy bit and position. A later
[single-author word construction](research/ordinary12-ipra-bridge/compact44-word-constructed-prototype/README.md)
packs definable row and dummy functions into a bounded model word with the
expected local digits. A [model-halt client](research/ordinary12-ipra-bridge/compact44-halt-packed-word-prototype/README.md)
now constructs the marked packed word at the chosen power dimensions.
The [base-cell low-mask theorem](research/ordinary12-ipra-bridge/compact44-base-low-nocarry-prototype/README.md)
proves no-carry for each non-forbidden row. The
[word-level low-field client](research/ordinary12-ipra-bridge/compact44-word-low-fields-prototype/README.md)
now derives both the special origin and all in-range low-mask conditions for
a marked word and for Boolean pulses supported away from zero. The
[exact-product carry client](research/ordinary12-ipra-bridge/compact44-word-carry-join-prototype/README.md)
constructs the cyclic carry input from the packed word with an explicitly
bounded temporal term; a [temporal-rotation client](research/ordinary12-ipra-bridge/compact44-word-temporal-carry-prototype/README.md)
derives that term from the word for the exact `(K+2^e)` product. These are
model-level components. The [product-size bound](research/ordinary12-ipra-bridge/compact44-cell-product-bound-prototype/README.md)
now discharges the kernel-product field for valid base and pulsed cells; the
[chosen-rank client](research/ordinary12-ipra-bridge/compact44-word-rank-static-fields-prototype/README.md)
uses it and discharges the scalar bounds at the chosen dimensions. Subsequent
[block positivity](research/ordinary12-ipra-bridge/compact44-word-block-positivity-prototype/README.md)
and [cell-sum](research/ordinary12-ipra-bridge/compact44-marked-cell-sum-prototype/README.md)
clients establish the remaining size and positivity properties for the base
and Boolean-pulsed marked word. The [all-index high-mask theorem](research/ordinary12-ipra-bridge/compact44-marked-all-high-prototype/README.md)
now proves ordinary high-mask safety from the checked physical columns and
finite phase cases; the [origin-transfer client](research/ordinary12-ipra-bridge/compact44-high-origin-marked-prototype/README.md)
supplies the special decremented origin mask. A [halt-to-packing theorem](research/ordinary12-ipra-bridge/compact44-halt-rank-no-high-prototype/README.md)
therefore derives a full symbolic compact packing and calibrated rank from a
model-internal halt, without separate physical premises, and its [source review](reviews/compact44-halt-rank-no-high-source-review/README.md)
records the exact scope. A [rank-forcing join](research/ordinary12-ipra-bridge/compact44-rank-residue-join-prototype/README.md)
derives the compact rank population, mod-four phase and size from any such
symbolic packing and identifies the relevant calibration constant. A
[halt-to-seeds-and-transport client](research/ordinary12-ipra-bridge/compact44-halt-pell-transport-prototype/README.md)
now constructs both positive Pell seed families and a positive shifted
transport quotient for the same calibrated word. A [first-carrier client](research/ordinary12-ipra-bridge/compact44-halt-first-seed-prototype/README.md)
also constructs a positive first coordinate and its additive transport
identity for those same outer witnesses. Separately,
the exact free-J literal has a checked [factor equivalence](research/ordinary12-ipra-bridge/free-j-completeness-factor-bridge-prototype/README.md)
and [conditional factor/graph witness bridges](research/ordinary12-ipra-bridge/free-j-witness-assembly-prototype/README.md).
A later [all-model converse client](research/ordinary12-ipra-bridge/free-j-halt-model-zero-prototype/README.md)
constructs a positive zero of the exact free-J literal from a model halt,
conditional on four explicit port equalities. Discharging those equalities,
binding the retained/displayed coefficients, joining the opposite implication
and proving the iPRA endpoint remain separate obligations. The components use
guarded single-author providers with inherited ancestry, as described in their
linked records.

The existing ordinary 12-variable candidate has a [source-pinned internalization
plan](research/ordinary12-ipra-bridge/PLAN.md), an isolated modulo-four Lean
prototype and an exploratory [free-J 95-gate factor split](research/ordinary12-ipra-bridge/free-j-prototype/README.md)
for arbitrary integer ports in `IΣ₁` models. Its [independent bounded replay
audit](reviews/ordinary12-freej-prototype-independent-audit/README.md) passed;
positive-rank recovery and object-theory proof remain open. Its
first-factor consequence `q³ ∣ Y` for natural ports, a graph zero and positive
`J` and beta has also passed a [separate bounded replay audit](reviews/ordinary12-freej-first-divisibility-independent-audit/README.md);
it assumes neither rank nor checker calibration. The [first-root transport](reviews/ordinary12-freej-first-transport-independent-audit/README.md)
also passed a bounded replay audit under positivity of all twelve inputs and
beta. A later [signed `q⁴` congruence replay](research/ordinary12-ipra-bridge/free-j-main-rank-congruence-prototype/README.md)
passed a [separate bounded audit](reviews/ordinary12-freej-main-congruence-independent-audit/README.md).
The existence of both Pell indices and the conditional early scalar window
also passed [separate](reviews/ordinary12-freej-pell-indices-independent-audit/README.md)
[audits](reviews/ordinary12-freej-early-window-independent-audit/README.md);
the latter retains explicit model mask bounds. An [early-index bound](reviews/ordinary12-freej-early-index-independent-audit/README.md)
also passed bounded replay audit under those assumptions; it does not identify
the index with the rank. A [separate index-comparison audit](reviews/ordinary12-freej-index-comparison-independent-audit/README.md)
checks the proved ordering and `2R < c`; the [early-size replay](research/ordinary12-ipra-bridge/free-j-early-size-prototype/README.md)
passed a [separate audit](reviews/ordinary12-freej-early-size-independent-audit/README.md).
A subsequent [bounded model replay](research/ordinary12-ipra-bridge/free-j-graph-vbound-prototype/README.md)
proves the exact graph's signed `V>c>1` under the stated positive-coordinate
and port bounds; an [independent bounded replay](reviews/ordinary12-freej-vbound-independent-audit/README.md)
also passed. These historical overlays are not yet the denominator-nonzero
theorem or an internal iPRA proof.
The ordinary tail's polarized residual and denominator-cleared identities have
also passed a [bounded replay audit](reviews/ordinary12-freej-ordinary-identities-independent-audit/README.md),
but those identities do not establish denominator divisibility or integrality.
A [signed transport](research/ordinary12-ipra-bridge/free-j-signed-transport-prototype/README.md)
now derives the unpolarized norm residual in the model difference ring from
the exact free-J graph zero, with an [independent paired replay and graph audit](reviews/ordinary12-freej-signed-transport-independent-audit/README.md).
Separately, the [proof-only denominator's strict negativity](research/ordinary12-ipra-bridge/free-j-denominator-prototype/README.md)
passed an [independent bounded replay](reviews/ordinary12-freej-denominator-independent-audit/README.md)
under the stated graph and port hypotheses. The denominator is not a literal
graph node. A later [coherent composition](research/ordinary12-ipra-bridge/free-j-current-denominator-composition/README.md)
derives its nonzeroness together with the cleared auxiliary equation; the
paired rebuild passed an [independent artifact audit](reviews/ordinary12-current-denominator-independent-audit/README.md),
which retains the execution-time manifest qualification. This does not
establish integrality.
A [conditional descent-step audit](reviews/ordinary12-descent-step-independent-audit/README.md)
checks norm preservation and preservation of supplied divisor and Bézout
witnesses; it does not supply those witnesses or prove descent termination.
A [model-level square-divisor theorem](research/ordinary12-ipra-bridge/model-square-divisor-prototype/README.md)
derives a natural witness for `b² ∣ r` from a supplied reduced norm and
four-natural Bézout certificate, including the zero case. Its paired suffix
passed an [independent artifact audit](reviews/ordinary12-model-square-divisor-independent-audit/README.md).
It does not construct those hypotheses or an internal iPRA derivation.
A [reduced-model descent step](research/ordinary12-ipra-bridge/reduced-model-descent-prototype/README.md)
establishes norm preservation, strict bounds and signed Bézout transport;
its paired suffix passed an [independent artifact audit](reviews/ordinary12-reduced-model-descent-independent-audit/README.md).
A later [paired measure replay](research/ordinary12-ipra-bridge/reduced-model-nonzero-prototype/README.md)
constructs a strictly smaller positive model coordinate and passed an
[independent artifact audit](reviews/ordinary12-reduced-model-nonzero-independent-audit/README.md).
A further [simultaneous-state theorem](research/ordinary12-ipra-bridge/reduced-model-state-prototype/README.md)
combines the smaller coordinate, transformed numerator, norm and certificate;
its paired replay passed an [independent artifact audit](reviews/ordinary12-reduced-model-state-independent-audit/README.md).
A subsequent [model least-number proof](research/ordinary12-ipra-bridge/reduced-model-induction-prototype/README.md)
proves `b=1` for the stated positive reduced norm and Bézout certificate;
its paired replay passed an [independent artifact audit](reviews/ordinary12-reduced-model-induction-independent-audit/README.md).
A later [natural normalization theorem](research/ordinary12-ipra-bridge/reduced-model-normalization-prototype/README.md)
constructs the gcd and certificate and derives denominator divisibility from
the stated positive natural cleared norm; its paired replay passed an
[independent artifact audit](reviews/ordinary12-reduced-model-normalization-independent-audit/README.md).
A [signed difference-ring theorem](research/ordinary12-ipra-bridge/reduced-model-signed-prototype/README.md)
extends this to arbitrary signs and a nonzero denominator; its paired replay
passed an [independent artifact audit](reviews/ordinary12-reduced-model-signed-independent-audit/README.md).
The [free-J graph application](research/ordinary12-ipra-bridge/free-j-graph-integrality-prototype/README.md)
now proves the proof-only denominator divides the corresponding numerator
under its stated zero, positivity and port hypotheses; its paired replay
passed an [independent artifact audit](reviews/ordinary12-freej-graph-integrality-independent-audit/README.md).
The [graph strong-norm theorem](research/ordinary12-ipra-bridge/free-j-graph-strong-prototype/README.md)
then constructs a positive natural multiplier without assuming the strong
norm; its paired replay passed an [independent artifact audit](reviews/ordinary12-freej-graph-strong-independent-audit/README.md).
The [graph auxiliary-witness theorem](research/ordinary12-ipra-bridge/free-j-graph-auxiliary-prototype/README.md)
also constructs positive witnesses and proves the auxiliary norm, retaining
the signed alternatives; its paired replay passed an [independent artifact
audit](reviews/ordinary12-freej-graph-auxiliary-independent-audit/README.md).
The [exact carrier-index theorem](research/ordinary12-ipra-bridge/free-j-exact-ordinary-prototype/README.md)
then proves `π=R` and `2j=R+1` under those model hypotheses, with an
[independent artifact audit](reviews/ordinary12-freej-exact-ordinary-independent-audit/README.md).
Here `π` indexes the carrier ordinate; the distinct exponent `m` indexing
`f` must not be identified with `π` merely from that statement. The proof of
the later power identity does locally obtain `m=R` for its separately
extracted main index by comparing the same strictly monotone ordinate, though
it does not export that intermediate equality as a standalone theorem. A
later [paired uniqueness client](research/ordinary12-ipra-bridge/free-j-main-index-unique-prototype/README.md)
now states that any index with that recovered ordinate equals `R` under the
exact-ordinary graph hypotheses, without the later `β≥46` assumption; this
client has passed an [independent artifact audit](reviews/ordinary12-freej-main-index-unique-independent-audit/README.md).
The
[power identity theorem](research/ordinary12-ipra-bridge/free-j-power-finish-prototype/README.md)
proves `X=2^R` under the graph hypotheses and `β≥46`; its paired replay
passed an [independent artifact audit](reviews/ordinary12-freej-power-finish-independent-audit/README.md).
A [conditional Mersenne cancellation](research/ordinary12-ipra-bridge/free-j-power-cancel-prototype/README.md)
then proves `q ∣ 2^R` assuming additionally `d≥4` and `β=2^d−1`; its
paired replay passed an [independent artifact audit](reviews/ordinary12-freej-power-cancel-independent-audit/README.md).
Binding these assumptions to the compact44 ports, remaining carrier recovery
and transport of the full argument to iPRA remain open.
A separate [population theorem from ordinary Pell facts](reviews/ordinary12-freej-population-facts-independent-audit/README.md)
has passed paired replay and independent audit. It derives `3h+2 ≤ population R`
from its explicit power, divisibility, index and positivity assumptions, but
does not itself show that the free-J graph provides those facts. A
[source-only closure audit](reviews/ordinary12-freej-population-closure-independent-audit/README.md)
checks the nine-module closure for a graph client. The first protected attempt
stopped on a source style warning before reaching the client. A [reviewed retry](research/ordinary12-ipra-bridge/free-j-population-client-prototype/README.md)
retained that precise warning, rejected changed or additional warnings, and
completed matching 11-step builds including the graph client on both sides.
The client retains the graph, positivity, port-bound, `β≥46` and `q=2^h`
assumptions; its [independent artifact audit](reviews/ordinary12-freej-population-client-independent-audit/README.md)
passed. Compact44 checker
calibration and the iPRA endpoint remain open.
A [conditional graph saturation client](reviews/ordinary12-freej-saturation-client-independent-audit/README.md)
has also passed a paired build and independent audit. It derives the two
no-carry statements from the graph and explicit radix, repunit, port-split,
mask-bound, residue and mask-population hypotheses. Establishing those facts
for the retained compact44 ports and transporting the decoded computation
remain separate obligations.
A [paired graph-to-symbolic-digit client](reviews/ordinary12-freej-concrete-digits-client-independent-audit/README.md)
combines saturation with the symbolic low-mask decoder and has passed
independent artifact review. It still assumes that the graph low port equals
the symbolic mask, along with its stated radix and mask hypotheses. The audit
records that an older closure-audit rerun fails against the corrected client
source; it separately checked the unchanged closure scan and frozen corrected
source rather than treating that historical rerun as successful.
A [symbolic-mask graph-digit join](research/ordinary12-ipra-bridge/compact44-symbolic-graph-join-prototype/PAIR-RESULT.md)
combines the graph client with the audited symbolic population, parity and
residue results. Its seven-module-per-side paired replay passed an
[independent artifact audit](reviews/compact44-symbolic-graph-join-independent-audit/README.md).
Both graph-port equalities to symbolic masks and the other stated graph, radix
and product hypotheses remain explicit; this does not calibrate the retained
coefficient tuple or prove a machine simulation.
A [symbolic saturation client](research/ordinary12-ipra-bridge/compact44-symbolic-saturation-prototype/README.md)
has compiled in one exploratory run and exposes both conditional `NoCarry`
conclusions used by the digit client. Its graph, port, radix, repunit and
product assumptions remain explicit; a combined graph-derived-witness client,
paired replay and independent audit are still open.
A later [fixed-symbolic graph client](research/ordinary12-ipra-bridge/compact44-fixed-graph-digits-prototype/PAIR_RESULT.md)
has passed a six-module-per-side paired replay and [independent artifact
audit](reviews/compact44-fixed-graph-independent-audit/README.md).
For beta `2^(67*8807)-1` and symbolic masks it derives the port inequalities,
beta lower bound and high-product condition from graph-variable positivity,
while retaining graph zero, radix and repunit hypotheses. `K` remains
arbitrary, and no retained coefficient binding or machine simulation is claimed.
A subsequent [graph-derived radix client](research/ordinary12-ipra-bridge/compact44-graph-derived-radix-prototype/PAIR_RESULT.md)
has passed a three-module-per-side paired replay and [independent artifact
audit](reviews/compact44-graph-derived-radix-independent-audit/README.md).
For the symbolic beta and masks it derives a positive block count, the radix
and repunit identities and the digit bounds from a graph zero and positive
variables, with arbitrary `K`. It does not bind the retained tuple or establish
the encoded machine or iPRA endpoint.
A [first-root congruence client](research/ordinary12-ipra-bridge/free-j-first-congruence-prototype/README.md)
has compiled on one exploratory provider. Under its stated graph and port
assumptions it derives the bounded output remainder and the weighted modular
identity used in the proposed [graph-to-decoder route](research/ordinary12-ipra-bridge/compact44-graph-to-decoder-plan/README.md).
The coefficient interpretation, no-carry transport, decoder and paired
verification remain open.
A [fixed-symbolic composition](research/ordinary12-ipra-bridge/free-j-symbolic-congruence-prototype/README.md)
has also compiled in one exploratory run. It obtains the radix, repunit,
digit and weighted congruence conclusions using the same witnesses, from a
positive graph zero at symbolic beta and masks, with arbitrary `K`. Retained
coefficient binding, decoder semantics and independent replay remain open.
A [same-witness saturation extension](reviews/compact44-same-witness-saturation-independent-audit/README.md)
has passed a three-module-per-side paired replay and independent artifact audit:
the same `N,w` also supply both global `NoCarry` statements. An earlier direct
composition exceeded the Lean memory limit; the successful proof uses a
smaller generic bridge. A [later isolation review](reviews/compact44-same-witness-freeze-location-note/README.md)
found that a simulated frozen-directory replacement could redirect later
copies before detection. The actual audited source hashes and paired artifacts
are not thereby shown wrong; the original wrapper did not prevent that
intervening write. The retained-tuple binding and model decoder remain open.
A [selector-digit client](reviews/compact44-selector-graph-independent-audit/README.md)
has passed a paired replay and independent artifact audit. For the same symbolic
graph witnesses it derives Boolean selector digits and a zero forbidden digit
at the stated positive, bounded model positions; the origin is handled
separately. Retained-port and full cyclic-word interpretation remain open.
A [selector-period client](research/ordinary12-ipra-bridge/compact44-selector-period-prototype/README.md)
has compiled in a single-side exploratory run. It derives the selector digit
bound throughout each model period and handles the origin separately; the
forbidden index-1 digit is zero in every period. This remains conditional on
the symbolic graph and positive variables and does not identify the retained
ports or the graph's cyclic columns.
A [supported-slot and copy-position client](research/ordinary12-ipra-bridge/compact44-copy-support-prototype/README.md)
has compiled in an exploratory combined overlay. It extends the bound to
ordinary supported indices and proves it for the 41 symbolic kernel copy
positions under explicit positive and bounded model-position hypotheses. The
overlay's full companion and transitive ancestry, a coherent paired replay,
retained tuple and graph-column binding remain open.
A [common-period bit client](reviews/compact44-common-period-pair-independent-audit/README.md)
has passed a twelve-module-per-side paired replay and independent artifact
audit. It uses one graph-derived pair `N,w` to bound the selector and all 41
copy digits in each model period, including the origin and forbidden-selector
cases. Retained tuple binding and graph-column identification remain open.
The [two-band rotation client](reviews/compact44-two-band-pair-independent-audit/README.md)
has also passed a paired replay and independent artifact audit. It turns the
weighted congruence into two aligned bands and five bare rotations, assuming
the displayed model decomposition of `K`; it retains `w*C` separately. A
subsequent [graph-to-band client](reviews/compact44-graph-band-pair-independent-audit/README.md)
connects that result to the graph's same witnesses and checks the decomposition
for the distinct symbolic `paramKernel rho`. Its 21-module-per-side replay
and independent artifact audit passed, with the inherited provider and
point-in-time qualifications recorded in that audit. Neither result
identifies the retained coefficient bytes with the symbolic kernel, disposes
of the residual term, or supplies the full graph-column, machine or iPRA
equivalence.
An [external symbolic-K byte check](research/ordinary12-ipra-bridge/compact44-symbolic-k-external-byte-check/README.md)
reconstructs the parameterized kernel from the pinned finite data and matches
all retained original K bytes; a separate [external review](reviews/compact44-symbolic-k-byte-independent-review/README.md)
matches them by an independent Horner reconstruction. An author-side [finite
kernel certificate](research/ordinary12-ipra-bridge/compact44-k-finite-certificate-prototype/README.md)
also proves constituent position-separation and coefficient bounds in Lean.
An author-side [generic sparse-radix client](research/ordinary12-ipra-bridge/compact44-sparse-radix-generic-exploration/README.md)
proves finite weighted-list digit extraction under explicit aggregate bounds,
including duplicate positions. A subsequent author-side [sparse K family](research/ordinary12-ipra-bridge/compact44-sparse-k-family-exploration/README.md)
proves the symbolic `paramKernel r` is the weighted list sum and its
`Nat.ofDigits` form for arbitrary natural `r`. A later author-side [bound and
digit client](research/ordinary12-ipra-bridge/compact44-sparse-k-bound-exploration/README.md)
discharges the aggregate coefficient bound for `r ≥ 2^67` using a count bound,
and proves the corresponding digit and size statements without expanding K.
A separate [source review](reviews/compact44-sparse-k-bound-mathematical-source-review/README.md)
finds no defect in the inspected bound and digit argument. A subsequent
author-side [byte-window client](research/ordinary12-ipra-bridge/compact44-symbolic-k-byte-window-exploration/README.md)
proves the generic little-endian byte formula, including boundaries between
67-bit digits and zero padding, and specializes it to the symbolic kernel.
Its recorded checks include boundary-crossing and out-of-range examples. These
results do not yet establish equality with retained file bytes, gzip decoding,
the other kernel representation or the displayed tuple.
A further author-side [sparse-byte client](research/ordinary12-ipra-bridge/compact44-symbolic-k-retained-suffix-exploration/README.md)
establishes the symbolic natural kernel's exact bit bounds, a 9,171-byte
middle zero interval and a zero-padded suffix whose last nonzero byte is 8;
the corresponding retained bytes are checked externally, not bound in Lean.
Two further single-side explorations give alternative bounded representations
of that residual. The [bit-rotation client](research/ordinary12-ipra-bridge/compact44-bit-rotation-prototype/README.md)
represents multiplication by an arbitrary power of two modulo the word modulus
as a bit rotation, with a full radix-minus-one digit cap. The
[carry-input lemmas](research/ordinary12-ipra-bridge/compact44-band-carry-inputs-prototype/README.md)
instead reduce the residual modulo the word modulus and show that aligned
rotations preserve a supplied digit cap. Both are conditional model results,
not paired replays; neither establishes the clean predecessor, weighted carry
family, retained coefficient binding or internal iPRA endpoint.
The [fixed-graph temporal and generic carry clients](reviews/compact44-graph-temporal-carry-pair-independent-audit/README.md)
have now passed a seven-module-per-side replay and artifact audit. The former
composes the bit rotation with the symbolic graph's same witnesses and actual
exponent without an alignment premise, retaining the full-radix temporal digit
cap. The latter constructs a heterogeneous carry input for finitely many
aligned rotations and one bounded temporal word, assuming the weighted
congruence, output bound and mass inequality. These two clients are separate;
the later fixed-graph carry client below joins the concrete bands. The artifact auditor authored
some clients; the audit is not an independent mathematical review of them.
A separate [model stencil-slack client](research/ordinary12-ipra-bridge/compact44-model-stencil-slack-prototype/README.md)
checks that carry bound `1` satisfies the required mass inequality whenever
the aligned family's coefficient sum is at most the stated finite stencil
mass; it also checks the corresponding strict half-radix slack. This is an
author-side exploration: the concrete family-sum premise and clean
predecessor are not supplied by the lemma.
The [separated band-mass exploration](research/ordinary12-ipra-bridge/compact44-separated-band-mass-prototype/README.md)
checks the selector and copy sums and the two-band model inequality needed
for carry bound `1`, together with a generic indexed-family sum identity.
An initial specialization to the concrete flattened family exceeded the
kernel memory limit. A later [indexed-family exploration](research/ordinary12-ipra-bridge/compact44-indexed-band-mass-prototype/README.md)
splits the specialization into four modules and checks both the exact
concrete family mass and its model carry-one inequality. This is an
author-only result for the formal indexed family; its own statement does not
identify it with the graph's actual rotations and columns.
A subsequent [two-band flattening client](research/ordinary12-ipra-bridge/compact44-indexed-band-flatten-prototype/README.md)
checks the concrete indexed carry input with carry bound `1` on a coherent
author-side rebuild. It discharges the family mass inequality and flattens
the two rotated bands, while assuming the word and digit bounds, output
bound and split-band congruence. A later
[fixed-graph carry client](reviews/compact44-indexed-graph-carry-pair-independent-audit/README.md)
derives those premises from the same witnesses, yielding the concrete
indexed `CarryInput` with carry bound `1` from positive graph coordinates
and zero at the symbolic ports. Its eleven-module-per-side replay and artifact
audit passed, subject to the stated provider and authorship qualifications.
The temporal-clean and clean-carry clients below give a selected target, a
half-radix predecessor bound and carry reset for the symbolic graph; binding
the retained coefficients remains open.
An author-side [fractional-digit client](research/ordinary12-ipra-bridge/compact44-fractional-digits-prototype/README.md)
checks, in an arbitrary IΣ₁ model, the formula expressing an unaligned
67-bit quotient window using its two adjacent radix-67 digits. Its application
to cyclic wraparound is supplied by the later window clients; Boolean
adjacent digits alone do not give the strict half-radix bound in every case.
A subsequent [rotation-window exploration](research/ordinary12-ipra-bridge/compact44-rotation-adjacent-prototype/README.md)
composes this with a non-wrapping bit-rotation window under explicit model
position equations and word bounds. Its theorem does not cover cyclic wrap
or select a clean predecessor from graph data.
A separate author-side [wrapped-window client](research/ordinary12-ipra-bridge/compact44-wrapped-rotation-prototype/README.md)
checks the wholly wrapped case under explicit index equations and composes it
with the adjacent-digit identity. A third author-side
[straddling-window client](research/ordinary12-ipra-bridge/compact44-straddling-rotation-prototype/README.md)
checks the boundary-spanning formula and its adjacent-digit composition under
explicit model index and word-bound conditions. Their own statements do not
derive the case conditions from the graph.
An author-side [coverage and all-cases client](research/ordinary12-ipra-bridge/compact44-rotation-coverage-prototype/README.md)
now combines the three window cases for arbitrary in-range model positions.
It does not itself bound the selected source index by the word length or prove
the graph-specific support and clean-predecessor conditions. A subsequent
[bounded rotation client](reviews/compact44-rotation-windows-pair-independent-audit/README.md)
does bound that index for a reduced cut and records the zero-padded final
digit explicitly. Its fourteen-module-per-side replay and artifact audit
passed, retaining the audit's inherited-provider qualifications. That client
does not itself select a clean predecessor from the graph.
An author-side [clean-phase geometry client](research/ordinary12-ipra-bridge/compact44-clean-phase-geometry-prototype/README.md)
proves that, for any model shift, one of the two target phases lies outside
the compact blocker `[0,1065] ∪ {1095,2195,3296}`. It uses an interval
arithmetic certificate and bounded-model transfer, rather than enumerating
all shifts. A separate author-side [model support client](research/ordinary12-ipra-bridge/compact44-clean-model-support-prototype/README.md)
proves symbolic mask support is contained in that blocker and, assuming
positive-index `NoCarry` and an origin bound, obtains zero digits outside
the blocker and Boolean digits away from phase `1063`. A subsequent author-side
[graph/support/carry client](research/ordinary12-ipra-bridge/compact44-fixed-graph-support-carry-prototype/README.md)
joins those bounds to the same symbolic graph and carry witnesses, proving
the independently obtained lengths equal. Its own statement does not select a
clean predecessor or derive the carry reset.
An author-side [phase-neighbor client](research/ordinary12-ipra-bridge/compact44-clean-phase-neighbors-prototype/README.md)
also checks that the two preceding phases of any phase outside the blocker
avoid the exceptional position. A separate author-side
[clean-source client](research/ordinary12-ipra-bridge/compact44-clean-source-select-prototype/README.md)
transports these phase facts to full-word cyclic positions and conditionally
selects a zero source digit with two Boolean predecessors. It assumes the
two source-index phase equations. A later author-side
[fixed-graph safe-source client](research/ordinary12-ipra-bridge/compact44-fixed-safe-source-prototype/README.md)
obtains the selected zero and Boolean predecessor digits for an arbitrary
model offset from the symbolic graph's same witnesses. The later clean-carry
client connects that offset to the temporal rotation.
An author-side [temporal clean-numerics client](research/ordinary12-ipra-bridge/compact44-temporal-clean-numerics-prototype/README.md)
checks the model quotient/remainder split for the rotation shift and proves
the zero-target and half-radix predecessor bound assuming explicit two-digit
rotation formulas and the stated zero/Boolean source digits. Those formulas
are still hypotheses of the numerical result, not yet graph-derived facts.
Separate author-side [temporal window formulas](research/ordinary12-ipra-bridge/compact44-temporal-window-formulas-prototype/README.md)
now cover the aligned, non-wrapping, wholly wrapped and straddling cases under
explicit index and cut equations. Deriving those equations for the selected
graph target remains open. An author-side [cyclic-source branch client](research/ordinary12-ipra-bridge/compact44-temporal-source-branches-prototype/README.md)
derives the equations for all three fractional source-index orderings. A later
author-side [unified temporal-source client](research/ordinary12-ipra-bridge/compact44-temporal-source-unified-prototype/README.md)
checks target and cyclic-predecessor formulas for arbitrary in-range model
positions, including aligned shifts. A subsequent author-side
[fixed-graph temporal-clean client](research/ordinary12-ipra-bridge/compact44-fixed-temporal-clean-prototype/README.md)
combines these formulas with the graph's same witnesses and selects target
`4393` or `5495` where the temporal digit is zero and its cyclic predecessor
is at most `2^66`. The [fixed-graph clean-carry client](reviews/compact44-fixed-clean-carry-pair-independent-audit/README.md)
then proves the incoming carry is zero and the output digit equals the full
raw indexed column at that target. This is a conditional symbolic-graph
model result; its 33-module-per-side replay and independent artifact audit
passed with the recorded provider and authorship qualifications. Identifying the raw column with the
decoder, binding retained coefficients and the internal iPRA endpoint remain open.
A later author-side [clean-column band client](research/ordinary12-ipra-bridge/compact44-fixed-clean-bands-prototype/README.md)
decomposes that raw column into both selector/copy bands and five bare
rotation terms; the temporal contribution vanishes. Controlling the other
band and bare terms is supplied by a later author-side
[single-band client](research/ordinary12-ipra-bridge/compact44-fixed-single-band-prototype/README.md):
it proves their source phases lie outside the symbolic support blocker and
obtains the selected decoder-shaped band alone. A subsequent author-side
[selected-input client](research/ordinary12-ipra-bridge/compact44-selected-inputs-prototype/README.md)
derives Boolean bounds for its selector and copy digits and a `2^41` copy-word
bound using the same graph witness. A further author-side
[local high-mask client](research/ordinary12-ipra-bridge/compact44-selected-local-nocarry-prototype/README.md)
derives the selected band's required `NoCarry` condition from graph high
saturation. The author-side [selected local decoder](research/ordinary12-ipra-bridge/compact44-selected-local-decoder-prototype/README.md)
then proves its precise disjunction: either all selector digits and the copy
word are zero, or a selector is chosen and the copy word equals its row's
tile value. A later author-side [origin client](research/ordinary12-ipra-bridge/compact44-selected-origin-prototype/README.md)
uses the graph's origin digit to rule out the zero alternative and select row
`0` with its corresponding tile value. A further author-side [occupied-bit client](research/ordinary12-ipra-bridge/compact44-origin-occupied-prototype/README.md)
derives seven Boolean source digits equal to one, including positions `1095`,
`2195` and `3296`. Turning those occupied positions into neighboring decoded
rows, machine semantics, retained coefficient binding and the internal iPRA
endpoint remain open. A generic author-side [decoded-row shift client](research/ordinary12-ipra-bridge/compact44-decoded-shift-prototype/README.md)
shows that a decoded row satisfying its explicit Boolean and payload hypotheses
has selector `0` occupied at seven cyclic shifts. It does not prove the decoder
premises at those shifted positions. An author-side [overlap check](research/ordinary12-ipra-bridge/compact44-foreign-origin-overlap-prototype/README.md)
shows a concrete obstruction to reusing the same single-band proof at column
`5488`: its other band contains the nonzero origin digit, and the local high
mask digit there is zero. This is a limitation of that propagation route, not
a contradiction in the graph. An author-side [uniform phase and parity client](research/ordinary12-ipra-bridge/compact44-uniform-parity-prototype/README.md)
extends support-zero and the target-phase `NoCarry` facts across periods and
shows the output digit is even at positive in-range phases `2195` and `3296`.
Its raw-column evenness corollary still assumes a clean temporal column and
the stated carry conditions at that position; those conditions have not been
derived there. A later author-side [graph carry-parity client](research/ordinary12-ipra-bridge/compact44-graph-carry-parity-prototype/README.md)
uses the same fixed graph witnesses to prove, at every positive in-range
column of either phase, that the incoming carry is at most `1` and the sum of
the full raw column and incoming carry is even. It assumes no clean column;
the raw term still includes both bands, bare terms and temporal contribution.
A subsequent author-side [uniform parity-copy client](research/ordinary12-ipra-bridge/compact44-uniform-parity-copy-prototype/README.md)
combines the whole-block shift, reset and Boolean bounds to equate the
appropriate cyclic source digits at both phases. Its indices retain their
model cyclic form; it does not construct a global word or establish machine
semantics. A later author-side [block-copy client](research/ordinary12-ipra-bridge/compact44-fixed-graph-block-copy-prototype/README.md)
proves for every model `h<N` that the phase-`1095` digit in block `h` equals
the phase-`2195` and phase-`3296` digits in block `cyc(N,h,s)`, including
cyclic wrap. An author-side [occupied-orbit client](research/ordinary12-ipra-bridge/compact44-occupied-orbit-prototype/README.md)
proves the origin block is selected and selection is closed under the cyclic
`s`-successor. An author-side [internal occupied-orbit client](research/ordinary12-ipra-bridge/compact44-internal-occupied-orbit-prototype/README.md)
defines the occupancy predicate and proves by model `IΣ₁` induction that
every model step on that orbit is occupied, without coprimality. That client
alone does not prove all blocks occupied or identify `s` as a semantic machine stride. A
subsequent author-side [represented orbit-word client](research/ordinary12-ipra-bridge/compact44-represented-orbit-word-prototype/README.md)
constructs a model-definable selected-row function and a radix-1024 word of
length `N` for the same graph witnesses. A separate [mathematical review](reviews/compact44-represented-orbit-word-mathematical-review/README.md)
found no gap in the inspected induction, witness matching or word coding; it
is not a paired replay. An author-side [field-bit client](research/ordinary12-ipra-bridge/compact44-fixed-graph-field-bits-prototype/README.md)
derives same-witness source-bit equalities in the horizontal and vertical
field windows at all applicable model columns. An author-side
[field-marker extension](research/ordinary12-ipra-bridge/compact44-fixed-graph-field-markers-prototype/README.md)
includes the extra boundary marker positions in those equalities. Translating
the bits to tile-field matching and machine semantics remains open. An
author-side [all-block client](research/ordinary12-ipra-bridge/compact44-fixed-graph-all-blocks-prototype/README.md)
uses the horizontal marker to prove successor selection and then `IΣ₁`
induction to obtain a selected row at every model block `h<N`. A separate
[mathematical review](reviews/compact44-fixed-graph-all-blocks-mathematical-review/README.md)
found no gap in its inspected successor, wrap or induction argument; it has
not had a paired replay. A subsequent author-side [all-block word client](research/ordinary12-ipra-bridge/compact44-fixed-graph-all-block-word-prototype/README.md)
packs those rows and excludes the extra row `1` at every block. Field matching,
machine semantics, retained coefficient binding and the iPRA endpoint are not
conclusions of that client. A later author-side [tile-field matching client](research/ordinary12-ipra-bridge/compact44-fixed-graph-tile-match-prototype/README.md)
proves the horizontal and vertical field equalities for every model block of
the same represented word, including cyclic indexing. A separate [mathematical
review](reviews/compact44-fixed-graph-tile-match-mathematical-review/README.md)
found no gap in the inspected extraction and backward-cyclic matching. It has
not had a paired replay or established machine semantics or the iPRA endpoint.
An author-side [origin-and-match client](research/ordinary12-ipra-bridge/compact44-fixed-graph-origin-match-prototype/README.md)
also joins the initial row `0` to the same `N`, represented word and field
matches. The existing marked-word provider has a conflicting dependency
object, so a coherent source rebuild is needed before composing it. An
author-side [lookup bridge](research/ordinary12-ipra-bridge/compact44-field-lookup-bridge-prototype/README.md)
derives the old interface's cyclic matching conditions given the explicit
compact-field cast law, without assuming a positive or coprime stride. It
does not itself rebuild the marked-word provider or supply that cast law. A
subsequent author-side [local compact-word client](research/ordinary12-ipra-bridge/compact44-local-compact-word-prototype/README.md)
checks a concrete lookup cast and a distinct local word structure on the graph
provider; its identification with the old named interface is still uncompiled.
The [source-closure review](reviews/compact44-graph-marked-join-closure-review/README.md)
and [BusyBeaver addendum](research/ordinary12-ipra-bridge/compact44-graph-marked-join-plan/BUSYBEAVER-ADDENDUM.md)
record missing historical objects, differing provider objects and additional
source candidates; they are not a completed coherent build. An exploratory
runner has an independently reproduced [provider-shadowing guard gap](reviews/compact44-graph-marked-runner-review/README.md):
the test does not establish live compromise, but the run cannot authenticate
frozen direct resolution or substitute for a guarded paired build.
The [author-side rebuild observation](research/ordinary12-ipra-bridge/compact44-graph-marked-rebuild-prototype/README.md)
records 81 successful children before `ArithmeticWangTable` exhausted the
3,000 MB kernel limit; the overall build failed and supplies no table object.
A [single-module retry](research/ordinary12-ipra-bridge/compact44-wangtable-highmem-prototype/README.md)
also failed at the 6,000 MB kernel limit on `rows_goodC`; it does not establish
that declaration or the module. A subsequent [chunked author-side build](research/ordinary12-ipra-bridge/compact44-wang-table-chunk-explore/AUTHOR_RESULT.md)
compiled all 96 modules and the original-name table module; a separate
29-declaration axiom inventory also completed. Its [independent artifact and
source-assembly audit](reviews/compact44-wang-chunk-author-artifact-independent-audit/README.md)
passed, with exploratory seed/provider and inventory-binary qualifications;
this is not a paired or fully authenticated build.
A [22-module marked suffix](reviews/compact44-marked-suffix-final-author-artifact-independent-audit/README.md)
has now compiled on the author-side table provider and passed an independent
artifact audit. Under positive symbolic graph zero, its graph-halt client
obtains a halt at a model-internal time below `N`; this is not an external
halt or an iPRA proof. Earlier namespace and inventory-import failures and the
isolated corrections remain recorded. The successful build is single-side,
with inherited provider ancestry and receipt qualifications; it is not a
paired or fully authenticated rebuild.
A separate [converse construction plan](research/ordinary12-ipra-bridge/compact44-converse-construction-plan/README.md)
identifies the compact44-specific packing, calibration and witness assembly
still needed for the halt-to-graph direction; the differently parameterized
2011 construction cannot be applied directly. A six-module [halt-to-compact-word
client](reviews/compact44-halt-compact-author-artifact-independent-audit/README.md)
has since compiled on the author-side provider and passed an independent
artifact audit: a model-internal halt plus its three explicit dimension bounds
gives a definable compact word with finite cyclic neighbor matching. It does
not construct a graph zero. A subsequent [dimensions client](reviews/compact44-halt-dimensions-independent-artifact-review/README.md)
checks those three bounds and two controller size inequalities for the stated
powers, and specializes the word construction under the model halt hypothesis.
That author-side result passed a source/artifact review with the recorded
tooling and provider limitations. Other controller premises and the graph-zero
construction remain separate obligations. A [controller-unit plan](research/ordinary12-ipra-bridge/compact44-controller-unit-plan/README.md)
records recipe-derived residues and a proposed adaptation of the old
all-model lifting argument. A subsequent author-side [conditional unit client](research/ordinary12-ipra-bridge/compact44-controller-unit-prototype/README.md)
proves the inverse exists in all IΣ₁ models for the stated power dimensions,
assuming the concrete residue of `K` modulo `342946332593`. It does not prove
that residue for `paramKernel (2^67)`, identify the actual rank variation or
construct the dummy locations; its provider ancestry is inherited.
A separate author-side [Horner-residue client](research/ordinary12-ipra-bridge/compact44-symbolic-k-residue-prototype/README.md)
proves the required modular residue for the symbolic natural kernel. Its
provider differs from the unit client's, so applying the results together
requires a coherent same-provider rebuild. An [initial join attempt](research/ordinary12-ipra-bridge/compact44-symbolic-controller-join-prototype/README.md)
successfully rebuilt the four component stages on one author-side provider,
but its final client failed first at the elaboration recursion limit and then
at the kernel memory limit. A later [four-stage separated bridge](research/ordinary12-ipra-bridge/compact44-controller-abstract-bridge-prototype/README.md)
compiled the actual `paramKernel rho` unit theorem without a residue premise,
using an explicitly identified alias and separate equality transports. This
author-side model result passed an independent [source and artifact audit](reviews/compact44-controller-abstract-bridge-artifact-audit/README.md)
with inherited provider qualifications; the rank-variation identity and
construction obligations remain open.
A subsequent [symbolic rank-calibration client](research/ordinary12-ipra-bridge/compact44-symbolic-rank-calibration-prototype/README.md)
uses that unit to produce an abstract definable Boolean selector with the
stated congruence, under two explicit size and stride bounds. Its compact
controller source is a mechanically checked triangle-only adaptation; the
single-author run retains its documented linter warnings and inherited
provider limitations. An independent [source and artifact review](reviews/compact44-symbolic-rank-calibration-source-review/README.md)
passed for the inspected transformation and theorem. This does not establish safe physical dummy locations
or the packed-rank variation identity. A [chosen-dimensions client](research/ordinary12-ipra-bridge/compact44-chosen-controller-calibration-prototype/README.md)
discharges both bounds for explicit powers of `581197`, giving the abstract
calibration for every model computation bound; it inherits the same remaining
physical construction obligations. A [conditional variation client](research/ordinary12-ipra-bridge/compact44-conditional-rank-variation-prototype/README.md)
checks the exact symbolic rank-variation identity and calibrated congruence
assuming two valid packings, the stated cell perturbation, Boolean and
nonwrapping support, and the calibration congruence. It does not construct
either physical packing or prove the selected changes safe. A separate
[source review](reviews/compact44-rank-variation-mathematical-source-review/README.md)
found no defect in the inspected adaptation or algebra. A further
[realization-conditional client](research/ordinary12-ipra-bridge/compact44-controller-realizable-bridge-prototype/README.md)
combines chosen calibration with variation, assuming a valid initial packing
and a valid perturbed packing for every admissible selector; it does not prove
that uniform realization assumption. A separate [source review](reviews/compact44-chosen-rank-realization-source-review/README.md)
confirms that the same selector and packing witnesses are used throughout.
The [canonical perturbation client](research/ordinary12-ipra-bridge/compact44-canonical-perturbation-prototype/README.md)
defines the modified word explicitly, but still assumes that every admissible
perturbation preserves all packing conditions. A [pulse-preservation client](research/ordinary12-ipra-bridge/compact44-pulse-preservation-prototype/README.md)
reduces those conditions to a selector-independent single-pulse low-mask
fact and five explicit perturbed product and block facts, still assuming a
valid base packing. A checked chosen-rank client applies this reduction with
the five product/block facts required uniformly for admissible selectors. It
does not prove those remaining facts.
A [static-field client](research/ordinary12-ipra-bridge/compact44-packing-static-fields-prototype/README.md)
proves the chosen-dimension inequalities and three bounds for the exact
symbolic native masks. This exploratory mixed-provider build checks selected
direct overlaps, but inherits transitive and package limitations; the eight
word-dependent `PackingInput` fields and physical dummy safety remain open.
Separate source reviews of the [unit theorem](reviews/compact44-controller-unit-mathematical-source-review/README.md)
and [residue theorem](reviews/compact44-symbolic-k-horner-mathematical-review/README.md)
found no defect in the inspected arguments; these reviews predate the joined
client and do not audit it.
An [occupied-cell prototype](research/ordinary12-ipra-bridge/compact44-forward-local-cell-prototype/README.md)
proves a conditional local aggregate lemma on an existing author-side
coefficient provider; it does not construct its selector or payload
hypotheses, and its incremental build is not a paired replay or fresh closure.
A subsequent author-side [bounded-row input client](research/ordinary12-ipra-bridge/compact44-forward-cell-inputs-exploration/README.md)
constructs a one-hot selector and payload bits for each model row below 943
and discharges those local sum hypotheses. Uniform lookup from the compact
word is supplied by a later [same-provider word-cell build](research/ordinary12-ipra-bridge/compact44-word-cell-author-rebuild/README.md):
it compiles definable selector and payload-bit functions and the occupied
aggregate at every bounded word position. This is an author-side incremental
result; physical packing and the graph-to-iPRA connection remain open.
A later [sparse target-block client](research/ordinary12-ipra-bridge/compact44-word-target-nocarry-prototype/README.md)
proves no-carry against the symbolic high mask for the two occupied target
phases, including arbitrary model-length repetition. It does not identify
that sparse block with the complete kernel product or settle the other columns.
A conditional [packed-column client](research/ordinary12-ipra-bridge/compact44-word-product-column-prototype/README.md)
identifies the selected band at both target phases using explicit packed
selector and copy digit hypotheses. Its output equations retain the opposite
band, bare rotations, temporal digit and incoming carry, and assume the
corresponding `CarryInput`. A later [carry-input and packed-digit client](research/ordinary12-ipra-bridge/compact44-constructed-carry-input-prototype/README.md)
constructs that input for the exact symbolic cyclic product from explicit
radix and temporal bounds and transfers local cell-digit facts to the packed
word. The required cell construction and packed-source bounds remain open.
A [temporal-rotation join](research/ordinary12-ipra-bridge/compact44-temporal-constructed-carry-prototype/README.md)
derives the temporal bound and cyclic congruence directly from the packed
source bound, retaining the source digit cap and the other column terms.
A separate author-side [band-parity client](research/ordinary12-ipra-bridge/compact44-graph-band-parity-prototype/README.md)
expands this relation into both selector sums, five bare digits, the temporal
digit and incoming carry; even-weighted copy terms vanish modulo two. It does
not yet prove row propagation. A later author-side [simplified parity client](research/ordinary12-ipra-bridge/compact44-graph-simple-parity-prototype/README.md)
uses the model support bounds to eliminate both selector sums and all but one
bare digit at those phases. In the first period the occupied origin payload
sets that digit to `1`, so the temporal digit and incoming carry cannot both
be zero at either column. This is conditional on symbolic graph zero, not a
contradiction or a row-propagation theorem. The author-side
[fractional carry-one client](research/ordinary12-ipra-bridge/compact44-fractional-carry-one-prototype/README.md)
further proves that if the temporal bit-shift remainder is between `1` and
`65`, both temporal digits are even and both incoming carries equal `1`.
That client alone does not exclude those remainders. A later author-side
[fractional exclusion client](research/ordinary12-ipra-bridge/compact44-fractional-exclusion-prototype/README.md)
combines the carry fact with a model-wide half-radix temporal bound to exclude
remainders `1` through `64` under the symbolic graph hypotheses. Remainders
`0`, `65` and `66` remain open in that result. A separate author-side
[remainder-65 client](research/ordinary12-ipra-bridge/compact44-fractional-sixty-five-prototype/README.md)
excludes `65` using model cyclic phase separation and the exceptional-digit
bound. A subsequent author-side [uniform alignment client](research/ordinary12-ipra-bridge/compact44-fixed-graph-aligned-shift-prototype/README.md)
handles every positive remainder and proves that the graph's temporal exponent
is divisible by `67`. It remains conditional on symbolic graph zero and
positive coordinates and has not had a paired replay; a separate
[mathematical review](reviews/compact44-fixed-graph-aligned-shift-mathematical-review/README.md)
found no gap in the inspected argument. An author-side [whole-block shift client](research/ordinary12-ipra-bridge/compact44-fixed-graph-cell-shift-prototype/README.md)
further derives a reduced displacement of `8807*s` digits with `s<N` for the
same graph witnesses; a separate [mathematical review](reviews/compact44-fixed-graph-cell-shift-mathematical-review/README.md)
found no gap in the inspected argument. An author-side [uniform reset client](research/ordinary12-ipra-bridge/compact44-fixed-graph-uniform-reset-prototype/README.md)
then proves incoming carry zero at every in-range column of phases `2195`,
`3296`, `4393` and `5495`, and temporal target digit zero at the latter two
decoder phases. It does not assert temporal target zero at the parity phases,
identify `s` with a valid machine stride, or prove a global decoder or iPRA
endpoint. These later clients have not had paired replays.
An author-side [uniform graph decoder](research/ordinary12-ipra-bridge/compact44-uniform-graph-decoder-prototype/README.md)
now gives the single-band local decoder at every in-range column of phase
`4393` or `5495`, with Boolean inputs and the explicit alternative of an
all-zero configuration or a unique selected row with matching tile value.
It does not establish nonzero rows throughout the word or machine semantics.
A proposed [noncircular integrality-descent route](research/ordinary12-ipra-bridge/integrality-descent-analysis/README.md)
separates the missing graph inequalities, denominator certificates and
termination argument. Its finite identity checks and independent review do
not establish those unbounded claims or an iPRA derivation.
A [source-current difference-ring rebuild plan](research/ordinary12-ipra-bridge/difference-ring-build-plan/README.md)
has a separate [source-closure and resource review](reviews/ordinary12-difference-ring-plan-independent-audit/README.md);
two guarded builds of the 70-source coexistence closure subsequently passed
and matched, with an [independent artifact audit](reviews/ordinary12-coexistence-pair-independent-audit/README.md).
The two Lean files added by a later upstream merge are outside that closure;
the 70 pinned sources still matched the workspace at the audit. Provider
transitive/dynamic ancestry and the original Foundation wrapper exit retain
the audit's qualifications. The sampled resource monitor is not a continuous
disk reserve or hard per-build quota. This coexistence check is not an
ordinary-integrality or iPRA proof.
The subsequent graph-specific strong and auxiliary norm constructions and
exact index theorem above address that earlier circularity under their stated
hypotheses. These are model-level results, not an internal iPRA derivation.
The candidate's
compact44-labeled ports include `beta = 2^590069 - 1`, unlike the audited
13-variable 2011 ports with `beta = 2^94517 - 1`. A [finite full-tuple and
parent-graph binding](research/ordinary12-ipra-bridge/port-binding/README.md)
has been checked; its internal checker calibration remains a separate
prerequisite. The [compact44 calibration survey](research/ordinary12-ipra-bridge/compact44-calibration/README.md)
identifies parameterized model-level reuse, the hardwired 2011 boundary and
the remaining compiler/controller work. A [single-side exploratory controller-data
specialization](research/ordinary12-ipra-bridge/compact44-controller-data-prototype/README.md)
now compiles the modular residue and model coordinate surjectivity and
injectivity for width 590069 and modulus 581197, on a historical provider with
one recorded linter warning. It does not establish the full controller choice,
retained coefficient binding or an iPRA endpoint. A separate [controller-choice
specialization](research/ordinary12-ipra-bridge/compact44-controller-choice-prototype/README.md)
also compiled the choice and conditional rank-calibration statements in an
exploratory mixed-provider build. A later [same-side paired replay](research/ordinary12-ipra-bridge/compact44-controller-pair-prototype/PAIR_RESULT.md)
passed an [independent artifact audit](reviews/compact44-controller-pair-independent-audit/README.md).
Its endpoint parent was checked using an explicitly contextual historical
source view; the unchanged live-source parent audit still fails on the later
source refactor. No compact graph or retained K binding follows. The local [finite-sum selector/copy
equivalence](research/ordinary12-ipra-bridge/compact44-decoder-iff-prototype/README.md)
has passed an [independent artifact audit](reviews/compact44-decoder-iff-independent-audit/README.md)
under explicit bounds and an external finite index type. A later
[943-row specialization](reviews/compact44-943-decoder-independent-audit/README.md)
retains those conditional bounds; the [ordered table audit](reviews/compact44-943-table-independent-audit/README.md)
checks the finite Lean list against the pinned JSON externally. Neither result
proves the compiler or controller. A separate [finite relabeling audit](reviews/compact44-color-relabel-independent-audit/README.md)
matches the old 942-row table to 942 compact rows, subject to its explicit
manual source-formula interpretation. A subsequent [paired Lean replay](research/ordinary12-ipra-bridge/compact44-relabel-pair-prototype/README.md)
checks the corresponding 942-row list equality and all three supplied-array
permutations in 58 modules per side; its [independent artifact audit](reviews/compact44-relabel-pair-independent-audit/README.md)
passed. A [compact-specific bounded model lookup](reviews/compact44-table-lookup-independent-audit/README.md)
also has a paired and independently audited client for the color ranges and
row indices excluding 1. A [paired local row-matching client](reviews/compact44-row-match-independent-audit/README.md)
has also passed independent audit for bounded old-row indices. The external
JSON binding, actual neighbor existence, wrap and full tiling transport remain
separate. A [paired forward marked-word client](reviews/compact44-forward-word-independent-audit/README.md)
transports the supplied cyclic relations of an existing old word. A
[contextually replayed inverse lookup](reviews/compact44-contextual-inverse-independent-audit/README.md)
handles compact indices below 943 other than 1 and has a definability instance.
The [contextual exclusion client](reviews/compact44-contextual-exclusion-artifact-independent-audit/README.md)
rules out row 1 when its stated matching neighbor is supplied, including for
a supplied positive-period cyclic matching word. These replays use the
documented historical source view for their parent audits. A combined paired
reverse-word transport and construction of the required word remain open;
an author-only supplied-word equivalence does not construct one. An
[independent finite recipe reconstruction](reviews/compact44-selector-recipe-independent-audit/README.md)
recomputes the four retained integer payloads and the 8,807 mask digits;
this external calculation is not an all-model port calibration.

The [structured mask theorem](reviews/compact44-structured-mask-independent-audit/README.md)
constructs a block with the required three-way digit shape in an `IΣ₁`
model for an arbitrary support word, using external induction on the standard
block length. Its support is still a parameter: the result does not identify
the block with the retained MC coefficient or give an internal iPRA
construction. A separate [finite-list identity and model transfer](reviews/compact44-list-mask-independent-audit/README.md)
has matching paired replays and an independent audit; it likewise leaves the
specific support and retained-MC graph-port equality open. A subsequent
[concrete support specialization](reviews/compact44-concrete-mask-independent-audit/README.md)
has also passed independent audit: it checks the bit-exponent recipe and its
model digit classification. Identifying this symbolic value with the retained
MC bytes and the graph port remains a separate obligation. A further
[coherent symbolic-mask decoder](reviews/compact44-concrete-increment-independent-audit/README.md)
derives origin digit 1 and digit bounds at model indices below `8807*N` from
`N>0`, `C≥1`, and the explicitly assumed no-carry condition; it does not
derive that condition from the graph. A [paired composition](research/ordinary12-ipra-bridge/compact44-low-population-exact-prototype/README.md)
also proves the symbolic low-mask population is `589083`, without assuming
the finite support cardinality; its [independent audit](reviews/compact44-low-exact-independent-audit/README.md)
passed, while retained-port identification remains open. A [paired high-mask theorem](research/ordinary12-ipra-bridge/compact44-high-population-prototype/PAIR_RESULT.md)
proves population `986` for an explicit symbolic digit list and externally
compares its digits with retained `MF_source−β`; its independent artifact
audit passed. A [separate paired residue client](research/ordinary12-ipra-bridge/compact44-high-residue-prototype/PAIR_RESULT.md)
proves the symbolic value is `4 mod 8`; its [independent artifact audit](reviews/compact44-high-residue-independent-audit/README.md)
passed. The symbolic low-mask [evenness client](research/ordinary12-ipra-bridge/compact44-low-even-prototype/PAIR_RESULT.md)
has also passed its paired wrapper and [independent artifact audit](reviews/compact44-low-even-independent-audit/README.md).
Internal high-port equality remains open. The [conditional repeated-mask carry join](reviews/compact44-mask-carry-join-independent-audit/README.md)
handles the mixed digit caps under explicit hypotheses, but deriving those
hypotheses from the graph and proving clean temporal alignment remain open.
A [finite fractional-rotation check](research/ordinary12-ipra-bridge/compact44-fractional-clean-column/README.md)
exhibits a cap-respecting word for which no target has both zero temporal
contribution and predecessor contribution at most one. It also checks a
weaker half-radix predecessor bound for one clean target in every finite
shift/fraction case; its [independent finite audit](reviews/compact44-fractional-clean-independent-audit/README.md)
passed. Neither observation establishes that a graph solution
exists or supplies the arbitrary-model carry reset; applying the weaker bound
requires model-level rotation transport and a sufficiently sharp independent
bound on the other contributions. The author-side fixed-graph clean-carry
client above supplies those ingredients for the symbolic graph.
A [paired heterogeneous-carry prototype](research/ordinary12-ipra-bridge/compact44-heterogeneous-carry-prototype/README.md)
extends the all-model end-around carry to an individual digit cap for each
word in an external finite family. This allows a rotated temporal word to have
a larger cap than the other words; later clients above specialize the symbolic
graph decomposition and mass bound. Its [independent artifact audit](reviews/compact44-heterogeneous-carry-independent-audit/README.md)
passed with the inherited provider limitations recorded there.
A [conditional clean-predecessor client](research/ordinary12-ipra-bridge/compact44-clean-carry-reset-prototype/PAIR_RESULT.md)
has passed a paired replay and [independent artifact audit](reviews/compact44-clean-carry-independent-audit/README.md).
It shows that the stated local
predecessor and global carry bounds force the carry into the next column to
zero, and identifies that output digit under a further target-column bound.
The graph-specific decomposition, rotation transport and required inequalities
remain assumptions.
An [independently audited finite coefficient-mass calculation](reviews/compact44-coefficient-mass-independent-audit/README.md)
proves the 943-row selector and 41-copy totals in Lean, with the numerical
half-radix and heterogeneous-carry slack. Later clients above connect those
totals to the symbolic graph's indexed family.
A [finite coefficient-decomposition client](reviews/compact44-coefficient-decomposition-independent-audit/README.md)
has passed a paired replay and independent artifact audit for arbitrary
model-valued selector and copy functions. It does not prove that a graph-derived
cyclic column has that finite decomposition or supply Boolean, copy-bound and
no-carry hypotheses.
A [local coefficient decoder client](research/ordinary12-ipra-bridge/compact44-local-coefficient-decoder-prototype/README.md)
has compiled in a same-provider exploratory run: for explicitly Boolean
selector and copy inputs it composes the coefficient decomposition and copy
bound with the conditional decoder equivalence. It does not derive those
inputs or a local no-carry condition from the graph; paired verification remains
open.
A [partial-band rotation client](research/ordinary12-ipra-bridge/compact44-partial-band-rotation-prototype/README.md)
also compiled in a single-side exploration. It relates one aligned reflected
selector/copy band to the finite decoder expression; the other graph terms,
possibly fractional residual rotation, carry reset and retained K binding are
not supplied by that theorem.
A [conditional two-band congruence](reviews/compact44-two-band-pair-independent-audit/README.md)
has passed a three-module-per-side paired replay and independent artifact
audit. It combines the aligned reflected bands and five monomials while leaving
`w*C` separate and assuming the symbolic K decomposition. The full column,
fractional residual and retained bytes remain open.
A [direct symbolic-K graph client](reviews/compact44-direct-symbolic-k-pair-independent-audit/README.md)
has passed a seven-module-per-side paired replay and independent artifact audit.
Its definition is a distinct Lean expression until equality with the retained K
bytes and displayed coefficient is proved; no machine semantics or internal
iPRA endpoint follows from it.
A [manuscript
reconstruction](research/manuscript115-reconstruction/README.md) records that
another compact44-labeled tuple differs in its `K` value, so the label alone
does not identify the ports.
The [17-variable degree-32 candidate](research/aq22-positive-binding-survey/README.md)
is a further five-binding AQ22 reduction with independently checked finite
substitution, positivity and degree calculations. Its Lean transport and
internal iPRA endpoints compiled in a guarded historical author run and
passed an independent artifact audit. A later historical pair matched all
44 additions and passed an [independent complete-result audit](reviews/ipra-aq17-historical-pair-independent-audit/README.md).
The [16-variable degree-32 candidate](research/aq17-positive-signed-binding/README.md)
has a separately audited finite positivity and substitution argument. Its Lean
transport and iPRA clients compiled in a guarded historical author run and
passed an independent artifact audit. A later [historical pair](reviews/ipra-aq16-historical-retry-pair-terminal/README.md)
matched all 52 additions and passed an [independent complete-result audit](reviews/ipra-aq16-historical-retry-pair-independent-audit/README.md).

The [51-variable degree-4 equation](equation4.pdf) has a no-premise
[native endpoint](Lean/DiophantineConsistency/IPRANamedValues51Native.lean)
for its exact shifted fixed-port literal. Its [focused guarded comparison](reviews/ipra-named51-native-verification/README.md)
matched the native runs and separately replayed model source. This is a
historical-provider result for the mapped Foundation refutation predicate;
the author-only 848-module ancestor and package-transitive and dynamic-import
ancestry remain inherited. The display and exact degree are checked separately
by finite computations.

The [50-variable degree-4 equation](equation4-50.pdf) replaces the signed
rank-seed pair by one positive variable. Its exact shifted fixed-port literal
has a no-premise [native endpoint](Lean/DiophantineConsistency/IPRANamedValues50Native.lean),
and its [focused guarded comparison](reviews/ipra-named50-native-verification/README.md)
matched five rows and 11,694 guarded files. The model equivalence uses the
positivity of the first natural port; the instantiated fixed ports meet that
condition. This retains the historical provider and inherited ancestry
qualifications above. The displayed circuit and exact degree are separately
checked by finite computations.

The [49-variable degree-4 equation](equation4-49.pdf) combines the rank-seed
reduction with a positive direct-Q coordinate. Its exact shifted fixed-port
literal has a no-premise [native endpoint](Lean/DiophantineConsistency/IPRANamedValues49Native.lean).
The [focused guarded comparison](reviews/ipra-named49-native-verification/README.md)
matched seven rows and 11,762 guarded files, retaining the same historical
provider and inherited ancestry qualifications. The display and exact degree
are checked separately by finite computations.

The [47-variable degree-4 equation](equation4-47.pdf) eliminates two positive
linear coordinates from the 49-variable graph. Its exact shifted fixed-port
literal has a no-premise [native endpoint](Lean/DiophantineConsistency/IPRANamedValues47Native.lean),
and the [focused guarded comparison](reviews/ipra-named47-native-verification/README.md)
matched nine rows and 11,850 guarded files. This retains the historical
provider and inherited ancestry qualifications above; the display and exact
degree have separate finite checks.

The [46-variable degree-4 equation](equation4-46.pdf) replaces a signed root
pair with one positive coordinate. Its exact shifted fixed-port literal has a
no-premise [native endpoint](Lean/DiophantineConsistency/IPRAZ46Native.lean),
and its [focused paired replay](reviews/adaptive-square-sums46-native-replay/README.md)
matched 14 modules and all twelve rebuilt model objects. This retains the
historical provider and inherited ancestry qualifications above; the display
and exact degree have separate finite checks.

The [44-variable degree-4 equation](equation4-44.pdf) replaces the signed
transport and skew pairs with positive coordinates. Its exact shifted
fixed-port literal has a no-premise [native endpoint](Lean/DiophantineConsistency/IPRAZ44Native.lean),
and its [focused paired replay](reviews/adaptive-square-sums44-native-replay/README.md)
matched nine modules and all seven rebuilt model objects. The model theorem
uses natural port vectors, with the fixed integer ports connected by the
checked cast theorem. Historical provider and inherited ancestry qualifications
remain; the display and exact degree have separate finite checks.

The candidate [native object theory](Lean/DiophantineConsistency/IPRANativeTheory.lean)
uses the existing finite primitive-recursive function-code language, native
defining equations, successor and order axioms, intuitionistic Leibniz
equality and parameterized quantifier-free induction. Its guarded author and
independent suffix replays have passed. [`IPRAStandardTheory`](Lean/DiophantineConsistency/IPRAStandardTheory.lean)
now identifies it with a standard presentation: `standardTheory` takes
reflexivity, replacement `x = y → A(x) → A(y)` for **atomic** `A` only, the same
defining, successor and order axioms, and successor-step `A(0) → ∀x (A(x) →
A(S x)) → ∀x A(x)` quantifier-free induction with arbitrary parameters.
`leibniz` derives replacement for every formula from the atomic instances, and
`provable_iff : standardTheory ⊢ φ ↔ nativeTheory ⊢ φ` follows with the
existing successor-step conversions. [`IPRAStandardCurrentEndpoint`](Lean/DiophantineConsistency/IPRAStandardCurrentEndpoint.lean)
states the 14-variable equivalence in `standardTheory`, both with the native
negation of the mapped refutation predicate and with the Gödel–Gentzen image of
Foundation's ZFC consistency sentence. On 2026-11-01 it built with Lake's
ordinary trace-checked rebuild from the Lean sources of commit `66da84a9e7`
(92 project modules recompiled), and its
[checks](Lean/DiophantineConsistency/IPRAStandardCurrentEndpointChecks.lean)
report only `propext`, `Classical.choice` and `Quot.sound`. This is an
author build, not an independent replay packet. A later [16-module guarded
author extension](reviews/ipra-standard-current14-author-trial/README.md)
over the fresh AQ29 author provider passed, as did a separate [artifact audit](reviews/ipra-standard-current14-author-independent-audit/README.md).
It is a historical hybrid. A later [paired replay](reviews/ipra-standard-current14-historical-pair-terminal/README.md)
matched all 16 additions and passed an [independent complete-result audit](reviews/ipra-standard-current14-historical-pair-independent-audit/README.md).
A later single [fresh-project rebuild](research/current14-standard-fresh-rebuild-preflight/README.md)
compiled the 1,000-module source-declared closure from an empty project-object
tree, with an observed launcher exit of zero and no source drift at its final
check. An independent [artifact audit](reviews/current14-fresh-base-independent/README.md)
passed for its recorded sources, direct imports, outputs and target axiom
reports. This is one rebuild, not a paired replay; package-transitive,
dynamic and transient-mutation ancestry remains inherited. A subsequent
[matrix-free port assembly and endpoint](research/current14-mf-base-only-endpoint-attempt02/README.md)
compiled together on that base. Its Lean theorem gives an outer-level
existential port tuple satisfying the four structured printed recipes and an
`iPRA ⊢ no-zero ↔ ¬refutation` derivability statement for that same tuple.
The runner exited 0 and a separate [artifact audit](reviews/current14-mf-base-only-attempt02-terminal/README.md)
passed for both clients and their six axiom reports. This is one client run,
followed by a [same-source replay](reviews/current14-mf-base-only-replay-terminal-independent/README.md)
that exited successfully and matched both objects, direct dependencies and
axiom reports. Both runs use the same base and package provider; the mapped
Foundation refutation predicate and inherited external ancestry retain their
stated interpretation and qualifications. A
separate [translated-consistency client](research/current14-mf-translated-endpoint/README.md)
has also compiled on the same tuple and base, giving iPRA derivability of the
biconditional with Foundation's mapped Gödel–Gentzen-translated consistency
sentence; its actual process exit and terminal artifact audit passed.
The first supervised [printed-port extension attempt](reviews/current14-extension-v2-failure/README.md)
exited 1 before compiling a module because its dependency guard rejected two
identical `Init` paths reported by Lean. A reviewed v3 retry compiled all 61
extension modules, exited successfully, and passed a separate terminal
artifact audit; it is not a paired replay and inherits package-transitive and
dynamic ancestry. The subsequent coherent two-client build compiled the
four-port assembly but failed when importing the structured endpoint because
Lean reported a duplicate `Matrix.map.eq_1` declaration. The subsequent
matrix-free join above avoids that conflicting dependency closure.
A [rational-leaf 64-operation client](research/rational-carrier64-lean-identity/README.md)
checks that its complete literal graph equals the 65-row Carrier65 arithmetic
front over any commutative ring under `beta*Urank=MF` and `Wrank=MC−MF`. Its
[independent audit](reviews/rational-carrier64-lean-identity-independent/README.md)
checks the row transcription and direct artifacts without replaying Lean.
A checked [rational specialization](research/rational-carrier64-lean-specialization/README.md)
now gives pointwise and positive-integer-zero equivalence for arbitrary integer
ports with nonzero beta. A separate [current-base identity](research/rational-carrier64-current14-base-draft/README.md)
binds the 65-row value to integer evaluation of the fresh current14 expression
without the historical Carrier65 object. A [current-base rational
specialization](research/rational-carrier64-current14-specialization/README.md)
checks the same-valuation positive-integer-zero equivalence for arbitrary
integer ports with nonzero beta. A separate [current14 beta theorem](research/rational-carrier64-current14-actual-port-split/README.md)
checks nonzeroness of the actual first port without expanding it. A first
[combined actual-port attempt](research/rational-carrier64-current14-actual-port/README.md)
hit Lean's memory limit before producing an object. A split [actual-port
external client](research/rational-carrier64-current14-actual-external/README.md)
now checks the same-positive-integer-valuation zero equivalence at the exact
current14 ports. A [same-base pair](research/rational-carrier64-current14-pair/README.md)
checks that external equivalence together with the existing iPRA derivability
for the integer `noZero14` sentence. It is not an internal rational-leaf
sentence. A [cleared integer client](research/rational-carrier64-cleared-ipra/README.md)
selects the existing normalized 65-row syntax, proves its no-zero sentence
definitionally equals `noZero14`, and reuses its iPRA derivation. Rational-to-
integer evaluation remains external. A [cleared-pair client](research/rational-carrier64-cleared-pair/README.md)
checks that external same-valuation equivalence together with the iPRA
derivation for the explicit cleared integer sentence on the same base. Its
[same-source replay](research/rational-carrier64-cleared-pair-replay/README.md)
matched the original object and log using the same captured providers.
Displayed-file binding and an internal rational-language transfer remain
separate, and the maintained integer-leaf count is unchanged. A [finite affine screen](research/rational-carrier64-affine-leaf-screen/README.md)
found no sub-64 replacement within its stated target-row family and sampled
moduli at the separate reversed2521 ports; it does not cover current14 fixed
ports or prove a general operation lower bound.
The separate finite PDF binding retains its decoder and rank-recipe boundary.
A [structural source checker](research/current14-tex-syntax-structural-audit/README.md),
with a separately implemented [independent review](reviews/current14-tex-syntax-structural-independent/README.md),
compares the displayed positive domain, 22 arithmetic abbreviations and boxed
equation with `expressionAt`, including coordinate and port positions. It
strengthens the earlier manual comparison but does not interpret PDF, verify
the printed coefficient recipes or supply a Lean file-semantics theorem.
A [checked decimal-seed theorem](research/current14-seed-lines-binding/README.md)
now identifies 715 explicit Lean decimal digits with the imported machine seed;
its [independent review](reviews/current14-seed-lines-binding-independent/README.md)
separately checks those digits against the TeX and PDF text extraction. This
does not formalize PDF semantics or authenticate the inherited seed object's
source ancestry.
An existing [four-port recipe assembly](research/current14-literal-port-assembly/README.md)
states structured Lean identities for all four printed coefficient recipes
using captured providers. A separately developed [integer low-mask binding](research/current14-lowmask-integer-binding/README.md)
reproves the low-mask slot using a generic radix support identity. The newer
matrix-free join checks the mathematical recipe transcription against the
endpoint tuple; its correspondence to TeX and compressed coefficient files,
and any formal PDF semantics, remain separate. The results retain the provider
qualifications recorded in their receipts.
The language keeps `<` as a
symbol fixed by its explicit definition `x < y ↔ ltBit(x,y) = 1`. In the
equality-only language, [`IPRAReferenceCurrentEndpoint`](Lean/DiophantineConsistency/IPRAReferenceCurrentEndpoint.lean)
states the same equivalence in the reference theory with `<` erased; it and
the `nativeToReference` closure also have an ordinary Lake author build on
2026-11-01, without independently authenticated full dependency ancestry (see
[IPRA_AXIOMATIZATION.md](IPRA_AXIOMATIZATION.md)). The candidate is neither classical
`PRATheory.PRA` nor merely the negative translation of that theory. The
historical package provider is now partly unavailable. A rebuilt Foundation
object already differs from its recorded historical hash; a successful replay
mixing the new objects with historical project objects would not by itself
establish sound compatibility. The reproducible [mixed-provider counterexample](reviews/lean-mixed-provider-counterexample/README.md)
shows that even a clean axiom report and direct-import guards can miss an
incompatible transitive object. Recovery requires authenticated matching
historical inputs or a coherent rebuild of the affected dependency closure,
with package-transitive and dynamic ancestry separately accounted for. This
experiment does not establish an inconsistency in the actual project.

A fresh Foundation build's receipt records a successful inner Lake exit and
140 targets; independent checks rehashed the declared inputs and artifacts.
The outer build-driver exit was not captured. See the [provider evidence](reviews/foundation-provider-recovery/README.md)
and [independent audit](reviews/foundation-provider-independent-audit/README.md).
A two-run source-only rebuild of the AQ29 endpoint's 1,210-module declared
project closure completed from empty project object trees. After launch, upstream edits changed
`PRAWitnessCalculus.lean` and several `ZFCinPA` sources in that frozen closure,
so the result concerns the historical snapshot, with 15 recorded workspace
source drifts. The [terminal observation](reviews/fresh-project-pair-terminal/README.md)
records both successful runs and the 1,210-row match; a separate
[artifact audit](reviews/fresh-project-pair-independent-audit/README.md) passed.
Package-transitive and dynamic ancestry remain outside this build's scope.

The exact schemes are summarized in [IPRA_AXIOMATIZATION.md](IPRA_AXIOMATIZATION.md).
The induction scheme advances by the syntactic term `n + 1`, whereas the
language also has a distinct successor code. The project proves their equality
and [same-language derivability equivalence](Lean/DiophantineConsistency/IPRASuccessorTheoryEquivalence.lean)
with the successor-step formulation, and `IPRAStandardTheory.provable_iff`
extends this to atomic-only replacement.
Classical formulas use negation-normal syntax, so interpreting a classical
implication by first expanding it as `¬A ∨ B` would give a different, generally
stronger intuitionistic formula than `A → B`. In particular, the intended
induction axioms must be constructed with the intuitionistic implication
connective rather than obtained by an unchecked syntactic embedding of the
classical induction formula.

An existing reusable starting point is
[`FoundationTheoryGG.theory_intuitionistic`](Lean/DiophantineConsistency/FoundationTheoryGG.lean),
which transforms a classical proof over any suitable language into an
intuitionistic proof of its Gödel–Gentzen translation over translated axioms.
The [expanded-language conditional bridge](Lean/DiophantineConsistency/IntuitionisticPRABridge.lean)
and its [literal 14-variable client](Lean/DiophantineConsistency/IntuitionisticPRACurrent.lean)
now have guarded author and independent replays over a verified prefix of the
equation build. They keep the classical derivation, all translated-axiom proofs and,
where applicable, the final target-comparison proof as explicit hypotheses.
They do not discharge those hypotheses or define native iPRA; the full
equation provider and external ancestry retain the limits in their
[replay packet](reviews/ipra-theory-transfer-prefix-replay/README.md).
The separately replayed [iff translation](Lean/DiophantineConsistency/IPRAIffGG.lean)
unpacks the translated classical comparison into a comparison of translated
sides. It does not identify the translated refutation side with ordinary
intuitionistic consistency.
The classical PRA source-current construction in
[PRA_PROVABILITY_PLAN.md](PRA_PROVABILITY_PLAN.md) can supply the starting
proof. The following list records the proof plan; later entries record
progress and remaining replay obligations for its individual steps:

1. Identify the defined native candidate with a standard intuitionistic PRA
   presentation, including its full primitive-recursive language and allowed
   induction parameters. Done by `IPRAStandardTheory.provable_iff`, for the
   language with `<` as an explicitly defined symbol; the endpoint in that
   theory is `IPRAStandardCurrentEndpoint.ipra_current_iff_consistency`.
2. Revalidate the checked translated-axiom transfer after the merge and join
   it to the current equation proof. All classical PRA axiom images have been
   derived in the candidate; decidability and stability facts for the final
   consistency comparison remain separate.
3. Prove that the translated conclusion entails the intended literal
   intuitionistic equivalence, for both the no-zero formula and the selected
   arithmetized ZFC consistency predicate. It is not enough to identify these
   only in the standard model or to assume a generic conservation theorem.
4. Combine the resulting proof existence with coherent, source-authenticated
   equation and classical-PRA dependencies for each selected equation.

The focused [quantifier-free translation](Lean/DiophantineConsistency/IPRAQuantifierFree.lean)
establishes a useful syntactic special case: Gödel–Gentzen translation
preserves quantifier-freeness, commutes with finite universal closure, and
translates a classical negative equality to literal intuitionistic negated
equality. That does not require equality decidability. An author and an
independent strict suffix replay have passed; their parent and external
transitive ancestry are inherited as documented in the
[replay packet](reviews/ipra-quantifier-free-replay/README.md). This does not
address the arithmetized consistency predicate or the iPRA axiom images.
The separate [native induction syntax](Lean/DiophantineConsistency/IPRANativeInduction.lean)
uses intuitionistic implication and the exact `n + 1` term; it and the
[mapped no-zero identity](Lean/DiophantineConsistency/IPRAMappedNoZero.lean)
have also passed author and independent suffix replays. The native schema is
not yet a complete iPRA theory, and eligibility of translated matrices is
not a derivation of translated classical induction axioms.
The first native axiom-image result,
[successor nonzero](Lean/DiophantineConsistency/IPRANativeAxiomImage.lean),
has author and independent suffix replays. All five primitive-recursive
[defining-equation images](Lean/DiophantineConsistency/IPRANativeEquationImages.lean)
have also passed author and independent suffix replays; these do not discharge
the equality images. The separate
[basic-axiom images](Lean/DiophantineConsistency/IPRANativeBasicImages.lean)
now cover all three basic axioms and have passed author and independent
suffix replays. Equality reflexivity, symmetry, transitivity, arbitrary-arity
function congruence, and relation congruence have now all been translated.
The independently degree-certified 13-variable, 87-operation candidate
has [preliminary classical and native clients](reviews/pra87-translated-preliminary/README.md)
that compiled on an audited surviving-object overlay. A subsequent guarded
[38-module author and independent replays](reviews/ipra87-bundle-followup-translated-join-independent-pass/README.md)
have passed with matching rows on the classical bundle snapshot. This native
theorem concerns translated refutation; source refresh and its coherent join
with the separately established native consistency comparison remain open.

The [13-variable native translated-refutation client](Lean/DiophantineConsistency/IPRA86TranslatedRefutation.lean)
has also compiled in a [preliminary provider union](reviews/ipra86-translated-refutation-preliminary/README.md)
with no additional theorem hypothesis. That union has a recorded partial
object audit but the original 86-side compile environment was not fully
reauthenticated. Subsequent [35-module guarded author and independent replays](reviews/ipra86-bundle-followup-translated-join-independent-pass/README.md)
have passed with matching rows on the authenticated classical bundle snapshot.
Later source refresh and a coherent join with the separately established
ordinary native consistency comparison remain open.

The exact 14-variable client in
[IPRACurrentTranslatedRefutation.lean](Lean/DiophantineConsistency/IPRACurrentTranslatedRefutation.lean)
now has matching guarded author and independent replays on the explicitly
historical source snapshot, and matching author/independent bundle-followup
replays have since passed. It proves native-theory equivalence of its literal
no-zero sentence with negation of the GG-translated Foundation refutation
predicate. The subsequent [literal native-consistency wrapper](Lean/DiophantineConsistency/IPRACurrentNativeZFC.lean)
has now passed matching six-module fixed-source replays and an independently
repeated [comparison](reviews/ipra-current-native14-fixed-verification/README.md).
Those earlier runs inherited a confirmed project-object environment mismatch.
The later [73-module repair](reviews/ipra-frozen-repair-v2-verification/README.md)
rebuilds the affected project closure; both repair peers and their independent
comparisons match. The literal 14-variable wrapper was rebuilt on that repaired
parent and its [independent comparison](reviews/ipra-current-native14-repaired-verification-peer/README.md)
matched all six outputs, logs, warnings and inputs. Both 14-variable runs
recorded ten workspace-source drifts, so a source-current replay remains open.
The 848 ancestor remains author-only, with package-transitive and dynamic
ancestry inherited.

The [complete GG transfer](Lean/DiophantineConsistency/IPRAFullGGTransfer.lean)
combines every classical PRA axiom image and has matching guarded suffix
replays on source/object-matched historical parents. This proves that a
classical candidate-PRA proof translates to a proof of its GG image in the
native candidate; it does not identify ordinary intuitionistic consistency
with that translated image, and the post-merge source closure remains to be
revalidated.
The [translated induction body](Lean/DiophantineConsistency/IPRAInductionGGBody.lean)
has author and independent suffix replays: it proves intuitionistically that
the GG image of Foundation's exact `succInd` body is equivalent to the
implication-shaped induction body for the translated matrix. Closing its
free parameters has also passed author and independent suffix replays in
[IPRAInductionGGClosure.lean](Lean/DiophantineConsistency/IPRAInductionGGClosure.lean),
including the exact Foundation `univCl'` form. Identifying that closed body
with the native finite-parameter schema and deriving the full axiom from it
remain to be checked.
The [finite-matrix construction](Lean/DiophantineConsistency/IPRAInductionFiniteMatrix.lean)
has also passed author and independent suffix replays. It constructs an open,
finite-parameter matrix from each actual Foundation open induction matrix and
proves that its translated induction instance belongs to the native schema;
it does not yet identify that instance with the exact closed Foundation body.
The later [induction-axiom transfer](Lean/DiophantineConsistency/IPRAInductionAxiomGG.lean)
completes that identification: for an intuitionistic theory containing the
native induction schema, it derives the GG image of every actual Foundation
open-induction axiom. Author and independent suffix replays passed; comparison
of their hashes and the inherited external ancestry are recorded separately.
The other PRA axiom families still require their own translations.
The [native-theory specialization](Lean/DiophantineConsistency/IPRAInductionNativeGG.lean)
has also passed author and independent coherent suffix replays: it removes the
schema-inclusion premise for the candidate `nativeTheory` itself.

The chosen refutation sentence `rho` is the actual Foundation
`provabilityPred ZFC ⊥`, and its source consistency sentence is definitionally
`¬rho`. Although `rho` has a checked Σ₁ hierarchy certificate, its displayed
definition is not simply a visibly bounded matrix. The existing classical
PRA proof of `rho → ∃ b, bnd rho b` uses classical model completeness; it is
not an intuitionistic PRA proof. Its Gödel–Gentzen translation is now
constructed in [IPRAZFCRefutationBoundGG.lean](Lean/DiophantineConsistency/IPRAZFCRefutationBoundGG.lean):
the source-directed author and independent replays passed for the exact Foundation
ZFC refutation predicate, with matching source, object and full-log rows. This
gives the translated implication, not an unnegated intuitionistic witness.
After the witness-calculus merge, a [58-module source-directed rebuild](reviews/ipra-zfc-bound-postmerge-replay/README.md)
passed matching author and independent replays against the frozen historical
parent. Its recorded project and external ancestry is still inherited. A later
upstream refactor changed the bound endpoint and made `PRAConBForward` relevant;
a [six-module certificate refresh](reviews/ipra-zfc-bound-certificate-replay/README.md)
has now passed matching author and independent replays, with the inherited
ancestry boundary stated there. A later [historical single-provider join](Lean/DiophantineConsistency/IPRADeepBoundJoin.lean)
has independently replayed the translated bound together with the exact ZFC
deep-stability client, discharging its bound premise. Its native equality
decision and remaining deep-matrix stability proofs were explicit there. A
subsequent [single-provider equality join](Lean/DiophantineConsistency/IPRADeepEqualityJoin.lean)
has matching guarded author and independent replays and discharges native
equality decision as well. The sole explicit input to that comparison is the
finite-list `DeepNeed` stability-witness schema; inherited ancestry and
current-source limitations are recorded in its receipt. A [witness-family
packer](Lean/DiophantineConsistency/IPRANativeWitnessFamily.lean) converts an
explicit uniform stability family into the required witness, and a checked
[disjunction helper](Lean/DiophantineConsistency/IPRANativeDisjunctionWitness.lean)
combines one child's decision with the other's stability. Their child proofs
and common-valuation shape hypotheses remain explicit.
The analogous HA normalization uses bounded decisions and finite
double-negation shifts derived with HA induction. The iPRA construction
instead transfers classical primitive-recursive characteristic certificates
using native open decision and a recursive GG comparison, as described
below. For the exact mapped `bnd rho` matrix,
[PRARhoBoundedCharacteristic.lean](Lean/DiophantineConsistency/PRARhoBoundedCharacteristic.lean)
derives a Σ₀ hierarchy certificate and existence of a classical PRA Boolean
characteristic code, with matching guarded replays. The subsequent native
matrix comparison is established by the bounded induction and literal client.

For open classical NNF formulas, [IPRAOpenAtomDecision.lean](Lean/DiophantineConsistency/IPRAOpenAtomDecision.lean)
constructs native decidability and the implication from the GG translation to
the native formula when proofs deciding its actual atoms are supplied. The
matched [author](reviews/ipra-open-atom-decision-author.md) and
[independent](reviews/ipra-open-atom-decision-independent.md) replays retain a
historical provider boundary. This does not itself supply those atom decisions
or treat bounded quantifiers. A [zero-atom specialization](Lean/DiophantineConsistency/IPRAZeroAtomDecision.lean)
handles every open NNF formula built from equalities or inequalities between
arbitrary terms and zero, assuming an explicit native zero-decidability proof;
its author and independent replays match on a historical provider.
A separately replayed [subtraction implication](Lean/DiophantineConsistency/IPRASubSuccZeroNative.lean)
proves `(Sx − y = 0) → (x − y = 0)` in the native theory without an extra
arithmetic premise. A second matched replay proves
`(u − S(v) = 0) → pred(u − v) = 0` natively; see
[IPRASubPredZeroNative.lean](Lean/DiophantineConsistency/IPRASubPredZeroNative.lean).
The native theory now proves **universal equality decidability** without an
extra arithmetic premise. [IPRANativeEqualityDecidable.lean](Lean/DiophantineConsistency/IPRANativeEqualityDecidable.lean)
constructs the proof object; its guarded author and independent replays match.
The project, Foundation and package ancestry of the selected provider remains
historical. On that provider, [IPRANativeOpenDecidable.lean](Lean/DiophantineConsistency/IPRANativeOpenDecidable.lean)
constructs free-variable decisions for all open NNF formulas and order atoms,
and open-formula stability, with no extra proof premise. Its author and
independent replays match; it does not establish bounded-search stability.
A [native selector certificate](Lean/DiophantineConsistency/IPRABoundedSelector.lean)
now proves, for each primitive-recursive test code, that any zero witness
below a bound makes the fixed search output a zero witness below that bound.
It transfers a classical open certificate using native open-formula stability;
matched guarded replays retain the inherited provider boundary. This selector
alone does not establish bounded existential stability or characteristic
correctness. A [generic selector-stability client](Lean/DiophantineConsistency/IPRASelectorStability.lean)
proves existential stability from explicit selector, selected-instance
stability, and characteristic-correctness proofs; its guarded replays match.
A [checked open-characteristic client](Lean/DiophantineConsistency/IPRASelectorOpenCharacteristic.lean)
now discharges selected-instance stability using native open decision, while
retaining fresh-witness forward correctness, the selector implication and
selected-instance reverse correctness as explicit premises. Binding the
characteristic-correctness premises to the actual bounded matrix remains
to be checked. The [concrete search binding](Lean/DiophantineConsistency/IPRASelectorSearchBinding.lean)
now supplies the selector implication from the actual `searchCode`, leaving
only the two pointwise characteristic-correctness directions explicit; its
matched guarded replays retain historical ancestry. A [bit-convention lemma](Lean/DiophantineConsistency/IPRABitConvention.lean)
now converts `isZero(t)=0` to `t=1` for a known bit with matching replays,
without assuming that a quantified child formula is decidable. The [actual
`notCode` composition](Lean/DiophantineConsistency/IPRANotBit.lean) and a
[generic characteristic transfer](Lean/DiophantineConsistency/IPRACharacteristicTransfer.lean)
now have matching guarded replays. The latter obtains native one/zero
correctness and child decision from the classical certificates and an explicit
per-instance child GG-to-native proof. The [bounded-child step](Lean/DiophantineConsistency/IPRABoundedChild.lean)
now combines this transfer with the selector: for a Σ₀ child and arbitrary
term valuation it constructs stability of the guarded bounded existential,
assuming only a uniform GG-to-native comparison for that child. Its
[author and independent replays](reviews/ipra-bounded-child-replay/README.md)
match, subject to their stated inherited-provider boundary. This is an
induction step, not yet a comparison theorem for all bounded formulas.

The [structural GG-to-native comparison](Lean/DiophantineConsistency/IPRABoundedInduction.lean)
now covers all zero-level hierarchy formulas of either polarity, uniformly
over term valuations. The open case uses native open decidability; disjunction
derives child decisions from classical characteristics and recursive
comparisons; the bounded-quantifier cases use the child comparisons and the
selector-based existential step. Matching guarded author and independent
replays are documented [here](reviews/ipra-bounded-induction-replay/README.md);
their inherited object and package ancestry remains qualified.

The [direct ZFC client](Lean/DiophantineConsistency/IPRAWholeMatrixZFC.lean)
accepts this kind of whole-matrix comparison and discharges the translated
witness bound without a separate `DeepNeed` witness list. The
[literal bounded-rho specialization](Lean/DiophantineConsistency/IPRABoundedRhoZFC.lean)
now proves the exact mapped ZFC comparison without additional theorem
premises; matching scoped author and independent replays are recorded
[here](reviews/ipra-bounded-rho-scoped-author.md) and
[here](reviews/ipra-bounded-rho-scoped-independent.md). Those replays retain
historical project/Foundation and fallback-package ancestry boundaries.
Subsequent [package-pinned author](reviews/ipra-bounded-rho-pinned-author.md)
and [independent](reviews/ipra-bounded-rho-pinned-independent.md) replays
also match; they authenticate all 11,316 fallback files actually loaded by
the traced client and check compilations. Package and project source-object
ancestry remains inherited, and the later upstream erasure change requires a
current-source join.

The [equation-composition client](Lean/DiophantineConsistency/IPRAEquationComposition.lean)
has passed matching scoped replays, conditional on the equation and ZFC
inputs. The [86- and 87-operation endpoint declarations](Lean/DiophantineConsistency/IPRAAdaptiveNativeZFC.lean)
now compile without theorem premises in two matched 236-module fixed-snapshot
replays; their [verification receipt](reviews/ipra-adaptive-native-fixed-continuation-verification/README.md)
records full output, log and direct-input comparisons. The [ancestry audit](reviews/ipra-inherited-object-ancestry-audit/README.md)
found two inherited objects built against a different recorded dependency.
A subsequent independently matched [73-module repair](reviews/ipra-frozen-repair-v2-verification/README.md)
rebuilt the affected fixed-source project closure and rechecked both endpoint
axiom reports; its independent project-closure and source-origin audits are
linked in the repair evidence. These results remain historical snapshots, with
the 848 ancestor author-only and package-transitive/dynamic ancestry inherited.
The 1,099-source survey's 258-module source-directed rebuild has now passed
both Lean replays and two byte-matching guarded comparisons, covering 258 rows
and 10,148 guarded files; see the [comparison](reviews/ipra-current-repaired-build-verification/README.md)
and [terminal observations](reviews/ipra-current-repaired-build-terminal-observations/README.md).
Both runs saw no workspace drift initially and six edited sources at the end:
`PRAWitnessFormulaRec`, `PRAWitnessPR`, `PRAWitnessZFCAxioms`, and
`ZFCinPA.LStepAnd`, `LStepBasic`, and `LStepEx`. This is therefore a matched
fixed-snapshot result, not a source-current replay. An independently checked
[preliminary impact scan](reviews/ipra-current-repaired-postmerge-preliminary-v3/README.md)
sized a source-and-recorded-environment reverse closure at 107 modules; the
guarded successor described below has since been replayed. The 848 ancestor
remains author-only, with package-transitive and dynamic ancestry inherited.

The six-edit 107-module successor has since passed both Lean replays and two
byte-matching guarded comparisons, covering 107 rows and 11,518 guarded files;
see the [comparison](reviews/ipra-current-repaired-six-drift-verification/README.md)
and [terminal observations](reviews/ipra-current-repaired-six-drift-terminal-observations/README.md).
Both runs observed no initial workspace drift, then the later
`ZFCinPA.SeparationKernel` edit at their final scans. The comparison therefore
establishes the six-edit fixed snapshot, rather than a current-source result.
The subsequent 172-module source-directed successor has also passed two Lean
replays and byte-matching independent comparisons, covering 172 rows and
13,488 guarded files; its [comparison](reviews/ipra-current-repaired-eleven-drift-verification/README.md)
and [terminal observations](reviews/ipra-current-repaired-eleven-drift-terminal-observations/README.md)
record the results. Both started without workspace drift and ended with four
later edits: `PRAWitnessVectors`, `PRAWitnessZFCAxioms`, `ZFCinPA.UniformStatement`,
and `ZFCinPA.TranslationCore`. It therefore establishes a historical snapshot.
The 159-module successor has since passed both Lean replays and matching
author/independent comparisons, covering 159 rows and 15,183 guarded files;
see its [comparison](reviews/ipra-current-repaired-post172-verification/README.md)
and [terminal observations](reviews/ipra-current-repaired-post172-terminal-observations/README.md).
The builds began without drift and ended with later edits to `ZFCinPA.LGlueCodes`,
`LevelCodeTower`, `SetCongruence`, and `UniformStatement`, so this is a matched
historical snapshot. The subsequent 120-module successor passed matched
replays and comparisons, and its 351-module successor has now also passed both
Lean builds and two byte-matching independent comparisons. The latter covers
351 rows and 19,369 guarded files; its [comparison](reviews/ipra-current-repaired-post120-verification/README.md)
and [terminal observations](reviews/ipra-current-repaired-post120-terminal-observations/README.md)
record actual exits. Its source snapshot started with one workspace drift and
ended with seven, so it is historical rather than a current-source closure.
The inherited 848-project and external ancestry limitations still apply.

The construction proves the open-induction invariant
`x−y≠0 ∨ (y−x≠0 ∨ x=y)`. Its [base case](Lean/DiophantineConsistency/IPRADifferenceInvariantBase.lean)
is checked, and its successor case uses the native positive
[subtraction reconstruction](Lean/DiophantineConsistency/IPRAReconstructClosure.lean)
`y−x=0 ∨ x+(y−x)=y`. The resulting
[successor bridge](Lean/DiophantineConsistency/IPRAReconstructBridge.lean)
`y−Sx=0 → (y−x≠0 → Sx=y)` and its open-term family are rebuilt on the same
provider as the quantified induction step. The [forward difference theorem](Lean/DiophantineConsistency/IPRANativeDifferenceForward.lean)
was similarly joined with native zero decidability. The intermediate modules
retain their stated explicit premises; the equality endpoint discharges them.

The native positive addition identities `x+0=x` and `x+S(y)=S(x+y)` have
also been checked by [direct defining-equation proofs](Lean/DiophantineConsistency/IPRAAddRecursion.lean),
with matching author and independent replays. The companion
[successor-left identity](Lean/DiophantineConsistency/IPRASuccLeft.lean)
`S(x)+y=S(x+y)` is also checked natively with parameterized open induction.
The analogous direct native
[subtraction equations](Lean/DiophantineConsistency/IPRASubArithmetic.lean)
`x−0=x`, `x−S(y)=pred(x−y)`, and `pred(0)=0` have also passed matching
replays; these are positive equalities, not merely their GG images.

The theory now proves zero decidability without an additional premise. The
[checked native proof](Lean/DiophantineConsistency/IPRAZeroStepNative.lean)
translates the classical PRA proof of `x + 1 = S(x)` to obtain its
intuitionistic double negation; native Leibniz equality and successor
nonzeroness then prove `x + 1 ≠ 0` without eliminating the double negation.
Native open induction yields `∀ x, x = 0 ∨ ¬(x = 0)`. The author and
independent [guarded replays](reviews/ipra-zero-decidable-native-replay/README.md)
match, retaining the historical parent-object and external-ancestry boundary
stated there. This step establishes only equality with zero; the later general
equality, order and bounded-formula comparisons are described above.
Independently, the ordinary positive
`∀x, x + 1 = S(x)` has now been proved directly from native defining equations
and Leibniz equality in [IPRAAddOneDirect.lean](Lean/DiophantineConsistency/IPRAAddOneDirect.lean),
with matching [guarded replays](reviews/ipra-addone-direct-replay/README.md).
This proof has no object-theory decidability premise. The native theory also
proves `∀x (x = 0 ∨ x = S(pred x))` by quantifier-free induction; see
[IPRAPredReconstruct.lean](Lean/DiophantineConsistency/IPRAPredReconstruct.lean)
and its [matched replays](reviews/ipra-pred-reconstruct-replay/README.md).
A separate [sub-self derivation](Lean/DiophantineConsistency/IPRANativeSubSelf.lean)
proves `∀x, x − x = 0` from an explicit zero-decidability proof by translating
the classical theorem and eliminating double negation only for equality with
zero; its author and independent replays match. The eventual composition with
the unconditional zero-decidability provider still requires an authenticated
join of their historical dependencies.
A fixed-parameter induction on one
argument cannot simply invoke its induction hypothesis at a changed parameter;
the corresponding quantified induction matrix is not quantifier-free.

It may suffice to translate the existing *classical* witness-bound proof,
instead of deriving an intuitionistic unnegated witness bound. If iPRA can
identify the translated bounded matrix with its ordinary interpretation up
to the needed double negation, and prove that an ordinary bounded witness
implies `rho`, the translated bound can potentially yield `rhoᴺ → ¬¬rho`.
Together with the other implication and the intuitionistic
`Derivation.neg_doubleNegation` lemma, this would compare the two consistency
sentences without extracting a witness from a double negation. The later
literal bounded-rho client above now carries out this plan on a scoped provider.
The pure logical final step has an independently replayed proof-producing
lemma in [IPRARefutationNegationLogic.lean](Lean/DiophantineConsistency/IPRARefutationNegationLogic.lean):
it assumes proofs of `ordinary → rhoᴺ` and `rhoᴺ → ¬¬ordinary` and derives
the equivalence of `(¬rho)ᴺ` with `¬ordinary`. Its
[theory-context extension](Lean/DiophantineConsistency/IPRARefutationNegationTheory.lean)
has also passed author and independent replays, allowing both premises to be
proved in an arbitrary intuitionistic theory. The first premise, from a native
interpretation of a classical negation-normal formula to its GG translation,
is now proved generically in
[IPRANativeForwardTheory.lean](Lean/DiophantineConsistency/IPRANativeForwardTheory.lean)
and has author and independent guarded replays. The reverse direction for the
actual refutation predicate is supplied by the later bounded-rho client.
For the literal Foundation ZFC source sentence, the separately guarded
[one-premise client](Lean/DiophantineConsistency/IPRAFoundationZFCNegationOnePremise.lean)
now proves the desired consistency comparison for any intuitionistic theory
from the explicit backward double-negation premise. Author and independent
suffix replays passed, with the inherited HA/ZF/Foundation/package boundary
recorded in their receipts; this one-premise client itself does not discharge
the arithmetic premise.
The [language-mapped client](Lean/DiophantineConsistency/IPRAFoundationZFCMappedNegation.lean)
and a generic [witness-bound logic bridge](Lean/DiophantineConsistency/IPRARefutationWitnessBridge.lean)
have also passed author and independent suffix replays. The latter keeps all
three implications about a proposed bound as explicit premises; it neither
supplies those proofs nor yet identifies the bound with the literal ZFC one.
The [literal-bound specialization](Lean/DiophantineConsistency/IPRAFoundationZFCWitnessBound.lean)
now chooses exactly `∃ b, bnd rho` and has passed both author and independent
suffix replays, retaining all three implication premises. It also checks the
bounded-matrix hierarchy certificate. Those premises and the larger proof
chain have not thereby been established in iPRA.
The separately replayed [structural erasure](Lean/DiophantineConsistency/IPRABoundedErasure.lean)
proves the native bounded body implies the native unbounded body for closed
arithmetic NNF semisentences under term valuations, using intuitionistic
logic alone. The [outer-existential erasure](Lean/DiophantineConsistency/IPRABoundedExistsErasure.lean)
has also passed author and independent suffix replays in the arithmetic
language. The later mapped client and bounded-rho comparison discharge the
corresponding obligations on their scoped provider.

The repository's HA transfers and existing equation-side HA endpoints may
provide proof-system and negative-translation lemmas. HA has stronger
induction, so an HA proof alone does not establish an iPRA proof. Likewise,
Lean's classical metatheory for proving existence of a derivation is distinct
from adding classical logic to the object theory.

## Additional characteristic-code route

The [historical upstream plan](research/ipra-upstream-plan-20261031.md)
proposes reusing the classical bounded characteristic and search theorems by
negative translation, then recovering a native bounded-matrix comparison
using intuitionistic decidability. This is a possible route, not a checked
replacement for those constructive obligations: the translated bit equations,
bounded-search correctness, and quantifier cases must all be justified in
native iPRA. Its direct negation-normal reading of `succInd` must not be used
as native induction, for the implication reason explained above.

## Further questions: frontier equations without an iPRA endpoint

Recorded 3 November 2026. Every equation with a Lean Con(ZFC) proof in the
tree now also has native and standard iPRA endpoints in the tree. That covers
the README's proof-status list, the CURRENT2011 carrier forms, the two
nine-unknown equations, and AQ22–AQ40. Two groups remain outside that
statement:

- **The ordinary 12-variable, 95-operation free-J graph.** Its all-model
  equivalence is a research prototype whose import closure has 462 prototype
  modules; 81 module names have several competing variants. Joining that
  equivalence to the positive-model adapter in one coherent build is the
  active rebuild described at the top of this file.
- **The delivered package frontier of
  [con-zfc-diophantine-forms](con-zfc-diophantine-forms/README.md).**
  Examples are ten positive unknowns in 75 operations at degree 402
  (package 163), and nine positive unknowns in 420 operations (package 101).
  These have manuscript proofs and finite replays, but no Lean Con(ZFC)
  proof, external or internal. An iPRA endpoint for any of them first
  needs that Lean proof.

Update, 3 November 2026. The CURRENT2011-tuple frontier point of package 188,
the 14-positive 67/94 equation (ordinary strong norm), now has native,
standard and equality-only endpoints
([`ModelCarrier94`](Lean/DiophantineConsistency/ModelCarrier94.lean)). Every
other package frontier point inspected (packages 72, 101, 113, 115, 163, 170,
184 and 193: the ten-, eleven-, twelve- and thirteen-positive low-operation
forms and the nine-positive form) is built on the compact BFS943/H2082 tuple
`beta = 2^590069 - 1`. For that tuple the native source-to-halting calibration
is not yet in the tree; it is the compact44 rebuild described at the top of
this file. Kernel stages for one of them (package 163's 75/402) are tracked in
[research/ten-positive-ipra/PLAN.md](research/ten-positive-ipra/PLAN.md).

Update, 3 November 2026 (later). The compact44 calibration and the
12-variable endpoint are now in the tree
([promotion record](reviews/compact44-source-promotion/README.md),
[`Compact44/IPRAOrdinary12`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary12.lean)).
That closes the first group above. The compact-tuple packages still need their
own reductions to the outer data `CompactSymbolicModelIff.p` and
`ArithmeticMachineRun215`. These can now import the tree modules instead of
prototype providers.

The 94-, 92-, 91-, 90- and 89-operation 12-variable graphs followed
([`Compact44/IPRAOrdinary12Chain`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary12Chain.lean),
[record](reviews/ordinary12-chain-source-promotion/README.md)). The
speculative 88- and 86-operation graphs remain conditional research.

So did package 115's 13-positive 87 / 51 free-J frontier point
([`Compact44/IPRAOrdinary13`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary13.lean),
[record](research/ordinary13-freej87-endpoint/README.md)). Its tail factors
give the strong and auxiliary equations directly, so it reduces to the
calibrated 95-operation literal in every `IΣ₁` model.

Package 72's 13-positive 28 / 98 point followed on 4 November 2026
([`Compact44/IPRAOrdinary72`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary72.lean),
[record](research/ordinary13-p72-endpoint/README.md)). It needed its own
soundness and converse, because it permits transport quotient one, which no
free-J zero has.

- Its forward direction reaches halting through the six
  `CompactLeafFacts.LeafFacts`, on which the compact44 halting chain is now
  also stated (`Compact44/Facts/`).
- So any further compact44 equation needs only those six facts and a
  converse.

Its fourteen-positive sibling, 72's 24 / 101, followed on the same day
([`Compact44/IPRAOrdinary72P14`](Lean/DiophantineConsistency/Compact44/IPRAOrdinary72P14.lean),
[record](research/ordinary13-p72-endpoint/README.md#the-fourteen-positive-sibling-p14)).
It promotes the product `E = XY` to an unknown, with residual `E − XY`. So its
zeros are P13's in every `IΣ₁` model, and its bridge composes with P13's.

Package 65's 26 / 92 followed
([`Compact44/IPRAPositive65`](Lean/DiophantineConsistency/Compact44/IPRAPositive65.lean),
[record](research/fourteen-p65-endpoint/README.md)). Its main carrier is P13's
divided by `β`, so P13's window, early, exact and power sections apply.
`P72Exact.exact_ordinary` now takes the ordinary strong norm, which 65 has
natively, and P13's `exact` is its corollary.

Package 64's 30 / 83 followed
([`Compact44/IPRAPositive64`](Lean/DiophantineConsistency/Compact44/IPRAPositive64.lean),
[record](research/fourteen-p64-endpoint/README.md)). It needed:

- a local norm minimum for its `Σ squares − 1` finalizer (`P64Norm`);
- an early congruence for the modulus `Y²` (`P64Early`);
- carrier-free cores of P13's sections (`P72Exact.indices_ordinary`,
  `P72Power.power_of_mod`).

A subsequent [captured-provider replay](research/fourteen-p64-independent-replay/README.md)
rebuilt the eight P64 modules with one import shim and passed an independent
[artifact review](reviews/p64-captured-replay-independent/README.md); it is
not a clean full-transitive rebuild. The missing pinned package files were
[restored and externally verified](research/fourteen-p64-payload-provenance/RESTORATION.md),
but file-to-Lean port equality remains outside that check. A restricted
[local rewrite screen](research/p64-local-rewrite-search/README.md) found no
smaller graph in its enumerated families and proves no global lower bound.

The separate 14-positive q³ quotient of P64 has 81 operations and externally
checked degree 68. Its [all-model positive-zero equivalence](research/fourteen-p64-qcube-existence-draft/README.md)
with P64 holds for each natural port tuple, and its
[endpoint client](research/p64-qcube81-ipra-draft/README.md) checked the
native, standard and equality-only iPRA proof-existence statements for the
Lean graph at the symbolic compact44 tuple. The statements use the selected
mapped Foundation refutation negation. These are guarded checks against
temporary providers, not a paired end-to-end replay or an audit of full
project, package, dynamic and search-path ancestry. The finite graph and
degree checks and the retained payload/display correspondence remain
external; no Lean filesystem, gzip, JSON or PDF semantics is asserted. See
the [candidate record](research/p64-qcube81-candidate/README.md).

The [80-operation absorption](research/p64-qcube80-candidate/README.md) retains
14 positive variables and has externally checked degree 68. For arbitrary
natural ports, its checked [actual-zero remainder bound](research/fourteen-p64-qcube80-gap-draft/README.md)
establishes `s < r0`. The [positive-zero equivalence](research/fourteen-p64-qcube80-existence-draft/README.md)
proves both directions with the 81 graph in the stated IΣ₁ models, and the
[iPRA endpoint client](research/p64-qcube80-ipra-draft/README.md) checks the
native, standard and equality-only proof-existence statements for the Lean
graph at the symbolic compact44 ports, using the selected mapped Foundation
refutation negation. These guarded checks inherit captured-provider ancestry;
they are not a complete transitive rebuild. The finite graph and degree checks
and retained payload/display correspondence remain external, with no Lean
filesystem, gzip, JSON or PDF semantics asserted. No global minimality is
claimed.

The [79-operation first-root graph](research/p64-qcube79-candidate/README.md)
also has 14 positive variables and externally checked degree 68. Its
[actual-zero root bound](research/fourteen-p64-qcube79-gap-draft/README.md)
establishes `ell < t`; the checked [positive-zero equivalence](research/fourteen-p64-qcube79-existence-draft/README.md)
then gives both directions with the 80 graph for arbitrary natural ports in the
stated IΣ₁ models. The [iPRA endpoint client](research/p64-qcube79-ipra-draft/README.md)
checks native, standard and equality-only proof-existence statements for the
Lean graph at symbolic compact44 ports and the selected mapped Foundation
refutation negation. These checks inherit captured-provider ancestry, and do
not constitute a complete transitive rebuild. The degree and finite graph
checks, retained payload/display correspondence, and filesystem/gzip/JSON/PDF
semantics remain external; no global minimality is claimed.

The [78-operation shifted-residual graph](research/p64-qcube78-candidate/README.md)
retains 14 positive variables and externally checked degree 68. Its checked
[actual-zero residual theorem](research/fourteen-p64-qcube78-split-draft/GRAPH.md)
establishes that the shifted first residual is 1; the checked
[positive-zero equivalence](research/fourteen-p64-qcube78-existence-draft/README.md)
then proves both directions with the 79 graph on the same valuation for
arbitrary natural ports in the stated IΣ₁ models. Its [iPRA endpoint client](research/p64-qcube78-ipra-draft/README.md)
checks the native, standard and equality-only proof-existence statements for
the Lean graph at symbolic compact44 ports and the selected mapped Foundation
refutation negation. These checks inherit captured-provider ancestry and do
not constitute a complete transitive rebuild. The finite graph and degree
checks, retained payload/display correspondence, and filesystem/gzip/JSON/PDF
semantics remain external; no global minimality is claimed.

The [77-operation unit-product graph](research/p64-qcube77-candidate/README.md)
retains 14 positive variables; its externally checked degree is 90, a tradeoff
against the 78 graph's degree 68. The checked [positive-zero equivalence](research/fourteen-p64-qcube77-unit-draft/README.md)
establishes both directions with the 78 graph on the same valuation for
arbitrary natural ports in the stated IΣ₁ models. Its [iPRA endpoint client](research/p64-qcube77-ipra-draft/README.md)
checks native, standard and equality-only proof-existence statements for the
Lean graph at symbolic compact44 ports and the selected mapped Foundation
refutation negation. These checks inherit captured-provider ancestry and do
not constitute a complete transitive rebuild. Finite graph and degree checks,
retained payload/display correspondence, and filesystem/gzip/JSON/PDF
semantics remain external; no global minimality is claimed.

Two additional 76-operation proposals are under investigation. The
[independent-y graph](research/p64-qcube76-independent-y-candidate/README.md)
has 14 positive variables and externally checked degree 104. Its
[mathematical witness-map argument](research/p64-qcube76-independent-y-analysis/README.md)
has an independent [source review](reviews/p64-qcube76-independent-y-math-independent/README.md).
The generated Lean graph, [generic model bounds](research/p64-qcube76-independent-y-guarded-check/README.md)
and [ring bindings](research/p64-qcube76y-binding-guarded-check/README.md)
passed bounded checks against captured providers. The guarded [model split and main-root check](research/p64-qcube76y-graph-model-guarded-check/README.md),
[actual-zero size bound](research/p64-qcube76y-size-guarded-check/README.md),
[strict-root guard](research/p64-qcube76y-strict-guarded-check/README.md), and
[old-root nonzero guard](research/p64-qcube76y-oldroot-guarded-check/README.md)
also pass. The [model witness maps](research/p64-qcube76y-witness-guarded-check/README.md)
and [positive-zero equivalence](research/p64-qcube76y-join-guarded-check/README.md)
now check for arbitrary natural ports in the stated IΣ₁ models. The guarded
[iPRA client](research/p64-qcube76y-ipra-guarded-check/README.md) checks the
native, standard and equality-only proof-existence statements for the
symbolic Lean graph and selected mapped Foundation refutation negation. The
checks do not rebuild complete provider ancestry; external payload/display
identification remains separate.
An independent [eleven-stage receipt audit](reviews/p64-qcube76y-chain-receipt-independent/README.md)
checks the recorded direct-object chain and axiom logs without rerunning Lean.
A [source-closure plan](research/p64-qcube76y-source-closure-plan/README.md)
identifies 689 additional project modules and 42 research modules for a
prospective coherent replay on top of the currently running 14-variable base.
It is a source survey, not a replay or authentication of the existing objects.
A [restricted local rewrite screen](research/p64-qcube76y-local-rewrite-search/README.md)
found no smaller candidate in its enumerated families and proves no global
lower bound.

The separate [transport-coordinate graph](research/p64-qcube76-transport-candidate/README.md)
has 14 positive variables and externally checked degree 90. Its direct
reverse substitution requires `C<q−F`. The [changed-port and conditional
fixed-port transformations](research/p64-qcube76-boundary-obstruction/README.md)
and the [generalized fixed-port analysis](research/p64-qcube76-fixed-port-boundary/README.md)
show why a universal same-tuple inequality needs additional hypotheses; they
are conditional on suitable seed tuples and construct no graph zero. The
fixed-port analysis has an independent [review](reviews/p64-qcube76-fixed-port-boundary-independent/README.md).
Neither a fixed-port existence counterexample nor an iPRA endpoint follows.

A distinct [72-operation free-main experiment](research/p64-qcube72-free-main-obstruction/README.md)
removes the scaled gamma carrier. A paper-level forward positivity argument
and an exact partial obstruction to the direct reverse divisibility are
recorded. A [generic Lean positivity lemma](research/p64-qcube72-forward-model-guarded/README.md)
checks the required root inequality under explicit hypotheses; a further
[guarded graph theorem](research/p64-qcube72-forward-graph-draft/README.md)
now derives its hypotheses at every positive 76Y zero and supplies a positive
model-natural free-main gap. The generated [72-operation graph and forward map](research/p64-qcube72-free-main-candidate/README.md)
now pass guarded Lean checks: every positive 76Y zero yields a positive zero
of the new graph at the same natural ports in the stated models. An
[independent review](reviews/p64-qcube72-free-main-independent/README.md)
checks the graph, direct receipt chain and theorem scope without rerunning
Lean. The reverse map and zero-existence equivalence remain open. A
[full symbolic 72-zero](research/p64-qcube72-full-zero-mod-q-obstruction/README.md)
at different explicit natural ports violates the required carrier congruence
even modulo `q`; an [independent review](reviews/p64-qcube72-full-zero-mod-q-independent/README.md)
checks the argument. This refutes the direct pointwise inverse at that zero,
not an alternative witness construction or compact44 equivalence. A
[fixed-coordinate rank analysis](research/p64-qcube72-fixed-coordinate-rank-obstruction/README.md)
derives an additional necessary residue for a class of normalizations and
proves `q ∣ h` for standard-integer zeros; neither result settles the
compact44 converse. A guarded Lean [carrier-scale bridge](research/p64-qcube72-model-carrier-draft/README.md)
and graph client now prove `q ∣ h` for every positive 72-graph zero at natural
ports in the stated `IΣ₁` models. The checks retain their direct-provider
ancestry qualifications and do not yield a reverse witness map. A checked
[main-root bridge](research/p64-qcube72-main-root-draft/README.md) also
constructs and classifies the oriented Pell root while retaining its carrier
equation. A checked [large-`c` client](research/p64-qcube72-actual-large-draft/README.md)
derives the signed-half-index size bound at actual zeros with `q≥33`; its
specialization and remaining norm/window composition are separate. A
checked [residual split](research/p64-qcube72-residuals-draft/README.md)
extracts the five required zero/unit equations at actual 72 zeros.
The [conditional signed-half client](research/p64-qcube72-conditional-rank-draft/README.md)
identifies the main index with a supplied positive rank when its half-window
and natural norm identities are supplied. The [strong natural norm](research/p64-qcube72-natural-norms-draft/README.md)
and signed auxiliary natural norm are now extracted at actual zeros. A checked
[composition](research/p64-qcube72-ranked-main-draft/README.md) identifies the
main Pell coordinates at the actual graph rank assuming `q≥33`, rank positivity
and `2*rank<c`; deriving that window at graph zeros remains open. A [monolithic rank-window
attempt](research/p64-qcube72-actual-rank-window-draft/README.md) stopped at its
RSS guard without a Lean diagnostic or theorem object. A later [generic split](research/p64-qcube72-actual-rank-window-split-attempt02/README.md)
checks rank positivity and `R+1<q⁴` at actual zeros assuming the two port-mask
inequalities; an [independent artifact review](reviews/p64-qcube72-generic-rank-window-independent/README.md)
confirms its stated direct-provider scope. The first compact specialization
stopped at its memory guard; a later [opaque-port client](research/p64-qcube72-compact-port-opaque-attempt02/README.md)
checks the positive rank and quartic window at the compact44 beta and mask
ports, with arbitrary natural K. A separate
[conditional rank-half lemma](research/p64-qcube72-rank-half-draft/README.md)
checks `2R<c` in the stated models from an explicit Pell equation and rank,
scale and size hypotheses. A checked [graph-level composition](research/p64-qcube72-window-ranked-main-bridge-draft/README.md)
now identifies the main Pell coordinates at the actual rank from a positive
72-zero, `q≥33`, and the two port-mask inequalities, discharging positivity and
the half-window. A [symbolic-port client](research/p64-qcube72-symbolic-port-ranked-main-draft/README.md)
replaces `q≥33` with the compact exponential identity and uses the same two
mask inequalities. A [fixed compact-port composition](research/p64-qcube72-fixed-compact-ranked-main-draft/README.md)
now checks the rank window and main Pell coordinates for the same positive
72-zero, with arbitrary natural K. A separate checked [comparison lemma](research/p64-qcube72-first-index-comparison-draft/README.md)
derives the strict first/main index bound from explicit Pell-coordinate and
scale hypotheses without the early carrier congruence. A checked [first-norm
extraction](research/p64-qcube72-first-index-extraction-draft/README.md)
separately classifies the first Pell index at actual positive 72-zeros with
arbitrary natural ports. A [fixed compact composition](research/p64-qcube72-fixed-compact-first-index-draft/README.md)
now derives `n<R` and the first Pell coordinates for an actual positive zero
with arbitrary natural K. A checked [generic second comparison](research/p64-qcube72-half-index-lower-draft/README.md)
proves `m<2n` from the Pell coordinates and a positive remainder, without the
early congruence. Its [fixed-port application](research/p64-qcube72-fixed-compact-index-window-draft/README.md)
now gives `n<R<2n` for the same first Pell index at actual positive compact-port
zeros. A checked [same-index residue client](research/p64-qcube72-same-first-index-residue-draft/README.md)
adds `k=2n+4P*s` for that same index in the stated models. A separately reviewed
[standard-integer carrier criterion](research/p64-qcube72-fixed-compact-carrier-gap/README.md)
identifies the remaining same-witness conditions as `2n=R+1` and `U∣h` under
its explicit assumptions. A checked [generic model-level cancellation](research/p64-qcube72-free-carrier-cancel-draft/README.md)
derives `e∣9`, `Y²=e*mu`, `q⁴≤mu` and `mu∣h` from the free carrier and scale
hypotheses. A [fixed-port same-zero composition](research/p64-qcube72-fixed-compact-carrier-cancel-draft/README.md)
now supplies those divisibility facts alongside the same `n` and its residue.
A checked [conditional client](research/p64-qcube72-conditional-old-carrier-draft/README.md)
derives `2n=R+1` in those models when a caller supplies an old-carrier witness;
it does not construct one. The full model-level criterion, unconditional
first-index congruence and reverse existence remain open. A reviewed
[fixed-mask partial obstruction](research/p64-qcube72-fixed-mask-gcd-obstruction/README.md)
shows the transport, quartic window and free carrier alone permit `e=1,3,9`
and may fail `Y²∣h`; its assignments fail the first norm and are not graph
zeros. A checked [generic 3-divisible-q obstruction](research/p64-qcube72-divisible-q-obstruction-draft/README.md)
shows that the main norm and free carrier imply `U∤h` when `3∣q` and `U>0`.
A checked [actual-zero client](research/p64-qcube72-actual-divisible-q-obstruction-draft/README.md)
applies this as `Y²∤h` at arbitrary natural ports and at the fixed compact
ports, conditional on `3∣q`; it does not assert such a zero exists. A checked
[conditional no-gamma client](research/p64-qcube72-divisible-q-no-old-gamma-draft/README.md)
further excludes a same-coordinate old-carrier witness under `3∣q`; it leaves
alternative witnesses and existential reverse implication open. An independent
[rigidity analysis](research/p64-qcube72-alternate-witness-rigidity/README.md)
shows in standard integers that fixing the main scale fixes the positively
oriented carrier, and inspects the old-source path forcing q to be a power of
two. This restricts same-q conversions; it does not rule out a changed-q
witness or establish a 72 zero. A separately reviewed [partial scale swap](research/p64-qcube72-scale-swap-partial-normalization/README.md)
changes q class while preserving X and Y and satisfying transport under explicit
divisibility conditions; a conditional rigidity argument shows it cannot be
completed as a 76Y witness while also retaining c and k when the source has
`3∣q`. A checked [generic rigidity lemma](research/p64-qcube72-scale-rigidity-draft/README.md)
now proves equal main index, root and carrier in the stated models under
explicit shared-coordinate identities. A [two-zero client](research/p64-qcube72-two-zero-scale-obstruction-draft/README.md)
checks that at the fixed compact ports, if the source has `3∣q` and two
positive 72 zeros share X,Y,c,k, the second cannot satisfy an old-carrier
equation. A further checked [72-to-76 fixed-scale client](research/p64-qcube72-to-76-fixed-scale-obstruction-draft/README.md)
applies this to a positive 76Y target. A checked [first-ordinate uniqueness
lemma](research/p64-qcube72-first-ordinate-unique-draft/README.md) proves that
shared Pell base and scale interval force the same first index and k in the
stated models. Its [actual-zero application](research/p64-qcube72-actual-first-ordinate-unique-draft/README.md)
now derives equal k for positive 72 zeros at the same natural ports when
X,Y,c agree. The [three-scale 76Y application](research/p64-qcube72-to-76-three-scale-obstruction-draft/README.md)
now excludes a target sharing X,Y,c with a positive fixed-port 72 zero when
`3∣q`, deriving k equality internally. It does not establish such a zero or a
general reverse obstruction. A checked [76Y client](research/p64-qcube76y-fixed-q-not-three-draft/README.md)
now proves `3∤q` for every positive 76Y zero at the fixed compact ports, by
using the specific 76Y-to-72 witness map. It neither proves a 72 zero with
`3∣q` exists nor excludes a changed-q witness. A reviewed
[preserving-Y obstruction](research/p64-qcube72-preserve-Y-normalization-obstruction/README.md)
shows in standard integers that a hypothetical 72 zero with cube-free scale
and the stated J bounds cannot be converted to a 76Y zero at the same ports
while retaining Y; no such source zero is known. An independently
reviewed [all-moduli construction](research/p64-qcube72-fixed-mask-all-moduli-controls/README.md)
produces strictly positive outputs divisible by `N⁴` for every positive `N` at
two fixed K values, one in each q-divisibility class. It does not produce an
integer zero or settle stronger modular or p-adic arguments. The accompanying
[boundary construction](research/p64-qcube72-fixed-mask-boundary-zero/README.md)
is an exact nonnegative zero with three zero coordinates; it is excluded by
the graph's strict positivity requirement. A
[compact-window partial assignment](research/p64-qcube72-compact-window-partial-obstruction/README.md)
shows the first, main, strong and transport constraints and stated port-size
bounds alone do not force the inverse congruence. For that assignment's fixed
main coordinates and rank, a [reviewed application](reviews/p64-qcube72-partial-aux-exclusion-independent/README.md)
of the signed-half-index theorem excludes an auxiliary completion; it does not
settle other witnesses or the actual compact44 ports. The separately
[reviewed first-index analysis](reviews/p64-qcube72-first-index-gap-independent/README.md)
identifies the congruence still needed even under a conditional main-index
recovery; its finite screen concerns only a small non-compact44 family. An
[independently reviewed full 72-zero](research/p64-qcube72-equal-rank-first-index-obstruction/README.md)
now has `m=R` but violates both the old carrier and first-index congruences at
explicit arbitrary ports. Its compact mask and rank-window hypotheses fail, so
it does not settle the compact-port reverse direction. A
[separate strong-index obstruction](research/p64-free-strong-index-obstruction/README.md)
likewise shows that selected q-cube and scalar-norm constraints alone do not
force the required divisibility. A subsequent [full modified-graph zero](research/p64-free-strong-index-full-zero/README.md),
independently [checked](reviews/p64-free-strong-index-full-zero-independent/README.md),
shows that the direct strong-index inverse fails even when all 75 remaining
gates vanish at certain natural ports. It does not exclude another original
zero at those ports or settle the fixed compact44-port existence equivalence.
A separate [q-squared scale test](research/p64-qcube75-q2-partial-obstruction/README.md)
has natural-port data satisfying the first norm, main and transport equations
while `q²` divides the scale and `q³` does not. A strong-norm witness is
given symbolically. A subsequent [external argument](research/p64-qcube75-q2-all-strong-obstruction/README.md)
rules out any simultaneous strong-norm and auxiliary-unit completion for
that particular main tuple, not for the modified graph generally. This is
not a full graph zero or a fixed-port equivalence result.
For a different main tuple, a [symbolic full zero](research/p64-qcube75-q2-symbolic-full-zero/README.md)
of the 75-operation q-squared graph is now given at explicit natural ports,
with `q³ ∤ Y`. An [independent review](reviews/p64-qcube75-q2-symbolic-full-zero-independent/README.md)
checks the symbolic argument and the bounded exact arithmetic. It rules out
the coordinate-preserving inverse at that zero, but does not exclude a
different original zero at the same ports or settle compact44 existence
equivalence; the argument has not been formalized in Lean.
A separate [free-X 75-operation graph](research/p64-free-x75-symbolic-full-zero/README.md)
has an externally checked forward witness map from 76Y and a symbolic full
zero at natural ports with the freed coordinate not divisible by `q`.
The [graph binding](research/p64-free-x75-graph-binding/README.md) and
[independent review](reviews/p64-free-x75-symbolic-full-zero-independent/README.md)
check the map and witness. The direct coordinate inverse fails there, but a
different witness, fixed compact44 equivalence, and an iPRA endpoint remain
unsettled.
The [free-square 75-operation graph](research/p64-free-fsquare75-symbolic-full-zero/README.md)
similarly has an external forward substitution and a symbolic full zero whose
free squared-coordinate is nonsquare modulo 31; its
[independent review](reviews/p64-free-fsquare75-symbolic-full-zero-independent/README.md)
confirms the bounded checks and argument. This obstructs the direct inverse
at that zero, not another witness or compact44 existence equivalence. An
independently reviewed [free-first-square 75-operation candidate](research/p64-free-first-square75-obstruction/README.md)
has a full symbolic zero with nonsquare first-root coordinate at arbitrary
noncompact ports; this obstructs its direct same-witness inverse, not a different
witness or fixed-port existence equivalence.

Package 73's thirteen-positive 30 / 92 followed
([`Compact44/IPRAPositive73`](Lean/DiophantineConsistency/Compact44/IPRAPositive73.lean),
[record](research/thirteen-p73-endpoint/README.md)). It reduces forward to the
95-operation free-J literal (`P73Halt`). Its converse is built from the halt
data (`P73Converse`), because a literal zero supplies only an ordinary strong
index. Package 74 evaluates the same polynomial in 93 operations.
An independently reviewed [sharing and triangular transformation](research/ordinary13-p73-triangular91-50/README.md)
gives a 91-operation, degree-30 graph for the identical P73 polynomial and a
90-operation, degree-50 graph with the same positive zeros, using the same
fixed leaves. The latter improves the inspected 90-operation, degree-51
record in degree. These are external graph and arithmetic checks, not new
Lean endpoint or file-binding theorems; the authenticated P72 port payloads
match the pinned P61 hashes, whose recorded physical paths are absent here.
An independently reviewed [ordinary unit-pair construction](research/ordinary13-ordinary-pair88-46/README.md)
also gives an 88-operation, degree-46 graph with the same integer zeros as its
87-operation, degree-51 free-`J` parent. A separate 90-operation, degree-46
variant uses the P73 parameterization; the encodings are not claimed
pointwise equivalent. These are external graph and arithmetic results, with
the parent endpoint's inherited provenance and file-binding limits.
The independently reviewed [free-`J` four-square form](research/ordinary13-four-square88-30/README.md)
has 88 live operations and exact degree 30 at the authenticated ports, with
the same integer zeros as its 88/46 parent. Its endpoint remains inherited;
no new Lean or file-binding theorem is claimed. Comparisons with P73 are
numerical because the witness encodings differ.
The reviewed [C-weighted first-root fold](research/ordinary13-cfold88-28/README.md)
gives 13 positive inputs, 88 operations and exact degree 28, with the same
positive-zero existence as that 88/30 parent at the authenticated ports.
The proof replays the sign-free calibration externally; it is not a new
Lean/iPRA endpoint or a file-binding theorem.
The reviewed [direct auxiliary-root form](research/ordinary13-aux-root87-36/README.md)
has 13 positive inputs, 87 operations and exact degree 36, and has the same
positive-zero existence as the 88/30 parent for integer ports with `β > 0`.
A separate [C-fold auxiliary-root form](research/ordinary13-cfold-aux87/README.md)
has the same numerical metrics and inherits the C-fold calibration. These
are external comparisons, not new Lean endpoints.
The reviewed [q-cubed unscaled carrier](research/ordinary13-qcube-unscale84/README.md)
reduces the direct-parent form to 13 positive inputs and 84 operations at
exact degree 56. Its positive-zero maps require only `β > 0` locally, with
no sign condition on `K0`; the parent's consistency, Lean and file-binding
limitations remain inherited.
The reviewed [modified main carrier](research/ordinary13-qcube-main83/README.md)
trades degree for another operation, giving 13 positive inputs and 83
operations at exact degree 60. Its positive-zero equivalence at the actual
ports uses the Mersenne-specific divisibility and cited calibration; no new
Lean/iPRA or file-binding theorem is claimed.
The reviewed [residue-adjusted first carrier](research/ordinary13-residue-first81/README.md)
further gives 13 positive inputs, 81 operations and exact degree 60. Its
positive-zero maps at the authenticated ports rely on the cited sign-free
calibration; the modified graph has no Lean/iPRA or file-binding theorem.
The reviewed [unit-product finalizer](research/ordinary13-unit-product80/README.md)
replaces the four-square finalizer and gives 13 positive inputs, 80
operations and exact degree 99. It has the same zero set as the 81/60
parent at every integer valuation and arbitrary ports; its compact44
consistency connection retains the parent's Lean and ancestry limitations.
The independently reviewed [natural-input counterpart](research/ordinary13-natural-unit-product89/README.md)
uses 13 natural inputs, 89 operations and exact specialized degree 99. Its
external zero map uses a root switch when one coordinate is zero and assumes
positive beta; the parent endpoint and file-binding limitations remain.
The independently reviewed [forced-J variant](research/ordinary13-natural-unit-product88/README.md)
removes one more shift, giving 13 natural inputs and 88 operations at exact
specialized degree 99. Its external zero map additionally assumes `K0 ≥ 0`;
the iPRA and physical-file qualifications are unchanged.
The independently reviewed [forced-gamma variant](research/ordinary13-natural-forced-gamma87/README.md)
removes one more shift: 13 natural inputs, 87 operations and exact specialized
degree 99. Its external zero map relies on the stated port bounds and cited
rank-window and Pell-descent results; Lean, iPRA and physical binding remain open.
The independently reviewed [forced-input reductions](reviews/ordinary13-forced-w-x-independent-aggregate/README.md)
give three further external tradeoffs: 13 natural inputs with 86 operations
at degree 99, 95 at degree 28, or 94 at degree 50. Their local zero maps use
positive beta and nonnegative K0; the respective parents' calibration, rank,
endpoint and physical-binding qualifications remain inherited.
The independently reviewed [13-variable unshifted-s obstruction](research/ordinary13-natural87-unshift-s-obstruction/README.md)
gives a zero with `s=0` at the authenticated ports after removing that shift.
It rules out the proposed local positivity and tested same-coordinate map,
not global zero-existence equivalence.
The independently reviewed [natural C-fold variant](research/ordinary13-natural-cfold97-degree28/README.md)
offers another tradeoff: 13 natural inputs, 97 operations and exact
specialized degree 28. Its external zero transfer depends on the cited
fixed-port bounds and sign-free calibration replay; Lean, iPRA and physical
equation bindings remain open.
The independently reviewed [forced-gamma C-fold graph](research/ordinary13-natural-cfold-forced-gamma96-degree28/README.md)
removes one shift, yielding 13 natural inputs, 96 operations and exact
specialized degree 28. Its external map inherits the stated port bounds,
rank and Pell results and calibration; the formal endpoint remains open.
The independently reviewed [natural C-fold product](research/ordinary13-natural-cfold-product96/README.md)
trades degree for one operation, giving 13 natural inputs, 96 operations and
exact specialized degree 50. Its local zero equivalence holds at every
integer valuation and ports; the parent's calibration and endpoint
qualifications remain inherited.
The independently reviewed [forced-gamma C-fold product](research/ordinary13-natural-cfold-forced-gamma95-degree50/README.md)
gives 13 natural inputs, 95 operations and exact specialized degree 50. Its
external map inherits the stated port, rank, Pell and calibration conditions;
Lean/iPRA and physical-file bindings remain open.
The independently reviewed [C-fold unshifted-Y obstruction](research/ordinary13-natural96-unshift-y-obstruction/README.md)
gives a zero with `Y=0` after deleting that shift, including at the
authenticated ports. It rules out the local positivity argument and tested
same-coordinate map, not global zero-existence equivalence.
The separate reviewed [degree-56 residue-adjusted form](research/ordinary13-residue-first82/README.md)
has 13 positive inputs and 82 operations. Its local comparison uses the stated
compact44 port bounds and the sign-free decoder, without requiring the
Mersenne-specific step used by the 81-operation form. It is an external
positive-zero result with the same inherited endpoint limitations.
The reviewed [conditional sphere finalizer](research/ordinary13-freej88-conditional-sphere/README.md)
gives a different 88-operation, degree-30 graph with the same positive zeros.
It is an equal-metric search form, not a new Lean endpoint or improvement.
An externally reviewed [86-operation, degree-26 folded-root probe](research/ordinary13-folded-root86-probe/README.md)
is related by an exact integer-coordinate bijection, but each positive-domain
direction initially required a separate sign condition. An independently
reviewed [positive 86-to-88 transfer](research/ordinary13-folded-root86-positive-reverse/README.md)
now proves one direction for `β > 0`; the opposite existence implication
remains open. An independently
reviewed [full toy-port zero](research/ordinary13-folded-root86-toy-full-zero/README.md)
has both transformed root choices negative with the other coordinates fixed;
it does not settle the actual-port or unrestricted existence question. The
probe is not a verified replacement or an iPRA endpoint.
The reviewed [canonical-witness sign argument](research/ordinary13-folded-root86-canonical-sign/README.md)
shows that, conditional on its standard halt premise, the existing
halt-to-witness construction chooses a negative folded coordinate. This
blocks that direct construction, not a different witness or unrestricted
existence equivalence.
An attempted [actual-port obstruction](research/ordinary13-folded-root86-current-full-zero/README.md)
was withdrawn after review found a port mismatch and a nonintegral auxiliary
witness. A separate [compact44 residue lemma](research/ordinary13-compact44-power-rank-mod3/README.md)
excludes that specific seed when `q` is a power of two; it does not settle
the positive-domain equivalence.
The separately reviewed [sign-reversed 86-operation, degree-26 fold](research/ordinary13-folded-root86-negated/README.md)
uses the opposite first-coordinate sign; its positive-domain claims must not
be confused with those of the preceding probe. For `β > 0` and `K0 ≥ 0`, an
independently reviewed [forward construction](research/ordinary13-folded-root86-negated-forward/README.md)
maps every positive zero of the 88/30 parent to a positive signed-fold zero,
without assuming a halt witness. Whenever a parent zero exists, the
construction produces a candidate zero with `Bt < 0`. A reviewed
[reverse repair](research/ordinary13-folded-root86-negated-positive-bt/README.md)
does construct a parent zero whenever `Bt > 0`. For `Bt ≤ 0`, a reviewed
[scalar-shift criterion](research/ordinary13-folded-root86-negated-shift-repair/README.md)
decides whether a particular family of shifts can repair the witness; it does
not prove that the criterion holds for every candidate zero. The unrestricted
reverse existence implication remains open. These are external arithmetic
arguments, not new Lean/iPRA or equation-file binding theorems.
A [symbolic positive zero at the actual compact44 ports](research/ordinary13-folded-root86-negated-compact44-seed/README.md)
has passed two independent external reviews. A reviewer-file collision briefly
left the first committed checker and receipt inconsistent; they were
reconstructed and the receipt reproduced in a corrective commit. The enormous
witness uses finite CRT, binomial and Pell expressions; it is not expanded or
formalized in Lean. The reviews also rule out a positive parent zero with the
same `q` and rank, while allowing different parent witnesses. Thus the remaining
candidate-to-parent existence implication is equivalent, in standard
arithmetic, to existence of a parent zero. The 86/26 graph is not an established
replacement for the parent or for the 14-variable PDF equation.
An independently reviewed [guarded fold](research/ordinary14-guarded-fold89-26/README.md)
adds a positive input equal to `Bt` and gives a 14-positive-variable graph
with 89 live operations and exact degree 26. For `β > 0` and
`0 ≤ K0 < (β+1)²`, including the authenticated ports, its positive-zero
existence is equivalent to the 13-variable 88/30 parent's. This is an
external witness transformation and degree check; it inherits the parent's
endpoint and ancestry limitations and does not supply a Lean/iPRA or PDF
binding theorem. It is a numerical improvement over the recorded
14-variable 92/26 point and trades operations for degree against the
14-variable 65/150 PDF equation; the encodings differ.
An independently reviewed [quotient-guarded fold](research/ordinary14-guarded-fold88-26/README.md)
absorbs the guarded quotient into the first-root input and reduces that point
to 14 positive variables, 88 operations and exact degree 26. Under the same
verified port bounds, its positive-zero existence is equivalent to the
13-variable 88/30 parent's. This is an external proof with the same inherited
Lean, ancestry and file-binding limitations; it is not a global optimum.
A source-reviewed [89-operation Lean graph and model-route draft](research/ordinary14-guarded-fold89-lean-draft/README.md)
records reusable divisibility and Pell lemmas and the missing signed-root,
model-transfer and port-bound obligations. It remains uncompiled: matching
graph rows and theorem signatures does not establish elaboration, a witness
equivalence, or an iPRA endpoint.
A corresponding [88-operation Lean graph and route draft](research/ordinary14-guarded-fold88-lean-draft/README.md)
has also passed source review. It remains uncompiled and has the same
model-transfer and endpoint gaps, including its graph-specific positivity
argument.
The [87-operation shifted-guard graph](research/ordinary14-shifted-guard87-probe/README.md)
has 14 positive inputs and exact degree 26. A separately reviewed
[sign-free calibration replay](research/ordinary14-shifted-guard87-calibration/README.md)
now establishes its positive-zero existence equivalence to the 88/26 parent
at the authenticated compact44 ports. It recovers the required positivity
from all the residuals; an earlier partial assignment does not satisfy the
complete equation. The replay uses existing source theorem statements as
external mathematical inputs and has not been formalized for this graph in
Lean or connected internally to iPRA or the PDF.
The reviewed [residue-guard reparameterization](research/ordinary14-residue-guard86/README.md)
removes one multiplication, giving 14 positive variables, 86 operations and
exact degree 26. At the authenticated ports its positive-zero existence is
equivalent to the 87-operation graph's; the forward witness map uses the
reviewed calibration's power bound. This is an external standard-arithmetic
result with the same inherited Lean and file-binding limitations.
The source-reviewed [86-operation Lean graph draft](research/ordinary14-residue-guard86-lean-draft/README.md)
matches the literal circuit but remains unelaborated and has no checked model
bridge or iPRA endpoint.
The source-reviewed [85/86 quotient and root facts](research/ordinary14-85-86-quotient-facts-draft/README.md)
propose extracting a positive `q³` quotient and magnitude root without
choosing a sign. They remain unelaborated and are not yet connected to the
literal graph or an iPRA endpoint.
The source-reviewed [85-to-86 ring client](research/ordinary14-85-86-ring-client-draft/README.md)
proposes the forward field identities under explicit slot substitutions. It
is unelaborated and does not prove positive witnesses or the reverse map.
The source-reviewed [positive 85-to-86 map draft](research/ordinary14-85-to-86-positive-map-draft/README.md)
proposes the forward valuation updates, including `β = 0`. It remains
unelaborated and does not establish the reverse map or an endpoint.
The source-reviewed [86 first-fields draft](research/ordinary14-86-first-fields-draft/README.md)
proposes the signed first residual and slot independence from its own zero.
It remains unelaborated and does not yet establish the quotient witness.
The source-reviewed [86 fresh-root draft](research/ordinary14-86-fresh-root-draft/README.md)
proposes a positive replacement root from an explicit `q³` quotient and
Pell root. It remains unelaborated and is not yet a complete reverse map.
The source-reviewed [86-to-85 fresh-map draft](research/ordinary14-86-to-85-fresh-map-draft/README.md)
proposes the reverse positive valuation using that quotient and a fresh root.
It and its dependencies remain unelaborated and are not an iPRA endpoint.
The source-reviewed [85/86 model-equivalence wrapper](research/ordinary14-85-86-model-equivalence-draft/README.md)
proposes both directions under positive `β` and the stated cast. It and its
dependencies remain unelaborated; the bridge to the parent endpoint is open.
The source-reviewed [87-to-86 reverse-map draft](research/ordinary14-87-to-86-model-map-draft/README.md)
proposes discharging the reverse guard from same-zero power and Mersenne facts.
It remains unelaborated, as do its calibration dependencies.
The source-reviewed [86/87 ring client](research/ordinary14-86-87-ring-client-draft/README.md),
[86 guard-gap draft](research/ordinary14-86-guard-gap-draft/README.md), and
[positive 86-to-87 map](research/ordinary14-86-to-87-positive-map-draft/README.md)
propose the forward reparameterization. They are unelaborated; the reverse
map, provider compatibility and endpoint remain open.
The source-reviewed [88-to-87 ring client](research/ordinary14-88-87-ring-client-draft/README.md)
proposes the quotient guard shift over a commutative ring. It is unelaborated
and does not by itself prove the reverse positive witness.
The source-reviewed [positive 88-to-87 map](research/ordinary14-88-to-87-positive-map-draft/README.md)
and [conditional reverse map](research/ordinary14-87-to-88-conditional-map-draft/README.md)
propose both valuation updates; the reverse still assumes `F < omega`.
Neither has been elaborated in Lean.
The source-reviewed [calibrated 87-to-88 map](research/ordinary14-87-to-88-model-map-draft/README.md)
proposes discharging that reverse assumption from the same graph zero under
the stated port bounds. It remains unelaborated and has no iPRA endpoint.
The source-reviewed [87/88 model-equivalence draft](research/ordinary14-87-88-model-equivalence-draft/README.md)
proposes composing both directions under those bounds. It and its dependencies
remain unelaborated; the parent and iPRA endpoint bridges are still open.
The source-reviewed [compact 87/88 wrapper](research/ordinary14-87-88-compact-model-equivalence-draft/README.md)
specializes that proposal to symbolic ports. It remains unelaborated and
does not establish physical-byte binding or the iPRA endpoint.
The source-reviewed [87 rank-square growth draft](research/ordinary14-87-rank-square-growth-draft/README.md)
proposes `R ≥ q²` and then `X > q²` from the same graph's power facts,
without a Mersenne or `q ∣ X` assumption. It remains unelaborated and is
not yet a reverse model-map theorem.
The source-reviewed [87 omega-bound draft](research/ordinary14-87-omega-gt-f-draft/README.md)
proposes the remaining `F < omega` from that same graph zero and growth
facts. It remains unelaborated and does not itself establish the endpoint.
The source-reviewed [conditional 87-to-86 map](research/ordinary14-87-to-86-conditional-map-draft/README.md)
proposes the reverse valuation assuming the scalar gap and quotient
positivity. It remains unelaborated and those assumptions must still be
derived from the 87 graph's zero.
The source-reviewed [87 guard-gap](research/ordinary14-87-guard-gap-draft/README.md)
and [conditional strict-bound](research/ordinary14-87-guard-strict-draft/README.md)
drafts propose these steps under explicit hypotheses, including `X ≥ q²`
for the latter. They remain unelaborated; graph-derived growth is still open.
The source-reviewed [linear guard-bound variant](research/ordinary14-87-guard-strict-linear-draft/README.md)
weakens that sufficient hypothesis to `X ≥ q`; it is also unelaborated and
does not derive the hypothesis from the graph.
The source-reviewed [conditional Mersenne guard composition](research/ordinary14-87-mersenne-guard-draft/README.md)
proposes the required `X ≥ q` from explicit `X = 2^R` and `q ∣ 3X`
hypotheses. It remains unelaborated and does not derive those calibration
facts from an 87-graph zero.
The source-reviewed [87 four-field extraction draft](research/ordinary14-87-four-fields-draft/README.md)
proposes extracting the shared non-guard residuals from the 87 graph's own
zero. It remains unelaborated and does not identify the distinct guards.
The source-reviewed [87 natural-rank](research/ordinary14-87-natural-rank-draft/README.md)
and [auxiliary-norm](research/ordinary14-87-aux-norm-draft/README.md) drafts
propose those facts from the same 87 zero. Both remain unelaborated and do not
complete the direct calibration.
The source-reviewed [87 first-index draft](research/ordinary14-87-first-index-draft/README.md)
proposes the Pell classification and residue witnesses from that graph's own
zero. It remains unelaborated and does not identify the index with the rank.
The source-reviewed [87 main-balance](research/ordinary14-87-main-balance-conditional-draft/README.md)
and [q³ size](research/ordinary14-87-qcube-size-draft/README.md) drafts propose
the direct-Y carrier balance and its size premise from the 87 zero. They remain
unelaborated and do not establish exact indices or an iPRA endpoint.
The source-reviewed [87 q⁴-rank](research/ordinary14-87-q4-rank-draft/README.md),
[rank-window](research/ordinary14-87-rank-window-draft/README.md), and
[first-index congruence](research/ordinary14-87-first-index-modq4-draft/README.md)
drafts propose the corresponding calibration inputs from the 87 zero without
assuming `q ∣ X`. They remain unelaborated and do not identify exact indices.
The source-reviewed [87 main-index](research/ordinary14-87-main-index-draft/README.md)
and [P72 first-input bundle](research/ordinary14-87-p72-first-inputs-draft/README.md)
drafts propose the remaining index classification and rank-window inputs.
They are unelaborated and do not yet establish exact indices.
The source-reviewed [87 P72 exact-index draft](research/ordinary14-87-p72-exact-indices-draft/README.md)
proposes applying the theorem to those same-zero facts. It and its
dependencies remain unelaborated and do not constitute a checked model result.
The source-reviewed [87 factor-three projection draft](research/ordinary14-87-divides-3x-draft/README.md)
proposes `q ∣ 3X` from the same graph zero and its index facts. It remains
unelaborated and does not itself establish `q ∣ X` or an iPRA endpoint.
The source-reviewed [87 growth draft](research/ordinary14-87-growth-draft/README.md)
proposes the threshold and Pell-growth bounds from those facts. It remains
unelaborated and does not itself establish power recovery.
The source-reviewed [87 power-recovery draft](research/ordinary14-87-power-recovery-draft/README.md)
proposes recovering the power from the same graph zero. It remains
unelaborated and has not established the reverse map or iPRA endpoint.
The source-reviewed [87 strong-norm draft](research/ordinary14-87-strong-norm-draft/README.md)
proposes the direct-Y strong identity from the 87 graph's own zero. It remains
unelaborated and does not establish the rest of the calibration.
The source-reviewed [87 first-quotient draft](research/ordinary14-87-first-quotient-draft/README.md)
proposes deriving the quotient and first root from the 87 graph's own zero.
It remains unelaborated and does not establish the needed growth condition.
The source-reviewed [86 own-zero quotient composition](research/ordinary14-86-ownzero-quotient-draft/README.md)
proposes deriving that quotient and a magnitude root from the graph's own
first residual. It remains unelaborated and is not yet a complete model map.
The reviewed [q-cubed substitution](research/ordinary14-qcube85-tradeoff/README.md)
gives 14 positive inputs and 85 operations at exact degree 56. Its
positive-zero existence is equivalent to the 86/26 parent's for integer
ports with `β > 0`. This trades degree for an operation and inherits the
parent's compact44 endpoint and Lean limitations.
The twice-reviewed [q-cubed main-carrier tradeoff](research/ordinary14-qcube84-probe/README.md)
reduces this to 14 positive inputs and 84 operations at exact degree 60.
Its positive-zero equivalence at the authenticated ports uses the specific
Mersenne form of `β` and a fact-level replay of the cited decoder. It is
external mathematics, not a new Lean/iPRA or PDF-binding theorem.
The reviewed [first-residual cancellation](research/ordinary14-unscale-first80/README.md)
removes four operations, and the subsequent reviewed [direct Pell-root map](research/ordinary14-direct-pell79/README.md)
removes one more. The latter graph has 14 positive inputs, 79 operations and
exact degree 60. Its positive-zero existence agrees with the preceding graph
for integer ports with `β > 0`; its compact44 consistency connection retains
the inherited source, model-proof and file-binding limitations.
The twice-reviewed [direct auxiliary-root map](research/ordinary14-aux-root78/README.md)
reduces that degree-60 point to 78 operations with 14 positive inputs. A
separate [combined-root graph](research/ordinary14-direct-roots79-56/README.md)
uses 79 operations at degree 56; both preserve positive-zero existence
relative to their parents for integer ports with `β > 0`.
The reviewed [explicit-quotient construction](research/ordinary15-direct-guards84/README.md)
trades two additional inputs against the 13-input 87/36 form, giving 15
positive inputs, 84 operations and degree 36. These results remain external
arithmetic with inherited endpoint, ancestry and file-binding limitations.
The reviewed [negative-Pell unit finalizer](research/ordinary14-negative-pell75/README.md)
reduces the 14-positive-input degree-60 parent to 75 operations at exact
degree 107. Its five-factor product has the same zeros on the positive domain;
the proof uses a negative-Pell descent and modular factor exclusions. The
compact44 endpoint and Lean limitations remain inherited.
The source-reviewed [five-unit model facts](research/ordinary14-five-unit-model-facts-draft/README.md)
propose the negative-Pell exclusion and product-unit step under explicit
premises. They remain unelaborated and are not yet bound to the 75 graph.
The separately source-reviewed [mod-four client](research/ordinary14-five-unit-modfour-client-draft/README.md)
proposes the other factor exclusions, and the [75/74 graph draft](research/ordinary14-unit75-guard74-lean-draft/README.md)
transcribes both literal circuits. They remain unelaborated and are not yet
connected into a model or iPRA endpoint.
Reviewed, isolated [pair-eval](research/ordinary14-pair-eval-linear-combination-patch/README.md)
and [guard](research/ordinary14-74-guard-linear-combination-patch/README.md)
import patches and a [small first-factor cut](research/ordinary14-74-first-factor-small-cut-draft/README.md)
are preventive source alternatives. The original chain is unchanged; no
Lean failure, need for the imports, or resource improvement has been verified.
The reviewed [lexical tactic-import audit](research/ordinary14-root74-tactic-import-audit/README.md)
records six observed header paths and two unresolved paths with unexpanded
leaves. It does not establish tactic absence or a Lean error.
The source-reviewed [78/75 ring-factor client](research/ordinary14-78-75-ring-client-draft/README.md)
and [78-to-75 forward map](research/ordinary14-78-to-75-model-map-draft/README.md)
propose the same-coordinate forward direction. They remain unelaborated;
the reverse factor extraction and endpoint are still open.
The source-reviewed [78/75 model wrapper](research/ordinary14-78-75-model-equivalence-draft/README.md)
and [78/74 composition](research/ordinary14-78-74-model-composition-draft/README.md)
propose the same-port chain through those graphs. They remain unelaborated and
do not establish an iPRA endpoint.
The source-reviewed [75-to-78 reverse map draft](research/ordinary14-75-to-78-model-map-draft/README.md)
proposes the same-coordinate reverse transfer from the 75 graph's own zero.
It remains unelaborated and is not yet a checked model equivalence.
The reviewed [direct-X unit-product tradeoff](research/ordinary14-direct-x-unit75/README.md)
also has 14 positive inputs and 75 operations, at exact degree 100. Its
positive-zero comparison uses the stated port bounds and a fact-level
calibration replay; it is external mathematics, not a new Lean endpoint.
The reviewed [universal trace-bound probe](research/ordinary14-universal-trace-bound/README.md)
derives an external trace bound for positive `X` under stated Pell and
congruence hypotheses. Its 73-operation direct-`X` graph still lacks a proof
of the `q ∣ X` condition needed for the parent map; its toy controls do not
establish a full graph zero or unrestricted nonequivalence.
The separately reviewed [q=5 toy construction](research/ordinary14-direct-x73-q5-toy/README.md)
does give a symbolic full zero with `q ∤ X` at toy ports. Its stated parent
exclusion depends on the cited calibration and is restricted to the same
parameters; it is not an actual-compact44 or unrestricted result.
The source-reviewed [all-J toy parent exclusion](research/ordinary14-direct-x73-toy-odd-parent/README.md)
extends the `β = 4` example to all positive J, conditional on the documented
source-theorem replay. A separate reviewed [odd-β, even-q toy](research/ordinary14-direct-x73-q10-toy/README.md)
has `q = 10` and a symbolic zero with `q ∤ X`; its parent exclusion is
source-dependent and restricted to fixed q. Neither is a compact44 result.
The reviewed [β=47, q=48 toy](research/ordinary14-direct-x73-q48-toy/README.md)
also has a symbolic zero with `q ∤ X` despite satisfying the stated scalar
box and size assumptions. Its parent exclusion remains conditional and
fixed-q; it does not use the actual Mersenne `β`.
The reviewed [positive quotient shift](research/ordinary14-positive-guard74/README.md)
reduces that parent to 14 strictly positive inputs and 74 operations at exact
degree 107. Its positive-zero maps use `β > 0` and `K0 ≥ 0` locally; the
compact44 consistency, Lean and file-binding limitations remain inherited.
The independently reviewed [shifted-Pell graph](research/ordinary14-shifted-pell75/README.md)
trades one additional operation for exact specialized degree 97, with 14
strictly positive inputs. Its explicit zero bijection and degree certificate
are external and retain the parent's port and endpoint qualifications; this
is not a Lean/iPRA proof, physical-file binding or minimality result.
The source-reviewed [74 guard strictness fact](research/ordinary14-positive-guard74-model-fact-draft/README.md)
proposes the positive quotient recovery from explicit order and size
hypotheses. It is unelaborated and those hypotheses have not been bound to
the graph in Lean.
The source-reviewed [74 positive bridge](research/ordinary14-root74-positive-bridge-draft/README.md)
and [iPRA adapter](research/ordinary14-root74-ipra-endpoint-draft/README.md)
propose the symbolic endpoint declarations. Their [static import inventory](research/ordinary14-root74-endpoint-import-inventory/README.md)
is limited to source headers and direct qualified imports. The full chain is
unelaborated; providers, axiom checks, physical-byte binding and the iPRA
proof-existence claim remain open.
The source-reviewed [bounded proof-escape audit](research/ordinary14-root74-proof-escape-audit/README.md)
checks selected tokens in inventoried sources and records classical references
and unexecuted axiom commands. It is not an axiom-closure or Lean proof check.
The reviewed [root-74 endpoint scope audit](research/ordinary14-root74-endpoint-scope-audit/README.md)
records the exact mapped refutation target and the `positiveShift` used by
the proposed declarations. The 74-operation count applies to the unshifted
strictly-positive graph; a count for the shifted natural-input expression is
separate. No Lean elaboration or byte/PDF binding has been established.
The reviewed [natural-shift circuit](research/ordinary14-root74-natural-shift88/README.md)
explicitly uses fourteen `x + 1` gates followed by the 74-gate graph: 14
natural inputs, 88 live operations and exact specialized degree 107. This is
a circuit upper bound, not a minimality result or a Lean `positiveShift` or
physical-file binding theorem.
The reviewed [shift-cancellation circuit](research/ordinary14-root74-natural-cancel86/README.md)
has the same polynomial with 14 natural inputs, 86 live operations and exact
specialized degree 107. This is an external straight-line upper bound, not a
Lean or file-binding theorem.
The independently reviewed [further cancellation](research/ordinary14-root74-natural-cancel85/README.md)
computes the same polynomial with 85 live operations and exact specialized
degree 107. Its identity holds for arbitrary integer inputs and ports; the
degree certificate uses the externally authenticated P72/P115 port bytes.
This is an upper bound, not a minimality, Lean or physical-file binding claim.
The independently reviewed [forced-positive natural graph](research/ordinary14-root74-natural-forced82/README.md)
removes three more shifts, giving 14 natural inputs, 82 operations and exact
specialized degree 107. Explicit zero maps use positivity forced by the
unit-factor equations, so this is a zero-existence equivalence under the
stated port assumptions, not equality with the 85-operation polynomial at the
same coordinates. The result is external; Lean elaboration, iPRA derivability
and physical-file binding remain open.
The independently source-reviewed [natural-82 Lean transcription](research/ordinary14-natural-forced82-lean-draft/README.md)
proposes a literal graph and product shape. Its row-for-row correspondence
is checked outside Lean; elaboration, model semantics and the zero-transfer
proof have not been established.
The independently reviewed [forced-J natural graph](research/ordinary14-natural-forcedj81/README.md)
uses 14 natural inputs and 81 operations at exact specialized degree 107.
Its external zero map assumes `β > 0` and the stronger `K0 > 0`; its endpoint,
Lean and physical-file qualifications are inherited.
The independently reviewed [forced-gamma natural graph](research/ordinary14-natural-forced-gamma80/README.md)
removes another shift, giving 14 natural inputs, 80 operations and exact
specialized degree 107. Its external zero map uses the stated compact-port
bounds and rank/Pell results; the iPRA and physical-binding gaps remain.
The independently reviewed [forced-w natural graph](research/ordinary14-natural-forced-w79/README.md)
removes another shift, giving 14 natural inputs, 79 operations and exact
specialized degree 107. Its local divisibility argument assumes positive beta
and nonnegative K0; the stronger parent and endpoint qualifications remain.
The independently reviewed [79-to-78 unshift-s probe](research/ordinary14-natural78-unshift-s-obstruction/README.md)
has an explicit zero with `s=0`, including at the authenticated ports. It
rules out forced positivity of s and the tested same-coordinate transfer,
not global zero-existence equivalence.
The independently reviewed [local-gate obstruction](research/ordinary14-natural79-local-gate-obstruction/README.md)
excludes literal fixed-port polynomial identity for a specified finite class
of one-gate rewrites. It does not exclude equal zero sets, nonlocal changes,
other 78-operation equations or establish a minimality result.
The independently source-reviewed [natural-79 Lean transcription](research/ordinary14-natural-forced-w79-lean-draft/README.md)
records the literal graph and product shape. It remains unelaborated and has
no checked model or iPRA endpoint.
The separately rendered [base-10 natural-79 candidate](research/ordinary14-natural79-decimal-render-candidate/README.md)
uses distinct input names and external checks of all four compact ports, graph
rows and decimal seed. The independently reviewed PDF is a candidate only;
Lean port identities, the iPRA endpoint and formal document binding remain open.
The [decimal port-bridge source audit](reviews/ordinary14-natural79-decimal-port-bridge-source-audit/README.md)
identifies radix, mask and byte-recipe interfaces and the missing finite seed,
coefficient and document bindings. It is not an elaborated Lean proof.
The independently source-reviewed [natural-79 model route](research/ordinary14-natural79-w-model-route/README.md)
identifies model square-divisibility interfaces and proposes ring identities
for the forced-w argument. The existing 74 unit extractor requires positive
w and cannot discharge the critical w=0 case; its replacement and the full
Lean/iPRA proof remain open.
The independently source-reviewed [79 zero-w unit draft](research/ordinary14-natural79-zero-w-unit-draft/README.md)
proposes a zero-specific factor extraction without assuming positive w; it
still takes three residue exclusions as explicit hypotheses. The source and
its axiom reports remain unelaborated and unexecuted.
The independently source-reviewed [79 residue-pattern draft](research/ordinary14-natural79-factor-residues-draft/README.md)
proposes discharging those exclusions using literal graph patterns. The cuts
and zero-w unit client remain unelaborated, and do not prove w positivity.
The independently source-reviewed [79 zero-w J-positivity draft](research/ordinary14-natural79-zero-w-jpos-draft/README.md)
proposes deriving J positivity using represented nonnegative K0. Its proof
and imported zero-w units remain unelaborated; w positivity is still open.
The independently source-reviewed [79 zero-w main norm draft](research/ordinary14-natural79-zero-w-main-norm-draft/README.md)
proposes deriving the literal main square norm and a signed quotient in an
arbitrary relevant model. The later divisibility contradiction and all Lean
elaboration, provider and endpoint checks remain open.
The independently source-reviewed [79 zero-w root cut](research/ordinary14-natural79-zero-w-root-cut-draft/README.md)
proposes deriving signed divisibility `(4Y+3) ∣ 3q²` from that norm. The
natural-model reflection, size contradiction and Lean elaboration remain open.
The independently source-reviewed [79 zero-w divisibility client](research/ordinary14-natural79-zero-w-divisibility-client-draft/README.md)
proposes that reflection and contradiction, yielding a source-level w
positivity claim under represented positive beta and nonnegative K0. The
whole chain remains unelaborated and the iPRA endpoint is not established.
The independently source-reviewed [beta-only zero-w alternatives](research/ordinary14-natural79-beta-only-zero-w-draft/README.md)
propose weakening that local step to represented natural beta, allowing beta
and J to be zero and other ports to be arbitrary. They are inert source and
do not remove the stronger assumptions of the separate 80 endpoint chain.
The independently source-reviewed [beta-only 79 overlay](research/ordinary14-natural79-beta-only-overlay/README.md)
selects those four alternatives and has 195 reachable inert drafts; the older
201-stage provider order does not apply to their changed bytes. The overlay
remains unelaborated and does not establish an iPRA proof.
The independently reviewed [beta-only provider order](research/ordinary14-natural79-beta-only-ordered-provider-plan/README.md)
records 200 lexical stages for the revised source selection. It does not
authorize a build or establish provider, companion or axiom closure.
The independently reviewed [negative-beta obstruction](research/ordinary14-natural79-negative-beta-obstruction/README.md)
exhibits a zero with w=0 for a different signed-port tuple, so beta's natural
representation cannot be removed from that local argument for arbitrary ports.
The independently source-reviewed [natural-79 endpoint draft](research/ordinary14-natural-forced-w79-ipra-draft/README.md)
proposes composing the w-positive transfer with native, standard and
equality-only iPRA clients at the symbolic ports. Its declarations and five
axiom reports remain unelaborated and unexecuted; this is not a checked proof.
The [statement-level comparison](reviews/ordinary14-natural79-conzfc-quote-statement-comparison/README.md)
identifies a possible intuitionistic composition through the selected mapped
Foundation consistency sentence. The independently source-reviewed
[direct-BFS Carrier65 comparison draft](research/ordinary14-natural79-carrier65-bfs-direct-comparison-draft/README.md)
proposes one such biconditional for a distinct BFS port instance. Neither
draft elaboration nor a binding to the displayed 2011 page is established.
The independently source-reviewed [normalized-quote composition draft](research/ordinary14-natural79-carrier65-quoted-composition-draft/README.md)
proposes direct and translated common-target routes to the historical
Carrier65 quote. Its joint provider environment and Lean proofs remain
unelaborated, and raw TeX/PDF semantics remain separate.
The bounded [79-specific signature audit](reviews/ordinary14-natural79-signature-audit-independent/README.md)
finds no definite mismatch in its selected unit, norm, divisibility and
transport interfaces. It is source inspection only, not Lean elaboration or
evidence of instance, tactic or provider correctness.
The independently source-reviewed [combined natural-79 overlay](research/ordinary14-natural79-combined-slim-overlay/README.md)
contains 195 inert drafts, including the prior source alternatives. It does
not establish actual Lean resolution, provider closure or endpoint elaboration.
The independently reviewed [79 qualified-provider cut](research/ordinary14-natural79-qualified-provider-cut/README.md)
records 44 missing source candidates on the selected lexical route, including
a large branch pulled in by a generic divisibility helper. This presence cut
does not establish actual Lean resolution or provider compatibility.
The independently source-reviewed [slim reflection proposal](research/ordinary14-natural79-dvd-reflection-slim-draft/README.md)
projects a substantially smaller lexical cut. A likely missing Foundation
model import has a separate inert repair; neither source nor the revised
provider closure has been checked by Lean.
The independently reviewed [corrected reflection provider projection](research/ordinary14-natural79-corrected-reflection-provider-cut/README.md)
retains five missing project candidates and observes the additional Foundation
dependency. The source and object observations do not authenticate the provider
closure or establish Lean build readiness.
The independently source-reviewed [corrected 79 reflection overlay](research/ordinary14-natural79-corrected-reflection-overlay/README.md)
selects the repaired helper and client in 196 inert snapshots. It remains
unelaborated and does not establish actual provider or axiom closure.
The independently reviewed [corrected 79 provider order](research/ordinary14-natural79-corrected-ordered-provider-plan/README.md)
records five qualified source candidates and 196 inert draft stages. This is
a lexical candidate sequence, not a launch-ready Lean build or proof.
The independently reviewed [79 read-only preflight](research/ordinary14-natural79-readonly-runtime-preflight/README.md)
checks selected static inputs and reports volatile resources, but cannot
launch Lean, reserve resources or enforce a build guard. Provider closure
and actual Lean checking remain open.
The independently reviewed [corrected 79 recorded ancestry](research/ordinary14-natural79-corrected-recorded-ancestry-audit/README.md)
finds that the additional `ReducedNormSigned` frontier seed already appears
in the earlier recorded project closure. The retained observations are not a
complete provider or runtime provenance proof.
The independently source-reviewed [79-to-80 w-shift draft](research/ordinary14-natural79-wshift-model-draft/README.md)
proposes related-valuation zero maps, conditional on w positivity at every
79 zero. It remains unelaborated and does not discharge that premise.
An independent [79-to-80 semantic comparison](reviews/ordinary14-natural79-80-semantic-comparison-independent/README.md)
checks the source-level valuation directions and the separate w=0 argument;
it does not establish either model theorem or an iPRA derivation.
The independently source-reviewed [natural-80 Lean transcription](research/ordinary14-natural-forced-gamma80-lean-draft/README.md)
records its literal graph and product shape. Source correspondence is checked
externally; elaboration and model semantics remain open.
The independently source-reviewed [80-operation model route](research/ordinary14-natural80-gamma-model-route/README.md)
identifies reusable main-orientation and Pell interfaces and the extra
graph, rank and model obligations. It is a proof plan, not an elaborated
gamma-positivity or iPRA theorem.
The independently source-reviewed [narrow gamma draft](research/ordinary14-natural80-gamma-narrow-draft/README.md)
proposes fact-level Pell and gamma-zero contradictions under explicit
hypotheses. The graph-to-hypothesis bindings, Lean elaboration and endpoint
remain open; its axiom-report commands have not run.
The independently source-reviewed [gamma-premises draft](research/ordinary14-natural80-gamma-premises-draft/README.md)
proposes deriving the narrow contradiction's bounds from two explicit Pell
norms and rank/radix hypotheses. Graph-to-norm bindings and Lean elaboration
remain open.
The independently source-reviewed [natural-80 J-positivity draft](research/ordinary14-natural80-jpos-model-draft/README.md)
proposes deriving `J > 0` from an 80 zero and represented positive `K0`,
without assuming positive beta or gamma. It and its dependencies have not
been elaborated.
The independently source-reviewed [80-to-partial-74 bridge](research/ordinary14-natural80-partial74-bridge-draft/README.md)
proposes transporting zeros at a valuation that keeps J, f, r, y and gamma
unchanged and increments the other inputs. Its ring/model source remains
unelaborated and does not itself prove gamma positivity or an iPRA endpoint.
The independently source-reviewed [80 own-zero norm draft](research/ordinary14-natural80-ownzero-norm-draft/README.md)
proposes first-Pell and unit extraction without positive gamma. Its main-norm
conversion explicitly assumes two literal pair bindings; those bindings,
Lean elaboration and the iPRA endpoint remain open.
The independently source-reviewed [80 main-pairs draft](research/ordinary14-natural80-main-pairs-draft/README.md)
proposes those bindings using represented ports and the guard gap. Its
source, imported unit/gap lemmas and proposed norm remain unelaborated.
The independently source-reviewed [80 guard-gap draft](research/ordinary14-natural80-guard-gap-draft/README.md)
proposes the rank-window premise `F + alpha < q` from an 80 zero and
represented positive beta and K0, without assuming gamma positive. It remains
unelaborated and does not discharge symbolic port or endpoint obligations.
The independently source-reviewed [compact model-port draft](research/ordinary14-natural80-compact-model-ports-draft/README.md)
proposes representations and the stated beta, K0, MC and shifted-MF bounds,
including a low-digit positivity argument. Its casts, provider closure and
connection to the iPRA endpoint remain unelaborated.
The independently source-reviewed [natural-80 gamma client](research/ordinary14-natural80-gamma-client-draft/README.md)
proposes composing the factor, rank and Pell drafts into gamma positivity
under explicit represented-port assumptions. Its model statement, imports,
axiom reports and subsequent iPRA endpoint remain unelaborated.
The independently source-reviewed [80-to-81 gamma-shift draft](research/ordinary14-natural80-gamma-shift-model-draft/README.md)
proposes the related-valuation zero maps using the gamma client. Its model
statements, selected-port discharge and iPRA endpoint remain unelaborated.
The independently source-reviewed [natural-80 endpoint draft](research/ordinary14-natural-forced-gamma80-ipra-draft/README.md)
proposes symbolic-port discharge and native, standard and equality-only
iPRA clients. The full chain and seven requested axiom reports are unelaborated
and unexecuted; this is not yet a checked iPRA theorem or PDF binding.
The independently reviewed [natural-80 endpoint inventory](research/ordinary14-natural80-endpoint-import-inventory/README.md)
records 184 lexical draft modules and 41 directly named qualified sources,
along with a bounded token scan. It does not establish actual Lean resolution,
provider or axiom closure, or build readiness.
The independently source-reviewed [combined natural-80 overlay](research/ordinary14-natural80-combined-slim-overlay/README.md)
extends the 81 snapshot with 11 endpoint drafts and selects both reviewed
keyword alternatives. Its 184 snapshots are inert; actual Lean resolution,
provider/companion closure and endpoint elaboration remain unverified.
The independently reviewed [80 qualified-provider cut](research/ordinary14-natural80-qualified-provider-cut/README.md)
finds five source candidates absent from the selected object root and records
bounded alternate-provider and collision observations. This is a lexical
presence cut, not a coherent provider or build plan.
The independently reviewed [80 ordered provider plan](research/ordinary14-natural80-ordered-provider-plan/README.md)
records five qualified source candidates followed by 184 inert draft stages.
It is a lexical candidate order, not a launch-ready build or provider proof.
The independently reviewed [80 recorded ancestry](research/ordinary14-natural80-recorded-ancestry-audit/README.md)
and [materialization blueprint](research/ordinary14-natural80-source-materialization-plan/README.md)
extend the retained-source observations and map candidate names. They do not
authenticate transitive runtime providers, reserve a build root or run Lean.
The independently source-reviewed [natural-81 Lean transcription](research/ordinary14-natural-forcedj81-lean-draft/README.md)
records its literal graph and product shape. Its source correspondence is
checked externally; Lean semantics and endpoint equivalence remain open.
The independently source-reviewed [strict-K0 draft](research/ordinary14-strict-k0-symbolic-source-draft/README.md)
proposes proving the needed symbolic model positivity from the kernel's
positive leading term. Its casts, model argument and connection to the
81-operation graph remain unelaborated.
The independently source-reviewed [81-to-82 J-shift model draft](research/ordinary14-natural81-jshift-model-draft/README.md)
proposes the changed-valuation identity and zero transfer using represented
positive `K0`. The model argument and its imports remain unelaborated; the
selected-port and iPRA endpoint connections are not yet checked.
The independently source-reviewed [natural-81 endpoint draft](research/ordinary14-natural-forcedj81-ipra-draft/README.md)
proposes those connections through native, standard and equality-only iPRA
clients. Its declarations and five axiom-report commands remain unelaborated
and unexecuted; provider and physical-equation bindings remain open.
The independently reviewed [predecessor-order alternatives](research/ordinary14-natural-predecessor-order-patch/README.md)
make the conversion from `1 + n` to `n + 1` explicit in two earlier drafts.
They are inert source snapshots; the existing inventory still selects the
originals, and neither version has been checked by Lean.
The independently source-reviewed [combined 81 overlay](research/ordinary14-natural81-combined-slim-overlay/README.md)
selects those alternatives alongside the earlier slim snapshots. It remains
inert and unelaborated, and still retains a separately identified likely
reserved helper name; provider closure and build readiness remain open.
The independently source-reviewed [keyword alternatives](research/ordinary14-natural-partial-keyword-patch/README.md)
rename that helper in inert snapshots. The parser hazard and proposed repair
have not been confirmed by Lean and are not selected in the 81 overlay.
The independently source-reviewed [natural-81 recipe-port client](research/ordinary14-natural81-recipe-port-bridge-draft/README.md)
proposes transporting those endpoints to closed Lean byte recipes. It is
unelaborated and does not bind those recipes to external payloads or the PDF.
The independently reviewed [natural-81 endpoint inventory](research/ordinary14-natural81-endpoint-import-inventory/README.md)
records 173 lexical draft modules and 38 directly named qualified sources.
The existing slim overlay lacks 15 of those drafts; actual Lean resolution
and coherent provider closure remain unverified.
The independently source-reviewed [82-to-86 bridge draft](research/ordinary14-natural-forced82-ring-bridge-draft/README.md)
proposes a changed-valuation ring identity and conditional model zero maps.
Its natural-model existence equivalence assumes, rather than proves, that
every 82 zero has predecessors in the three altered coordinates. The source
and its dependencies remain unelaborated.
The independently source-reviewed [predecessor draft](research/ordinary14-natural-forced82-predecessor-draft/README.md)
proposes deriving those witnesses from the partially shifted 74 graph's
unit-factor equations under represented positive beta. Its arithmetic,
graph linkage and dependencies have not been elaborated, and the selected
ports and iPRA endpoint are not yet connected by checked theorems.
The independently reviewed [model-transfer audit](research/ordinary14-natural82-model-transfer-audit/README.md)
records the intended factor, predecessor and no-zero interfaces and their
assumptions. It is a source-level plan rather than a proof of elaboration,
provider closure or iPRA derivability.
The independently source-reviewed [natural-82 endpoint draft](research/ordinary14-natural-forced82-ipra-draft/README.md)
proposes the selected symbolic-beta facts, no-zero transport and native,
standard and equality-only iPRA clients. Its five axiom-report commands
are unexecuted; the source chain and physical equation bindings remain open.
The independently source-reviewed [natural-82 recipe-port client](research/ordinary14-natural82-recipe-port-bridge-draft/README.md)
proposes rewriting its symbolic tuple to closed Lean byte recipes and
transporting the endpoint declarations. Neither the client nor the link to
physical files and the displayed PDF has been checked in Lean.
The independently reviewed [natural-82 lexical inventory](research/ordinary14-natural82-endpoint-import-inventory/README.md)
records 169 draft modules and 36 directly named qualified sources. The prior
slim overlay lacks 11 of those drafts; this comparison does not resolve Lean
providers or establish that a combined overlay will build.
The independently reviewed [physical-binding audit](research/ordinary14-natural82-86-physical-binding-audit/README.md)
distinguishes the natural-82/86 compact P72 tuple from the displayed
Carrier65 equation: their recorded beta numerals and graphs differ. Relating
their no-zero statements requires separately checked endpoints or another
equivalence argument, plus the appropriate graph, byte and page bindings.
The independently reviewed [natural shifted-Pell graph](research/ordinary14-natural-shifted-pell83/README.md)
combines those shifts with the degree reduction: 14 natural inputs, 83
operations, and exact specialized degree 97. Its external zero maps inherit
the stated port and endpoint conditions; no Lean/iPRA, file-binding or
minimality claim follows.
The independently reviewed [forced-J shifted-Pell variant](research/ordinary14-natural-forcedj82-degree97/README.md)
reduces that natural graph to 82 operations at degree 97, assuming `β > 0`
and `K0 > 0`. Its external zero map and authenticated degree certificate
do not supply an iPRA theorem or physical-file binding.
The independently reviewed [forced-gamma shifted-root variant](research/ordinary14-natural-forced-gamma81-degree97/README.md)
removes one more shift, giving 14 natural inputs, 81 operations and exact
specialized degree 97 under the stated compact-port bounds and rank/Pell
results. It remains an external reduction with the same endpoint gaps.
The independently reviewed [forced-w shifted-root graph](research/ordinary14-natural-forced-w80-degree97/README.md)
gives 14 natural inputs, 80 operations and exact specialized degree 97. Its
external local map uses positive beta and nonnegative K0; the parent's
rank, endpoint and physical-binding qualifications remain inherited.
The independently reviewed [unshifted-s obstruction](research/ordinary14-natural80-unshift-s-obstruction/README.md)
exhibits a zero with `s=0`, including at the authenticated compact ports,
after deleting the `s` shift from the 81 graph. It rules out forced
positivity and the tested unchanged-coordinate transfer; it does not settle
global zero-existence equivalence of those graphs.
The source-reviewed [natural-86 Lean graph draft](research/ordinary14-natural-cancel86-lean-draft/README.md)
transcribes that circuit. It is unelaborated and does not yet bind the graph
to `positiveShift` in Lean.
The source-reviewed [natural-86 ring/model bridge draft](research/ordinary14-natural-cancel86-ring-bridge-draft/README.md)
proposes that same-valuation comparison. It remains unelaborated; symbolic
and physical port binding and the iPRA endpoint remain open.
The source-reviewed [natural-86 direct iPRA adapter draft](research/ordinary14-natural-cancel86-ipra-draft/README.md)
proposes deriving the native, standard and equality-only declarations without
a second shift. It remains unelaborated and is not a checked proof-existence
or physical-binding theorem.
The source-reviewed [natural-86 recipe-port bridge draft](research/ordinary14-natural86-recipe-port-bridge-draft/README.md)
proposes rewriting its ports using existing Lean byte-recipe equalities. It
remains unelaborated and does not identify physical files or the PDF with
those internally defined lists.
The reviewed [natural-86 endpoint import inventory](research/ordinary14-natural86-endpoint-import-inventory/README.md)
records 162 reachable bare drafts and 36 direct qualified sources. It is
lexical and does not establish Lean resolution, providers or axiom closure.
The source-reviewed [bounded draft-API audit](research/ordinary14-root74-draft-api-audit/README.md)
checks selected qualified draft references lexically; it does not establish
Lean name/type/instance resolution or provider/axiom closure.
The independently source-reviewed [isolated root-74 slim overlay](research/ordinary14-root74-slim-overlay/README.md)
extends the earlier replacement to the 74 endpoint in copied draft sources.
Its bounded source/object observations are not a Lean dependency resolution,
provider-coherence audit or checked proof.
The reviewed [root-74 provider survey](research/ordinary14-root74-provider-survey/README.md)
records a bounded lexical cut, selected retained objects and collision
observations. It does not establish transitive provider coherence or build
readiness.
The independently reviewed [ordered provider plan](research/ordinary14-root74-ordered-provider-plan/README.md)
records 162 lexically ordered source stages and 35 observed frontier objects.
Its header and hash checks do not establish actual Lean resolution, transitive
provider provenance, companion completeness, or a build-ready proof chain.
The independently reviewed [recorded-ancestry audit](research/ordinary14-root74-recorded-ancestry-audit/README.md)
follows 31 lexical frontier seeds through 1,546 retained project producer
records and checks the recorded sources, edges and guard slots. It leaves 80
external names unexpanded; historical record authentication, full provider
closure, actual Lean resolution and compatibility remain open.
The reviewed [root-74 refusal-only preflight](research/ordinary14-root74-slim-no-lean-preflight/README.md)
records selected read-only checks and always refuses launch. It is not a
provider or Lean build certification.
The source-reviewed [74 own-zero product draft](research/ordinary14-74-ownzero-product-draft/README.md)
proposes extracting the signed product from the literal graph. It remains
unelaborated and leaves the graph's factor exclusions as explicit premises.
The source-reviewed [74 literal factor-residue draft](research/ordinary14-74-factor-residues-draft/README.md)
proposes those modular exclusions from the circuit fields. It remains
unelaborated and is not yet composed into the complete reverse witness.
The source-reviewed [74 own-zero unit composition](research/ordinary14-74-ownzero-units-draft/README.md)
proposes applying those exclusions to the graph's product. It remains
unelaborated and does not yet establish the positive reverse coordinate.
The source-reviewed [pair-evaluation ring bridge](research/ordinary14-pair-eval-ring-bridge-draft/README.md)
and [74 first-factor client](research/ordinary14-74-first-factor-client-draft/README.md)
propose connecting the signed negative-Pell fact to the literal field. Both
remain unelaborated and have no endpoint claim.
The source-reviewed [74 own-zero strict-guard draft](research/ordinary14-74-ownzero-guard-strict-draft/README.md)
proposes that coordinate bound from the graph's own zero under explicit
port and discreteness hypotheses. It remains unelaborated.
The source-reviewed [75/74 model wrapper](research/ordinary14-75-74-model-equivalence-draft/README.md)
proposes both positive-zero directions under its stated model and port
assumptions. It and its dependencies remain unelaborated, and it is not yet
an iPRA theorem.
The source-reviewed [75/74 model-discreteness draft](research/ordinary14-75-74-model-discrete-draft/README.md)
proposes the specialization using an existing discreteness argument. It is
unelaborated, and the sampled `DiscreteOrderedRingFacts` provider is absent.
The source-reviewed [75/74 ring client](research/ordinary14-75-74-ring-client-draft/README.md)
and [positive map draft](research/ordinary14-75-74-positive-map-draft/README.md)
propose the forward and conditional reverse valuation updates. They are
unelaborated; the reverse guard condition remains to be derived from the graph.
The distinct [73-operation direct-qF probe](research/ordinary14-direct-qf73-probe/README.md)
has a reviewed symbolic positive zero at the actual ports for which the
recovered parent coordinate `F` is negative. Its same-`q`, same-rank parent
exclusion depends on the cited parent calibration; it does not settle
unrestricted existence equivalence and is not an established replacement.
The reviewed [mixed-domain shift](research/ordinary14-mixed-guard74/README.md)
gives 14 inputs, 74 operations and exact degree 107 by allowing `F ≥ 0`
while the other thirteen inputs remain positive. Its polynomial is identical
to the 75-operation parent's under `F_old = F+1`; it is not an all-positive
74-operation equation and inherits the parent's endpoint limitations.
The distinct [q-squared 78-operation probe](research/ordinary14-q2-78-probe/README.md)
has a reviewed symbolic actual-port zero with `q² ∣ Y` but `q³ ∤ Y`; its
same-`q`, same-rank parent exclusion is conditional on the cited parent
calibration. It does not settle unrestricted equivalence and is not an
established replacement.
The independently source-reviewed [84-operation Lean draft](research/ordinary14-qcube84-lean-draft/README.md)
records the Mersenne and model-level obligations. It is uncompiled and does
not establish the new graph's iPRA endpoint.
The [79-operation Lean graph and model-route draft](research/ordinary14-direct-pell79-lean-draft/README.md)
has also passed source review; its factor-cancellation and positive-root maps
still require model-level proofs and elaboration.
The source-reviewed [78-operation Lean graph draft](research/ordinary14-aux-root78-lean-draft/README.md)
matches the literal circuit but remains unelaborated and has no model or
iPRA endpoint.
The independently source-reviewed [generic first-root model bridge draft](research/ordinary14-direct-first-root-model-draft/README.md)
proposes scaled-root cancellation and positive witness maps with the other
four residuals fixed. It is not elaborated or connected to either graph;
provider ancestry and the iPRA endpoint remain open.
An independently source-reviewed [graph-client draft](research/ordinary14-direct-first-root-graph-client-draft/README.md)
proposes the corresponding first-residual evaluations and fixed-other-coordinate
comparison for the 84- and 79-operation graphs. It has not been elaborated;
the all-positive valuation client and endpoint remain open.
The source-reviewed [all-positive valuation wrapper](research/ordinary14-direct-first-root-positive-client-draft/README.md)
proposes the two slot updates and natural-port specialization, but remains
unelaborated along with its dependencies. Provider compatibility and the
end-to-end model and iPRA bridges remain open.
The source-reviewed [auxiliary-root model draft](research/ordinary14-aux-root-model-draft/README.md)
proposes the positive witness maps under explicit `1 < Q` and `1 < z²`
assumptions. Those bounds have not yet been derived from the graph in Lean;
the draft and its dependencies remain unelaborated.
The independently source-reviewed [auxiliary-bound facts](research/ordinary14-aux-root-bounds-model-draft/README.md)
propose the Pell growth and signed bounds under explicit premises. The
model-level `k = 2` exclusion, polynomial bound on `Δ`, graph extraction and
Lean elaboration are still required.
The separately source-reviewed [main-square-gap draft](research/ordinary14-model-main-square-gap-draft/README.md)
proposes the `k = 2` exclusion from explicit main-norm hypotheses. It remains
unelaborated and those hypotheses have not yet been extracted from the graph.
The source-reviewed [auxiliary-geometry draft](research/ordinary14-aux-geometry-model-draft/README.md)
proposes the needed `0 < Δ < c³` bound under explicit natural-number
hypotheses. Its Lean elaboration and graph-to-hypothesis bridge remain open.
The source-reviewed [norms-to-bounds composition](research/ordinary14-aux-norms-to-bounds-draft/README.md)
proposes the two strict auxiliary inequalities from explicit first, main and
strong norms. It is unelaborated, and those norms have not yet been extracted
from the circuit in Lean.
The source-reviewed [ring-norm extraction draft](research/ordinary14-aux-ring-norm-extraction-draft/README.md)
proposes the signed main-carrier and natural norm conversions under explicit
positive-scale hypotheses. It remains unelaborated and is not yet connected
to the literal graph or an iPRA endpoint.
The source-reviewed [78/79 graph-norm client draft](research/ordinary14-aux-graph-norm-client-draft/README.md)
proposes extracting those bounds from each literal graph's own positive zero.
It remains unelaborated and does not establish the auxiliary-coordinate map,
provider compatibility or an iPRA endpoint.
The source-reviewed [slot-11 equivalence client draft](research/ordinary14-aux-graph-equivalence-draft/README.md)
proposes both 78/79 positive-witness directions using bounds from each
starting graph. It and its graph/norm dependencies remain unelaborated; no
model endpoint or iPRA proof follows yet.
The source-reviewed [84/78 model composition draft](research/ordinary14-84-to-78-model-composition-draft/README.md)
connects the proposed clients through their shared 79-operation graph. It
and all component drafts remain unelaborated; provider verification, earlier
parent bridges and the iPRA endpoint are still required.
The source-reviewed [compact 78/86 composition](research/ordinary14-78-86-compact-model-composition-draft/README.md)
extends the proposed symbolic-port chain through the 85 graph. It remains
unelaborated and has no checked provider or iPRA endpoint.
The source-reviewed [86/87 model wrapper](research/ordinary14-86-87-model-equivalence-draft/README.md),
[compact specialization](research/ordinary14-86-87-compact-model-equivalence-draft/README.md),
and [compact 78/87 composition](research/ordinary14-78-87-compact-model-composition-draft/README.md)
propose extending that chain to the 87 graph. Their dependencies remain
unelaborated; the parent bridge, providers, physical file binding and iPRA
endpoint remain open.
The source-reviewed [modified-carrier facts](research/ordinary14-modified-carrier-model-facts-draft/README.md)
propose the orientation, rank congruence and compact-Mersenne cancellation
needed for the preceding 84/85 comparison. They remain unelaborated; the
projection-growth, graph bindings, provider compatibility and endpoint are
still open.
The source-reviewed [85-operation Lean graph draft](research/ordinary14-qcube85-lean-draft/README.md)
and [84/85 ring comparison draft](research/ordinary14-84-85-ring-client-draft/README.md)
propose the literal field comparison under explicit substitutions. They are
unelaborated and do not establish positive-model witnesses or an endpoint.
The source-reviewed [conditional 84/85 model client](research/ordinary14-84-85-conditional-model-draft/README.md)
proposes positive valuation maps assuming the indicated gamma bound and
`q ∣ X`. It has not been elaborated, and those assumptions have not yet been
derived from the graph in Lean.
The source-reviewed [84/85 arithmetic composition draft](research/ordinary14-84-85-arithmetic-client-draft/README.md)
connects these conditional maps to the proposed gamma-growth and Mersenne
facts with their Pell and carrier assumptions explicit. It remains
unelaborated and does not extract those assumptions from graph zeros.
The source-reviewed [84/85 zero-fields draft](research/ordinary14-84-85-zero-fields-draft/README.md)
proposes extracting the five signed residuals from each graph's own zero.
It remains unelaborated and does not supply the subsequent natural norms.
The source-reviewed [84 main-norm client draft](research/ordinary14-84-main-norm-client-draft/README.md)
proposes an unsigned natural main root from that graph's own zero. It has not
been elaborated and does not yet establish the orientation or Pell indices.
The separate source-reviewed [signed scaled-root draft](research/ordinary14-scaled-signed-root-draft/README.md)
proposes retaining both sign branches under a positive scale; it remains
unelaborated and is not itself an oriented graph theorem.
The source-reviewed [84 signed main-norm composition](research/ordinary14-84-signed-main-norm-draft/README.md)
retains both branches for that graph's own zero. It remains unelaborated and
does not establish which branch holds or extract Pell indices.
The source-reviewed [conditional 84 main-orientation draft](research/ordinary14-84-main-orientation-draft/README.md)
selects the positive branch assuming explicit rank and size hypotheses; the
draft is unelaborated and those hypotheses are not yet derived from the graph.
The source-reviewed [84 main-balance draft](research/ordinary14-84-main-balance-draft/README.md)
proposes the subsequent natural carrier equality under the same hypotheses.
It is unelaborated and does not yet supply graph-derived rank or indices.
The source-reviewed [84 strong-norm draft](research/ordinary14-84-strong-norm-draft/README.md)
proposes extracting the strong identity from that graph's own zero. It remains
unelaborated and does not establish the full index calibration.
The source-reviewed [84 q⁴-rank congruence draft](research/ordinary14-84-q4-rank-draft/README.md)
proposes the divisibility from that graph's own carrier balance, including
the factor-three case. It remains unelaborated and does not establish exact
Pell indices.
The source-reviewed [84 first-index modulo q⁴ draft](research/ordinary14-84-first-index-modq4-draft/README.md)
proposes linking the first Pell index to the rank modulo q⁴. It remains
unelaborated and requires a rank window before exact-index calibration.
The source-reviewed [84 scalar rank-window draft](research/ordinary14-84-rank-window-draft/README.md)
proposes the needed upper window under explicit mask bounds, while its stated
lower bound is only 24. It remains unelaborated and does not yet discharge
the exact-index theorem's lower bound of 26.
The separately source-reviewed [rank-lower-40 draft](research/ordinary14-84-rank-lower40-draft/README.md)
proposes a stronger lower bound from the positive scalar inputs and guard.
It would meet the 26 requirement, but remains unelaborated and has not yet
been composed into an exact-index theorem.
The source-reviewed [84 P72 first-input bundle](research/ordinary14-84-p72-first-inputs-draft/README.md)
proposes combining the first-index congruence with both rank bounds. It remains
unelaborated and does not provide the auxiliary norm or exact indices.
The source-reviewed [84 auxiliary-norm draft](research/ordinary14-84-aux-norm-draft/README.md)
proposes the signed absolute-value relation from that graph's own zero. It
remains unelaborated and does not itself establish exact indices.
The source-reviewed [84 P72 exact-index composition](research/ordinary14-84-p72-exact-indices-draft/README.md)
proposes applying the existing theorem to the assembled own-zero hypotheses.
It and its dependencies remain unelaborated; it is not yet a Lean-checked
exact-index result or an iPRA endpoint.
The source-reviewed [84-to-85 model-map draft](research/ordinary14-84-to-85-model-map-draft/README.md)
proposes the positive witness using those exact-index and gamma facts. It is
unelaborated along with its dependencies; the reverse map's graph-derived
`q ∣ X`, providers and iPRA endpoint remain open.
The source-reviewed [85 guard/rank draft](research/ordinary14-85-guard-rank-draft/README.md)
starts the reverse calibration from the 85 graph's own zero, without assuming
`q ∣ X` or an 84/FreeJ zero. It remains unelaborated and does not complete
that calibration or the endpoint.
The source-reviewed [85 direct first/strong norms draft](research/ordinary14-85-direct-norms-draft/README.md)
proposes both identities from the same 85-graph zero without assuming
`q ∣ X`. It remains unelaborated; main/auxiliary norms and power recovery
are still required.
The source-reviewed [85 main-balance draft](research/ordinary14-85-main-balance-draft/README.md)
retains the direct graph's `X·Y·q` term and proposes an oriented natural
balance from its own zero. It is unelaborated and does not prove the exact
Pell indices or the reverse map.
The source-reviewed [85 auxiliary-norm draft](research/ordinary14-85-aux-norm-draft/README.md)
proposes the corresponding signed auxiliary relation from that graph's own
zero. It remains unelaborated and does not prove the index calibration.
The source-reviewed [85 first-index residues draft](research/ordinary14-85-first-index-residues-draft/README.md)
proposes the first Pell classification and quotient without assuming `q ∣ X`.
It remains unelaborated and does not identify the index with the rank.
The source-reviewed [85 q⁴-rank draft](research/ordinary14-85-q4-rank-draft/README.md)
proposes the congruence from the direct carrier while retaining its
`X·Y·q` term. It remains unelaborated and does not prove exact indices.
The source-reviewed [85 rank-window draft](research/ordinary14-85-rank-window-draft/README.md)
proposes the upper window and lower bound from that graph's own guard, under
explicit mask inequalities and without assuming `q ∣ X`. It is unelaborated.
The source-reviewed [85 first-index mod-q⁴ draft](research/ordinary14-85-first-index-modq4-draft/README.md)
proposes the corresponding rank congruence without that divisibility
assumption. It remains unelaborated and does not establish exact indices.
The source-reviewed [85 main-index draft](research/ordinary14-85-main-index-draft/README.md)
proposes classification of the main root while retaining the direct carrier
balance. It is unelaborated and does not identify the index with the rank.
The source-reviewed [85 P72 first-input bundle](research/ordinary14-85-p72-first-inputs-draft/README.md)
proposes the first-index congruence and rank window from the same 85 zero,
without assuming `q ∣ X`. It is unelaborated and does not establish exact
indices.
The source-reviewed [85 P72 exact-index draft](research/ordinary14-85-p72-exact-indices-draft/README.md)
proposes the full theorem application from that same graph's assembled facts.
It remains unelaborated and does not yet establish a checked model theorem.
The source-reviewed [85 factor-three projection draft](research/ordinary14-85-divides-3x-draft/README.md)
proposes `q ∣ 3X` from those same-graph facts, without assuming `q ∣ X`.
It remains unelaborated and does not establish power recovery.
The source-reviewed [85 growth draft](research/ordinary14-85-growth-draft/README.md)
proposes the `X ≥ 16` and Pell-growth bounds under the stated port hypotheses.
It remains unelaborated and does not establish `X = 2^R`.
The source-reviewed [85 power-recovery draft](research/ordinary14-85-power-recovery-draft/README.md)
proposes that equality from the same graph's facts without assuming `q ∣ X`.
It and its dependencies remain unelaborated and do not yet prove the reverse
graph map or iPRA endpoint.
The source-reviewed [85-to-84 model-map draft](research/ordinary14-85-to-84-model-map-draft/README.md)
proposes the reverse positive witness using that graph's own power facts and
explicit Mersenne/radix hypotheses. It remains unelaborated and is not a
checked compact-port theorem or iPRA endpoint.
The source-reviewed [84/85 model-equivalence wrapper](research/ordinary14-84-85-model-equivalence-draft/README.md)
proposes composing both directions under explicit radix and port hypotheses.
It and all dependencies remain unelaborated; no checked model or iPRA theorem
follows yet.
The source-reviewed [compact symbolic-port 84/85 wrapper](research/ordinary14-84-85-compact-model-equivalence-draft/README.md)
specializes to `[β, K, low, β + high]`. It remains unelaborated and does
not establish a physical-file association or iPRA theorem.
The source-reviewed [compact 78/85 composition](research/ordinary14-78-85-compact-model-composition-draft/README.md)
proposes connecting the two graph comparisons at the same symbolic ports. A
separately reviewed [static import inventory](research/ordinary14-78-85-draft-import-inventory/README.md)
records its direct draft source imports. Neither establishes Lean elaboration,
transitive object/provider compatibility, file binding or an iPRA endpoint.
The source-reviewed [84 main-index draft](research/ordinary14-84-main-index-draft/README.md)
proposes classifying the main root while retaining the natural balance. It is
unelaborated and does not identify that index with the rank.
The source-reviewed [84 first-norm client](research/ordinary14-84-first-norm-client-draft/README.md)
proposes a positive magnitude root from the graph's own first residual. It is
unelaborated and does not by itself classify the Pell index.
The source-reviewed [84 first-index draft](research/ordinary14-84-first-index-draft/README.md)
proposes that classification, including the zero-index case. It remains
unelaborated and does not relate the index to the encoded rank.
The source-reviewed [84 first-index residue draft](research/ordinary14-84-first-index-residues-draft/README.md)
proposes the corresponding quotient equation. It is unelaborated and still
does not identify the index with the rank.
The source-reviewed [84 guard-gap draft](research/ordinary14-84-guard-gap-draft/README.md)
proposes deriving the strict scalar gap from that graph's own zero under
explicit port casts. It remains unelaborated and does not alone give the rank
representation or the iPRA endpoint.
The source-reviewed [own-zero main-balance composition](research/ordinary14-84-own-zero-main-balance-draft/README.md)
removes the separate rank and `k > 0` assumptions but still assumes the
size bound and port casts. It remains unelaborated and has no endpoint claim.
The source-reviewed [q-cubed size draft](research/ordinary14-84-qcube-size-draft/README.md)
proposes that bound using explicit discrete positivity and product
monotonicity; it is not yet elaborated or connected to the full endpoint.
The source-reviewed [positive 84 main-balance composition](research/ordinary14-84-positive-main-balance-draft/README.md)
proposes discharging the size assumption from the positive graph valuation.
It remains unelaborated and does not extract the Pell indices or endpoint.
The source-reviewed [84 natural-rank draft](research/ordinary14-84-natural-rank-draft/README.md)
proposes the signed-to-natural rank representation using that gap and four
explicit port casts. It has not been elaborated or connected to an endpoint.
The source-reviewed [modified-carrier gamma-growth draft](research/ordinary14-modified-carrier-gamma-model-draft/README.md)
proposes the needed strict positivity using existing Pell growth lemmas under
explicit index and carrier hypotheses. It is unelaborated and is not yet
connected to the graph or the endpoint.
The source-reviewed [87-operation Lean graph and decoder-route draft](research/ordinary14-shifted-guard87-lean-draft/README.md)
records the fact-level replay needed for arbitrary models. It is uncompiled;
the graph-specific model lemmas, parent bridges and iPRA endpoint remain open.
Three source-reviewed [fact-level model lemma drafts](research/ordinary14-shifted-guard87-fact-lemmas-draft/README.md)
isolate quotient orientation and rank divisibility behind explicit hypotheses.
They have not been elaborated or connected to the graph.
An experimental [82-operation C-guard graph](research/ordinary14-c-guard82-probe/README.md)
omits the transport congruence and has a twice-reviewed symbolic positive zero
at the actual compact44 ports where that congruence fails. Subject to the
documented parent calibration and coordinate-preserving source replay, no
positive parent zero shares its `q` and rank. This does not exclude parent
zeros at other parameters or prove unrestricted nonequivalence, and the
82-operation graph is not an established replacement.
The reviewed [guard-reuse exclusions](research/ordinary14-guarded-fold89-reuse-exclusions/README.md)
show that setting the guard input equal to `F`, `α`, `J` or the signed first
input would eliminate positive zeros under the stated port bounds. This does
not exclude a different positive-coordinate encoding or guard.
Two reviewed [full toy-port zeros](research/ordinary13-folded-root86-negated-full-zero-window/README.md)
show that this scalar-shift criterion can fail even when all candidate
residuals vanish; one uses four positive ports. Neither uses the actual
compact44 constants, and neither rules out other witness changes or the
unrestricted existence implication.
Another reviewed [toy-port zero inside the scalar port box](research/ordinary13-folded-root86-negated-boxed-full-zero/README.md)
cannot be repaired to a positive parent zero while retaining its rank and
the other ten inputs, even if both scalar inputs and the first coordinate
change. This still permits other witness changes and does not decide the
compact44 instance.
An independently reviewed [bounded residual-shear obstruction](research/ordinary13-88-residual-shear-obstruction/README.md)
shows that a specified family of integer-polynomial combinations cannot
lower the degree of the 88/30 graph's first residual. Its coefficient and
degree bounds are essential; it is not a global size or degree lower bound.
The reviewed [local rewrite screens](research/ordinary13-88-local-rewrite-screen/README.md)
also found no smaller graph within their enumerated one- and two-gate
replacements and pruned ring-rewrite beam. These finite searches do not
establish minimality or exclude other transformations.
The corresponding reviewed [87-operation screens](research/ordinary14-87-local-rewrite-screen/README.md)
also found no smaller graph in their stated local and pruned-beam scopes;
their sphere form is equivalent on positive inputs only.
The independently reviewed [calibration dependency and partial actual-port assignment](research/ordinary13-folded-root86-calibration-obstruction/README.md)
shows where the existing source uses the old first coordinate's positivity.
Its negative-`Bt` assignment satisfies the first residual at the authenticated
ports but cannot satisfy the main residual; it is not a full equation zero
and does not rule out another calibration argument.
The [free-`J` 88-operation Lean bridge draft](research/ordinary13-freej88-lean-draft/README.md)
has passed an [independent source review](reviews/ordinary13-freej88-lean-draft-independent/README.md),
but remains uncompiled. Its full provider closure, guarded runner and
elaboration are untested, and its model proof does not formalize the separate
all-integer equivalence.
The [91-operation Lean bridge draft](research/ordinary13-p73-share91-lean-draft/README.md)
has passed an [independent source/preflight review](reviews/ordinary13-p73-share91-lean-draft-independent/README.md).
It remains uncompiled: the P73 provider closure and guarded runner are not
authenticated, and sampled disk was below the existing 5.1 GB floor. A
[read-only provider survey](research/ordinary13-p73-provider-preflight/README.md),
independently reviewed, identifies a retained P72 route with two project
modules for the graph bridge and seven for the present endpoint draft. It is
not a build-readiness or complete package/dynamic ancestry certificate.

An externally reviewed [triangular residual transformation](research/ordinary13-p72-triangular97-50/README.md)
reduces a 98-operation, degree-28 P72 parent to 96 operations at exact degree
50, treating the derived fixed `L²` as a free leaf. Its same-input zero
equivalence is an external calculation; the existing 93-operation, degree-34
P13 form dominates it on both measures. No new Lean or file binding is claimed.

Package 62's thirteen-positive 114 / 83 followed
([`Compact44/IPRAPositive62`](Lean/DiophantineConsistency/Compact44/IPRAPositive62.lean),
[record](research/thirteen-p62-endpoint/README.md)). Its signed index step uses
`OrdinaryBlankSignedIndex.signed_half_index_blank`, for the auxiliary ordinate
`c(Tf − 1) − Rf²` of packages 50, 57 and 62. It sits between
`P72Exact.index_window` and `index_close`.

Package 57's twelve-positive 258 / 89 followed
([`Compact44/IPRAPositive57`](Lean/DiophantineConsistency/Compact44/IPRAPositive57.lean),
[record](research/twelve-p57-endpoint/README.md)).

- **Soundness.** Its fused carrier is restored by four roots
  (`P57Root.four_root`). The early congruence then needs only
  `(H·k) % U = (H(R+1)) % U` (`P57Early`). Its fused inner norm leaves the sign
  of `f` free, so the index step uses either `signed_half_index_blank` or the
  new `signed_half_index_blank_plus`.
- **Converse.** It takes `y = (y_halt + 1)/(Δic²)²`, which is integral by
  `ArithmeticOddOrdinateResidue.pair` at rank `≡ 3 (mod 4)`.

**163's ten-positive 75 / 402, CLOSED (2026-11-08).** The research trace75
assembly is promoted into the tree as 346 modules under
[`Lean/DiophantineConsistency/BFS943/`](Lean/DiophantineConsistency/BFS943/)
([record](reviews/bfs943-source-promotion/README.md)): 341 copies with only
their imports rewritten, four reconstructions of never-committed sources, and
the endpoint [`BFS943/IPRATrace75`](Lean/DiophantineConsistency/BFS943/IPRATrace75.lean)
(native, standard and reference equivalences at the BFS943 ports). This is the
tree's first direct-BFS943 module set.

**163's ten-positive 76/352, CLOSED (2026-11-08)** at the same ports
([`BFS943/IPRATrace76`](Lean/DiophantineConsistency/BFS943/IPRATrace76.lean),
[record](research/ten-positive-trace76-endpoint/README.md)). Soundness is a
reduction to 75: `value76 p v = value75 p v'` with `n ↦ n + (V² − bV)B`, and a
positive 76 zero has `B ≥ 0` and `V² ≥ bV`. Completeness re-derives the 75
construction with the carrier chosen for weight `bV`.

**171's ten-positive 77/348 and 163's 79/290, CLOSED (2026-11-08)** at the same
ports ([`BFS943/IPRATrace77`](Lean/DiophantineConsistency/BFS943/IPRATrace77.lean),
[`BFS943/IPRATrace79`](Lean/DiophantineConsistency/BFS943/IPRATrace79.lean);
records [77](research/ten-positive-trace77-endpoint/README.md),
[79](research/ten-positive-trace79-endpoint/README.md)). Both reduce soundness
to a positive 75 zero by moving `n` (77: `XY = (ws)q⁴`, `e = XY·ρ`; 79:
`q | s`, then the q3 chart at `s/q`), and build completeness from a 76 zero.
**163's 80/258 (chart q1), CLOSED (2026-11-08)**
([`BFS943/IPRATrace80`](Lean/DiophantineConsistency/BFS943/IPRATrace80.lean),
[record](research/ten-positive-trace80-endpoint/README.md)): the projection
layer ported to q1 gives `X = 2^R`, so `q` is a power of two and `q² | s`; the
zero maps to a 75 zero at `(qw, s/q², n′)`.

**172's 82/240 (free_plain), CLOSED (2026-11-08)**
([`BFS943/IPRATrace82`](Lean/DiophantineConsistency/BFS943/IPRATrace82.lean),
[record](research/ten-positive-p172-82-endpoint/README.md)) through a new
zero-free halting entry `FixedSourceHalt.source_halts`
([record](research/bfs943-fixed-source-entry/README.md)): `FixedSource` asks only
for `X = 2^R`, the mask, the transport identity and the population bound.

**172's 87/214 (free_inverse), CLOSED (2026-11-08)**
([`BFS943/IPRATrace87`](Lean/DiophantineConsistency/BFS943/IPRATrace87.lean),
[record](research/ten-positive-p172-87-endpoint/README.md)), also through
FixedSource. `BFS943/InverseLucasCubic` holds the form-independent internal
second-order Lucas expansion (needed only mod `v²`) and `cancel_three`.

**179's 89/210 and 90/206 and 171/172's 85/232, CLOSED (2026-11-08)**
([`BFS943/IPRATrace89`](Lean/DiophantineConsistency/BFS943/IPRATrace89.lean),
[`IPRATrace90`](Lean/DiophantineConsistency/BFS943/IPRATrace90.lean),
[`IPRATrace85`](Lean/DiophantineConsistency/BFS943/IPRATrace85.lean); records
[89](research/ten-positive-p179-89-endpoint/README.md),
[90](research/ten-positive-p179-90-endpoint/README.md),
[85](research/ten-positive-p171-85-endpoint/README.md)). The centred points
`Z = Z₈₇ − M·g·V` use the generic `Centred87*` layer: 179's estimate (3)–(4)
gives `B ≥ 0` for any centre with `g² < 4EF₀`, after which the shifted 87 chain
`Trace87Shift*` reads the carrier only modulo `D` and `H` and ends in the same
FixedSource; completeness moves `n` to `n + gV` at a positive 87 zero. 171's
and 172's 85/232 files are one polynomial on one tuple: the 87 circuit with the
80-style strip `c = kY + η` and denominator `6q⁶` (`Trace85*`, `q² | s`).

**194's 97/202 (quotient_t) and 111/198 (product2), CLOSED (2026-11-08)**
([`BFS943/IPRATrace97`](Lean/DiophantineConsistency/BFS943/IPRATrace97.lean),
[`IPRATrace111`](Lean/DiophantineConsistency/BFS943/IPRATrace111.lean); records
[97](research/ten-positive-p194-97-endpoint/README.md),
[111](research/ten-positive-p194-111-endpoint/README.md)), in their radix67
copies. The root scale `r = 2` needs no new root extraction: `Q − 1` is odd, so a
zero has an even carrier `2·Zh`, and `Zh` is a zero of the 87 norm. The generic
`Scaled87*` layer gives `B ≥ 0` for any shift `ws ≤ 5g|V|` (from `64g ≤ F`) and
hands `Zh` to the `Trace87Shift*` chain; the two centres are bounded below `3g`
and `5g|V|`.

**193's P190 (118/190), CLOSED (2026-11-08)**
([`BFS943/IPRATrace118`](Lean/DiophantineConsistency/BFS943/IPRATrace118.lean),
[record](research/ten-positive-p193-118-endpoint/README.md)). The root scale 4
halves twice by the same parity argument (`Zc = 4·Zh`, `Zh` a zero of the 87
norm). `OmegaFold = Ω + L·B`, and the weight `L = A·U³·b²` dominates
`2(4gy + Ω)` by the adjacent Pell norm (`U²|b| > 52EF`), giving `B ≥ 0` and a
`ShiftZero` for the `Trace87Shift*` chain. **With this, all thirteen
ten-positive Pareto points have iPRA endpoints at the BFS943 ports.**

**184's eleven-positive 104/174 (constant dilation), CLOSED (2026-11-08)**
([`BFS943/IPRATrace104`](Lean/DiophantineConsistency/BFS943/IPRATrace104.lean),
[record](research/eleven-positive-p184-104-endpoint/README.md)). The dilation
`Y = 210s` needs its own port of the 87 chain (`Trace104*`, ending in
FixedSource). The output `(3N+1)(P0+1) − 1` forces `N = 0`, i.e. `K = Hκ`, and
the core norm is `H²·P0`. The `44100·ℓ₀` cubic correction is the new
form-independent third-order Lucas expansion `BFS943/InverseLucasThird`.

**170's 71/162, 72/154 (thirteen-positive) and 74/438 (twelve-positive),
CLOSED (2026-11-08)**
([`BFS943/IPRAQuot170p71`](Lean/DiophantineConsistency/BFS943/IPRAQuot170p71.lean),
[`p72`](Lean/DiophantineConsistency/BFS943/IPRAQuot170p72.lean),
[`p74`](Lean/DiophantineConsistency/BFS943/IPRAQuot170p74.lean); records
[71](research/p170-71-endpoint/README.md), [72](research/p170-72-endpoint/README.md),
[74](research/p170-74-endpoint/README.md)), through a new Carrier65 calibration
at the BFS943 ports
([`BFS943/IPRACarrier65BFS943`](Lean/DiophantineConsistency/BFS943/IPRACarrier65BFS943.lean),
[record](research/bfs943-carrier65-calibration/README.md)): the five
`Equations` give a FixedSource, and `halt_outer` reads Carrier65 coordinates off
the BFS halt seeds. Each 170 zero is restored to a Carrier65 zero (`A = τ²`,
`k ≡ R ± 1` mod `E` or `q⁴`, the `−1` sign excluded by growth; 74/438 through
coprimality and adjacent integrality). **With this, every compact-tuple point
at the direct-BFS943 ports is closed.**

**66's fifteen-positive 30 / 78, 26 / 87 and 24 / 88, CLOSED (2026-11-07)** at
the compact44 ports (`Compact44/P66*`, `C44Short15*`,
`Compact44/IPRAPositive66p78`, `66p87`, `66p88`;
[record](research/fifteen-p66-endpoint/README.md)).

**138's eleven-integer 924 / 107, CLOSED (9 November 2026)**
([`P138/IPRAInteger138`](Lean/DiophantineConsistency/P138/IPRAInteger138.lean),
[record](research/p138-integer11/README.md)). This is the tree's first ℤ-row
endpoint. The sentence is `nativeNoZero (signedSplit expression)`: each integer
unknown is written as `aᵢ − bᵢ` over 22 naturals. Its bridge is
`IntegerDomain.IntegerModelBridge`: in every model of `𝗜𝚺₁`, a zero in the ring
of differences exists iff machine 215 halts.
- Soundness reaches source34's `LeafFacts`, then `Source34Converse.halt_iff_facts`.
- Completeness assembles the canonical source34 halt data, the guard Pell pair,
  supported-modulus interpolation by linear stepping
  ([`zrows-toolkit`](research/zrows-toolkit/README.md), stage 3) and an
  intersective root of `(t² + 3)(t³ − 19)`.
- No three-square theorem is involved: the guard is the nonsquare `Budget − 4`.
- `gen_literal.py --check` binds the Lean literal to the pinned JSON.
  `check_ports138.py` binds the six ports to the restored payloads that
  `coefficient_binding` names.

**138's eleven-integer 840 / 108 (the short form), CLOSED (9 November 2026)**
([`P138/IPRAInteger138Short`](Lean/DiophantineConsistency/P138/IPRAInteger138Short.lean),
same [record](research/p138-integer11/README.md)). The short form differs only
in the index modulus, `k = R + 1 + h·4q⁴` instead of `R + 1 + hE`.
- The soundness chain is now generic in the `k` register (`P138Value.regsK`).
  It needs only an index modulus `μ` with `μ ∣ E` and `4q⁴ ≤ |μ|`; the window
  then gives `3R + 1 < |μ|`, and the first-index argument runs modulo `|μ|`.
- Completeness is the native completeness, substituted. `E = 4q⁴(3w+1)(2v+1)`,
  so the short value at `h(3w+1)(2v+1)` is the native value at `h`
  (`P138Value.valueS_update`).
- Both checkers cover both JSONs.

**172's eleven-integer 298 / 146 and 300 / 144, CLOSED (9 November 2026)**
([`P172/IPRAInteger172`](Lean/DiophantineConsistency/P172/IPRAInteger172.lean),
[`P172/IPRAInteger172b`](Lean/DiophantineConsistency/P172/IPRAInteger172b.lean),
[record](research/p172-integer11/README.md)). These are the two lowest-degree
points of the eleven-integer row.
- Both are one linear-cofactor circuit (`LinCof/LCValue.regsK`), generic in
  five slots: the index `k`, `kq2`, `L`, the centre and the radical weight.
- New against 138: `Y` is a free unknown, and the scale `Y = (2t + 1)·q³` is
  recovered at a zero (`LCScale`). Completeness interpolates modulo `I⁴`
  (quartic supported interpolation) because `r = A·t²` carries the factor `A`.
- `gen_literal172.py --check` and `check_ports172.py` bind both literals and
  the six ports.

**135's 352 / 125, 340 / 129, 328 / 130 and 144's 316 / 133, 308 / 140
(eleven integers), CLOSED (9 November 2026)**
([`P135/IPRAInteger135`](Lean/DiophantineConsistency/P135/IPRAInteger135.lean),
[`P144/IPRAInteger144`](Lean/DiophantineConsistency/P144/IPRAInteger144.lean),
[record](research/p135-integer11/README.md)).
- All five are 172's linear-cofactor circuit at the 300-type slots with their
  own centre (`P135Value`) and the radical weight 4 or 64.
- `LinCof/LCFamily.zero_iff_halts` joins `LCLeaf.sound` and
  `LCComplete.lc_complete300` for every centre that does not read `n` and every
  nonzero even square weight; each bridge is an instance of it.
- `gen_literal135.py --check` and `check_ports135.py` bind the five literals
  and the six ports.

**131's eleven-integer two-root 810 / 112, CLOSED (10 November 2026)**
([`P131/IPRAInteger131`](Lean/DiophantineConsistency/P131/IPRAInteger131.lean),
[record](research/p131-integer11/README.md)).
- The front is 138's short form, read from `P138Value.regsK`. The back end is
  new (`P131Value`): `U = r c²`, the linear slot reads the strong root, and the
  output is the two-root norm `Inner² − 4 δ · Guard · Aux`.
- Soundness (`P131Fold.sound`) goes through `ZRows/StrongFold.strong_fold`, the
  early fold stated without any circuit's registers, to `P138Rank.Folded` and
  138's leaf chain.
- Completeness (`P131Complete.complete`) reuses 138's canonical record, guard
  Pell pair and intersective root, with its own supported-modulus interpolation.
- `gen_literal131.py --check` and `check_ports131.py` bind the literal and the
  six ports.

**137's eleven-integer weak product 648 / 115, CLOSED (10 November 2026)**
([`P137/IPRAInteger137`](Lean/DiophantineConsistency/P137/IPRAInteger137.lean),
[record](research/p137-integer11/README.md)).
- The front is the weak front `Y = v q` with the saturated carrier
  `zc = T Dcar + K M + H (v − q²)`, `M = 2q²` (`P137Front`, shared node for
  node with 135's 398 / 121). The back end is the single product
  `δ Z² − S² BP Df Cy` (`P137Value`).
- Soundness (`P137Fold.sound`): a zero forces `S ∣ Ac`, and
  `P137Bootstrap.recover` then gives `v = (1 + 2v') q²`, so the weak registers
  are 138's at `v'`; `ZRows/StrongFold.strong_fold` gives `P138Rank.Folded` and
  138's leaf chain gives the halt.
- Completeness (`P137Complete.complete`) reads 138's canonical record at the
  new scale; the guard `4 (3 Budget − 4)` is a nonsquare because no square is
  2 modulo 3.
- `gen_literal137.py --check` and `check_ports137.py` bind the literal and the
  six ports. The package's other three eleven-integer equations (640 / 118,
  580 / 119, 574 / 122) are dominated by 125's 488 / 118 and 464 / 119.

**135's eleven-integer weak cofactor 398 / 121, CLOSED (10 November 2026)**
([`P135W/IPRAInteger135W`](Lean/DiophantineConsistency/P135W/IPRAInteger135W.lean),
[record](research/p135w-integer11/README.md)).
- The front and carrier are 137's weak front, node for node (`P137Front`). The
  back end is the linear-cofactor norm form with radical weight 4
  (`P135WValue`): the guard `P` is a second radical, not a factor of the
  cofactor.
- Soundness (`P135WFold.sound`): the norm form gives `P = g²` and three pairwise
  coprime squares `B`, `Df`, `δ Cy` (`P135WRoots`); `S ∣ Ac` recovers the scale,
  and `ZRows/StrongFold.strong_fold` gives `P138Rank.Folded`.
- Completeness (`P135WComplete.complete`) reads 138's canonical record at the
  new scale, reuses 138's guard Pell pair (the discriminant is `Budget − 4`),
  and uses the quartic interpolation `ZRows/QuarticInterpolation`.
- `gen_literal135w.py --check` and `check_ports135w.py` bind the literal and the
  six ports.

**125's eleven-integer three-root norm 488 / 118 and 464 / 119, CLOSED
(10 November 2026)**
([`P125/IPRAInteger125`](Lean/DiophantineConsistency/P125/IPRAInteger125.lean),
namespaces `Form488` and `Form464`;
[record](research/p125-integer11/README.md)).
- The front is 138's native front, gate for gate. The back end is the
  three-root norm `ZRows/ThreeRoot.norm3` of the slot and the radicands
  `9 S² Df`, `S² δ Cy`, `81 S² Dt Dg` (`P125Value`); the centered form is the
  direct form at `n + Q V` (`valueC_shift`).
- Soundness (`P125Fold.sound_direct`, `sound_centered`): the three radicands
  are separated modulo 3, so a zero makes each a square (`P125Roots.roots`) and
  gives `S ∣ Ac`; `ZRows/StrongFold.strong_fold` gives `P138Rank.Folded` and
  138's leaf chain gives the halt.
- Completeness (`P125Complete.complete_direct`, `complete_centered`) reuses
  138's canonical record, 137's guard Pell pair at `2 s`, and
  `ZRows/LinearInterpolation.supported_interpolation` without a multiplier.
- `gen_literal125.py --check` and `check_ports125.py` bind the two literals and
  the six ports.

The eleven-integer Pareto row is thereby closed.

Every other compact-tuple frontier point still lacks a Lean Con(ZFC) proof.
That includes:

- (the fourteen-positive Pareto row is closed: 55's and 59's 52 / 79 on
  121x8801, 188's 94 / 67 and 118 / 66 on block-mask2963, 183's 150 / 65 and
  192's 174 / 69 on admissible942; see below);
- (170's 154 / 72, 162 / 71 and 74 / 438 are closed: see above);
- (184's eleven-positive 104 / 174 is closed: see above);
- (the ten-positive Pareto row is closed: see the BFS943 paragraphs above);
- (the nine-positive Pareto row is closed: all four points on 121x8801.)
  **82's nine-positive 726 is CLOSED** (9 November 2026, 18cc3f2003):
  `Nine121/IPRANine82p726`, record `research/nine-positive-p82-726-endpoint/`.
  Its source is the package-31 parent itself (source65's kernels pin
  `1c336ba0…` with only the row operations of `N101Source.transformed`), so
  `Source31Facts`/`Source31Converse` carry over unchanged. New are the
  source65 layout (`N82Layout`, 7+38+39 shared-tap records, its own
  `SparseCheck` certificate), the prefix L = bB¹⁹⁹¹, N = 2^17079501·bB¹⁰⁵⁷,
  height 1873 (`N82Prefix`, `N82Contract`), Jones's F = (A²−1)(iJC²D)²+1
  (`SatPellJ`), and the Laurent majorant T = 4T₀, S = 2¹⁸C⁷ (`N82Majorant`):
  three `Kron4` identity checks plus the generic top-group domination lemma
  `TopDom.pos_split` for A, Z ≥ 2²⁰, replacing the package's 32,637-term
  translated certificate. **101's nine-positive 1,057 is CLOSED** (8 November 2026,
  6a88ab32e1): `Nine121/IPRANine101p1057`, record
  `research/nine-positive-p101-1057-endpoint/`. The package's 36,309-term
  certificate is the 2,599-term defect Π² − σ²DFI, translated. Lean checks
  the defect identity by one kernel Kronecker evaluation (`Kron4`) and gets
  positivity by domination for A ≥ 2²⁰. **105's nine-positive 456 is CLOSED**
  (8 November 2026, 7e21d56246): `Nine121/IPRANine105p456`, record
  `research/nine-positive-p105-456-endpoint/`. 105's H1868 tables are 101's
  layout untranslated (the source polynomial is X² times 101's), so
  `N105Layout.coeff_target` follows from 101's. Its finalizer `N105Finalizer`
  is a sibling of `N9Finalizer`. **101's nine-positive 420 is CLOSED** (8 November 2026,
  d4758e684f): `Nine121/IPRANine101p420` gives native, standard and
  equality-only iPRA equivalences for the literal `N101p420Graph.n451` at
  `Mixed121Ports.ports` (record `research/nine-positive-p101-420-endpoint/`;
  `check_graph.py` binds it to the pinned JSON `ea0804c3…`). The new reusable
  layers are the internal 31-source ↔ machine-215 calibration
  (`Source31Facts`, `Source31Converse`), the saturated simple finalizer
  (`N9Finalizer`, which 105's 456 shares), and the sparse digit-extraction
  contract (`SparseCentral`, `SignedDigits`, `LowMask`, `SparseExtraction`,
  `SparseCheck`, `N101Contract`).

**Tuple audit (4 November 2026).** After 57, every open point is at a tuple
that the tree's Compact44 calibration does not cover. The tree's `paramKernel rho`
is the original-order K payload (raw SHA-256 `c6d523bd…`). The audit compared
the packages' coefficient files with it:

- **Directly indexed BFS943 K0** (raw SHA-256 `0a86821a…`), the same 67×8807
  layout with BFS row order: 163, 170, 171, 172, 179, 184, 193 and 194. This
  covers every ten-positive Pareto point, 170's three points, 184's
  eleven-positive point. A research-only direct-BFS
  calibration exists (`research/direct-bfs-*`, `DirectBFS80FixedIPRA`); its
  trace75 closure is in the tree as `BFS943/` since 2026-11-08.
  *Correction (8 November 2026):* this audit's earlier "and most ℤ rows" was
  wrong. The ℤ JSONs of 171, 172, 179 and 194 pin the **source34** K0 (gzip
  `56b512fa…`) in their own directories; only those packages' ten-positive
  subdirectories bind BFS943. Every ℤ row from 11ℤ up is on source34, and the
  10ℤ Sun forms are on 121x8801.
- **`wang943-mixed-121x8801`** (β of 1,064,921 bits): 55's and 59's
  fourteen-positive 52 / 79. *Correction (6 November 2026):* 132's
  fifteen-integer 44 / 111 is **not** on this tuple. Package 132 records only
  the six-port **source34** payloads ("mixed-parity-unrounded-1064921": β
  `6a029139…`, K0 `18c40dd3…`, MC `3fc17cf7…`, MF `78a7befe…`, plus
  `cone_A = 2^1113`, `cone_B = 2^666104`). Source34 shares β, `b = 121`,
  `L = 8801` and the `λ = 2341` controller, but its kernel is
  `D_C = ρ^40 + ρ^41 + ρ^1100 + ρ^2200 + bands` with `D_R = ρ`, and its high
  mask is parity-separated (`ρ^(1000+2j) + ρ^(1021+2j)`). It needs its own
  calibration, and 44 / 111 would also be the tree's first ℤ-variable
  endpoint (signed-pair bridge plus the signed Pell / centered-budget
  reduction of `132-signed-caps-free-scales/lowdegree/PROOF.md`).
  *Obstruction (7 November 2026):* its guard `G = budget − pos` with
  `pos = 1 + p₁² + p₂² + p₃(p₃+1)` makes the completeness direction
  (halting ⟹ integer zero) need, inside every model of `𝗜𝚺₁`, a
  representation `budget = pos(p₁, p₂, p₃)` of the canonical family's budget,
  i.e. `4·budget − 3 = (2p₁)² + (2p₂)² + (2p₃+1)²`. That is Legendre's
  three-square theorem for `N ≡ 1 (mod 4)` (PROOF.md §7, “Represent the new
  positive budget by the three private Pos coordinates”; §6 uses it again to
  reach the predecessor). The canonical family has no free parameter that
  moves `budget`, and neither Mathlib nor this tree proves the three-square
  theorem, even over ℕ. Soundness (zero ⟹ halting) needs only `pos > 0` and
  is not affected. Every ℤ row whose guard is a `Pos` form inherits the same
  obstruction. The source34 calibration
  ([record](research/source34-calibration/README.md), `Lean/…/Source34/`)
  is in progress for the soundness half. 281 of the
  618 `Compact44` modules use the 67×8807 layout constants directly. This is
  not only a change of constants: its kernel is `K = D_C + B·D_R`, with its
  own packing interface and controller
  (`55-congruence-norms/native/SOURCE_CHAIN.md`). A calibration was started
  on 5 November 2026
  ([record](research/mixed121-calibration/README.md), `Lean/…/Mixed121/`).
  Thirty-two modules, plus 22 mechanical width ports in `Mixed121/W121/`
  (about 6,700 lines), now prove the following:
  - the symbolic kernel and support facts;
  - the radix-four clause decoder and the coefficient digit form;
  - one decoded reflected band;
  - `K` in every model, as two rotated bands plus the bare part;
  - the flattened family, with its carry room `3·mass + 1 < 2^120`;
  - the four ports, with the bounds the leaves need;
  - the §3 mask facts (`popcount(MC) = d − 989`, `popcount(MF) = 989`,
    `MC` even, `MF ≡ 4 (mod 8)`);
  - the native-cell decoder;
  - **the whole `LeafFacts` halting chain at the 121x8801 ports**, from
    `symbolic_aligned` to `Mixed121Halt.halts_of_facts`: every positive
    valuation with `LeafFacts Mixed121Ports.ports v` in a model of `𝗜𝚺₁`
    gives `∃ T, first (run₂₁₅ T) = 0`. Axioms: `propext`,
    `Classical.choice`, `Quot.sound`.

  This is the counterpart of `CompactLeafFactsHalt.halts_of_facts`.
  `LeafFacts` is stated for arbitrary ports, so the chain was a tuple-level
  port; it needed no controller.

  **52 / 79, forward direction (2026-11-06):** `Mixed121/P55Graph`, `P55Root`,
  `P55Norm` and `P55Facts` prove that a positive zero of package 55's
  degree-52 equation at these ports gives `LeafFacts`, hence
  `P55Facts.halts`. The graph is checked against the pinned JSON by
  `research/mixed121-calibration/tools/generate_p55.py --check`. What remains
  is per-form or in the completeness direction:

  **52 / 79, CLOSED (2026-11-06):** the converse layer is ported
  (`Mixed121Seeds.halt_first_gamma`, the canonical halt data, with the λ = 2341
  controller), `P55Converse.converse` builds the witnesses, and
  `Mixed121/IPRAPositive55` gives native, standard and equality-only iPRA
  equivalences `nativeNoZero (52/79) ↔ ¬mappedNativeRefutation`.
  Package 59's 52 / 79 (a different polynomial at the same ports, CLOSED
  2026-11-07) transfers this bridge: `Mixed121/P59Graph` shows its residuals
  evaluate as 55's, and `Mixed121/IPRAPositive59` gives the three endpoints.
  The fifteen-positive points on the same tuple are CLOSED too (2026-11-07):
  59's 91 / 69, 101 / 68 and 125 / 67, 56's 54 / 73 and 46 / 74, and 47's
  44 / 75 (`Mixed121/Short15*`, `Mixed121/IPRAPositive59p69` … `IPRAPositive47p75`;
  the new soundness step excludes `Nk = Nt = −1`).
  Package 54's fifteen-positive gate lists 80 / 70, 78 / 71 and 64 / 72 are CLOSED
  at these ports too (2026-11-08; `Mixed121/IPRAPositive54p70`, `54p71`, `54p72`,
  through `Short15P54Split`). They are 54's circuits instantiated at 55's ports;
  54's literal equations on its own c54 tuple (base `2^429959`) remain
  uncalibrated.
  - (44 / 111 is on the source34 tuple; see the correction above.)
  - the witness construction for halting ⟹ solvable (packing, rank and the
    `λ = 2341` controller);
  - the iPRA endpoints.
- **admissible942** (β of 189,269 bits; `candidates/one-page-admissible942`):
  183's 150 / 65 and 192's 174 / 69. 188 binds block-mask2963.

  **183's 150 / 65, CLOSED (2026-11-07).** The modules are in
  `Lean/DiophantineConsistency/Adm942/` (36 of them), a port of the
  CURRENT2011 in-model calibration to `L = 4027`:
  - soundness: `Adm942Soundness.zero_halts`;
  - construction: `Adm942Construction.halt_positive_zero_closed`;
  - the admissible942 Local Normalization Lemma, proved directly by a
    column-sum argument in `Adm942LocalNormalization` (3 modules instead of
    2011's 51).

  `Adm942/IPRACarrier65Adm942` gives native, standard and equality-only
  iPRA equivalences `nativeNoZero (150/65) ↔ ¬mappedNativeRefutation`.
  `research/admissible942-calibration/tools/check_forms.py` binds the Lean
  syntax to `carrier65.json`, and `check_recipe.py` / `check_ports.py` bind
  it to the payloads.

  **192's 174 / 69, CLOSED (2026-11-07).** `Adm942/Adm942ThirteenOuter` and
  `Adm942/Adm942ThirteenCarrier` retarget the second-Pell-root reduction onto
  the admissible942 window. The final bridge is
  `IPRAOrdinary12.bridge_of_positive IPRACarrier65Adm942.positiveBridge`.
  `Adm942ThirteenCarrier.native/standard/reference_equivalence69` are the
  three iPRA endpoints for `expressionAt69` at the admissible942 ports.

  **192's 170 / 70 (the oriented companion), CLOSED (2026-11-07).**
  `compact13/positive13_oriented.json` replaces `L = V²` by `L = (cT − R)V`.
  `Adm942/ThirteenOriented70` generalizes the restoration to any `L ≥ |V|`
  and proves `|V| ≤ (cT − R)V` at a zero (`cT − R = 0` is impossible by the
  auxiliary norm; `c < f²` by the strong norm); `Adm942/Adm942Oriented70Carrier`
  builds the completion with `m = −e₄ + (1 + h·L)·g` and gives
  `native/standard/reference_equivalence70o`.
  `research/admissible942-calibration/tools/check_oriented70.py` binds the JSON.
- **block-mask2963** (β of 139,261 bits; `candidates/one-page-block-mask2963`):
  188's 118 / 66 and 94 / 67.

  **Both CLOSED (2026-11-07).** `Lean/DiophantineConsistency/Bm2963/` (31
  modules) ports the admissible942 calibration to `L = 2963` with one clause
  band at 1956 (phase zero from the marker parity first, then decoding):
  - soundness `Bm2963Soundness.zero_halts`, construction
    `Bm2963Construction.halt_positive_zero_closed` (Local Normalization proved by
    column sums), Carrier65 bridge `IPRACarrier65Bm2963.positiveBridge`;
  - `Bm2963Carrier118.native/standard/reference_equivalence118` through
    `ModelCarrierScaled.zero_iff118`;
  - `Bm2963Carrier94.native/standard/reference_equivalence94`, with its own
    ordinary soundness chain (`ordinary_halts`) and completeness `i ↦ Δi`.

  `research/block-mask2963-calibration/tools/` binds the payloads
  (`check_recipe.py`) and both JSON forms (`check_forms.py`).
