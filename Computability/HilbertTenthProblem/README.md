# Hilbert's tenth problem: Jones's articles on Diophantine representation

The [iPRA unification plan](https://github.com/VladimirReshetnikov/RH/blob/main/Logic/PrimitiveRecursiveArithmetic/UNIFICATION-PLAN.md)
describes downstream adapters for selected reductions
and their separate object-theory checks.

Corrected editions and a Lean 4 formalization of six articles on Hilbert's
tenth problem, Diophantine representation of recursively enumerable sets and
universal Diophantine equations by James P. Jones and coauthors:

| Year | Authors | Title | Journal | Engine |
|---|---|---|---|---|
| 1974 | J. P. Jones | Recursive Undecidability—An Exposition | *Amer. Math. Monthly* 81, 724–738 | pdfLaTeX |
| 1976 | J. P. Jones, D. Sato, H. Wada, D. Wiens | Diophantine Representation of the Set of Prime Numbers | *Amer. Math. Monthly* 83, 449–464 | pdfLaTeX |
| 1978 | J. P. Jones | Three Universal Representations of Recursively Enumerable Sets | *J. Symbolic Logic* 43, 335–351 | LuaLaTeX |
| 1980 | J. P. Jones | Undecidable Diophantine Equations | *Bull. Amer. Math. Soc. (N.S.)* 3, 859–862 | pdfLaTeX |
| 1982 | J. P. Jones | Universal Diophantine Equation | *J. Symbolic Logic* 47, 549–571 | XeLaTeX |
| 1984 | J. P. Jones, Yu. V. Matiyasevich | Register Machine Proof of the Theorem on Exponential Diophantine Representation of Enumerable Sets | *J. Symbolic Logic* 49, 818–829 | pdfLaTeX |

**Fixed-input specializations for Con(ZFC)** (not formalized). The report
[`con-zfc-diophantine-forms`](../DiophantineConsistency/con-zfc-diophantine-forms/README.md)
is now under `Computability/DiophantineConsistency`. It holds waves 5–25
(batches 221–241, one hundred and sixty-five packages).

Until wave 11, every finished equation applied the native-window/Pell
compiler below, with its input interface removed, to the blank run of the
215-state ZFC machine
(`Computability/BusyBeaver/Research/ZFC/candidate-k215/k215.tm`). The result
is an explicit polynomial with fixed integer coefficients, and by an ordinary
argument formalizable in ZFC, ZFC proves "no solution" ↔ Con(ZFC). Wave 11
adds finished direct quartics in the numerical proof calculus C222, with no
coefficient tuple and without K215, this compiler or Jones; waves 12–25
bring them down to 201 naturals and 208 unrestricted integers
(report sources 194 and 191).

That route is not required. By Vladimir's direction, a proposal is free to
use another encoding instead of K215, Jones's universal equation or this
compiler, provided it proves its own calibration; see the report's section
"Any encoding is welcome".

As the packages state them:

- nine positive unknowns in 420 operations, or at degree 997,810;
- ten positive unknowns in 75 operations at degree 402, or at degree 190;
- 10 unrestricted integers at degree 1,245,324 in 467 operations, via a
  cited 2026 preprint of Z.-W. Sun (not formalized, not checked at intake);
- 11 unrestricted integers without that preprint, in 107 operations or at
  degree 298, 14 at degree 82 in 113 operations, and 15 at degree 44 in 111;
- eleven positive unknowns at degree 174 in 104 operations;
- twelve positive unknowns at degree 70, and thirteen at degree 28;
- fourteen positive unknowns at degree 24, at degree 94 in 67 operations or 118 in
  66, or in 65 operations at degree 150;
- a fifteen-positive equation in 66 operations at degree 157 (dominated across
  counts by the fourteen-positive 65 / 150);
- a quartic in 37 unrestricted integers, a sextic in 30 and an octic in 25.

These are fixed-instance results, so the universal operation bounds stated
below are unchanged. Neither the Diophantine bridge nor the compiler is
formalized. The Lean development proves MRDP and `Jones1982.nine_unknowns`,
the existence of a nine-unknown representation without a degree bound.

The report's Jones-route forms use `Jones1982.Nine.wset_iff_nine` (wave 5)
or its ratio lemmas directly (waves 6–11), with `Jones1982.USys_of_mem`, for
a fixed parent system or quartic. None uses `nine_unknowns`, which fixes
ν = 58. Their new arguments are unformalized, so the new polynomials are not
themselves instances of a Lean theorem.

The established arithmetic bounds are **74 operations for a complete
certificate and 84 for one universal polynomial**. The
[factored first-norm certificate](Papers/research-wip/native-stream-queue/complete74_factored_first_norm.md)
costs **40M+34A**, including a version with **20 positive witnesses and nine
comparisons**. It replaces `(E²+X)(kY)²` by `L(L+k)`, with E=XY and
L=E(kY), preserving every complete comparison and the full SOS polynomial
on all supplied tuples. The fully paid SOS version costs100 operations
at exact degree84. Independent source and mathematical reviews pass.

The [actual rejecting-compiler theorem](Papers/research-wip/native-stream-queue/complete83_rejecting_compiler.md)
and [independent semantic review](Papers/research-wip/native-stream-queue/review_complete83_rejecting_compiler.md)
**refute the shared-projection83 proposal with its inherited compiler
recipe**. Both resonant binary proofs now combine with odd completion to
produce all18 positive witnesses at unbounded ordinary inputs on every
original powers-of-five modified75 compiler slice. The explicit normalized
three-state program that enters a permanent loop has empty language,
so its constructed inputs are false positives. The six source ports retain
the required MF_native+B-1 shift. This is a quantified existence proof;
no giant compiler export or Pell tuple is materialized, and acceptance at
every input is not claimed. Historical open-status notes below are retained
and superseded for this specific candidate. **84/187/18 remains the proved
universal minimum-operation point**; unrelated83 constructions and the
separate independent-gamma83 proposal are not refuted by this theorem.

The [local norm unit guard](Papers/research-wip/native-stream-queue/complete92_norm_unit_guard.md) gives a complete
universal **92=52M+40A**, **17-positive-witness** polynomial of **uniform exact
degree 325**, with exactly the same positive zero tuples as the reviewed90/406
construction. It retains the same67 parent producers and pays25 new rows for
`F92=P5*(A_rat²-D*B_rat²+1)-1`. The even denominator `B_rat` makes the guarded
factor1 or2 modulo4; at an integer zero it must therefore be+1, forcing
`P5=1` and the local norm to vanish. The unique integral root `f=A_rat/B_rat`
is positive by the same accepted signed-domain theorem. The
[independent review](Papers/research-wip/native-stream-queue/review_complete92_norm_unit_guard.md) reconstructs all92
rows and proves the whole-output identity
`F90=P5*F92+(P5-1)*(2*P5*A_rat-1)`, the exact degree325 leader and its uniformly
nonzero coefficient `32*Bm1^202`. Fresh root normal/optimized author and reviewer
receipts pass. The naive degree bound335 is not the exact degree. This adds a
lower-degree17-witness choice;90/406/17 and the established84/187/18 operation
frontier remain available, with no global optimality assertion.

The [quadratic root elimination](Papers/research-wip/native-stream-queue/complete90_signed_root_elimination.md)
gives a complete universal polynomial with **90=52M+38A operations**,
**17 positive witnesses**, and **uniform exact degree 406**. It deletes the
strong root `f`, retains all 67 parent rows independent of `f`, and pays for
23 new rows computing the full quadratic field norm. Every row and supplied
port is live. On the full retained positive domain, `D>c>0` makes the inverse
denominator nonzero before any native equations are imposed. Each new zero
therefore restores a unique nonzero integer `f`; the accepted signed-quotient
positivity theorem and literal `(f,T)→(-f,-T)` symmetry force `f>0`.
Deletion and restoration give a bijection of complete positive zero sets,
preserving the ordinary input and unchanged valid fixed-program recipe.
The [independent review](Papers/research-wip/native-stream-queue/review_complete90_signed_root_elimination.md)
rebuilds the full source, verifies the output identities and exact degree,
and checks the uniformly nonzero coefficient `1024*Bm1^252`. Root repeats
fresh normal/optimized author and reviewer receipts; a separate mathematical
challenge finds no gap. The naive degree bound is 426. This is a new witness
tradeoff; **84/187 with 18 witnesses** remains the minimum-operation choice,
and **85/155**, **86/131** and the other degree tradeoffs remain available.

The [reduced auxiliary coefficient](Papers/research-wip/native-stream-queue/complete85_reduced_auxiliary_degree.md)
gives a complete **85=47M+38A**, **18-witness** universal polynomial of
**uniform exact degree155**, improving the previous **85/175** choice.
One new subtraction replaces the auxiliary coefficient by `Delta*(f²-1)`;
all other83 parent definitions and the seven finalizer rows remain literal.
The actual full outputs satisfy
`Fnew-F84=P5*Ns*(Ns-Delta)*(V²-y²)`.
An integer-unit argument and the strong factor's modulo4 sign force
`Ns=Delta` at every integer zero with `Delta!=0`; at `Delta=0` both outputs
vanish. Thus the complete integer zero sets agree at identical supplied
coordinates, while universality uses the parent's unchanged positive
fixed-program slices. The [independent review](Papers/research-wip/native-stream-queue/review_complete85_reduced_auxiliary_degree.md)
reconstructs all85 paid rows, proves the exact seven factor degrees
**22,18,32,28,7,2,46**, and checks the complete degree155 leading form with
uniformly nonzero coefficient `-32*Bm1^92`. The naive gate bound is165.
All25 supplied ports and18 witnesses remain live. General minimum-operation
**84/187**, the comparison count **74**, and lower-degree choices such as
**86/131** remain available; this is an improved operation/degree tradeoff.

The [scaled strong output](Papers/research-wip/native-stream-queue/complete84_scaled_strong_output.md) lowers the
complete universal polynomial to **84=47M+37A operations**, with **18 positive
witnesses and uniform exact degree 187**. Reusing the paid main coefficient
saves one multiplication across the strong and auxiliary blocks. The entire
new polynomial is `F84=Delta*F85`; `Delta=(a+1)(a+3)>0` on every allowed
positive tuple before any equation is imposed. Thus the full positive zero
sets, ordinary input and fixed-program recipe are unchanged.
The [independent review](Papers/research-wip/native-stream-queue/review_complete84_scaled_strong_output.md) checks
all 84 gates, the complete output identity and the uniform degree argument;
a separate mathematical challenge and fresh normal/optimized replays pass.
The gate-propagated degree 197 is only an upper bound. The comparison-system
bound remains **74**; the lower-degree **85/155** and other reviewed choices
remain available. Earlier entries retain their historical counts; the current
minimum polynomial count is **84**, with no global optimality claim.

The [four sandpile certificate reports](Papers/research-wip/native-stream-queue/review_new_sandpiles_0d7f51c44.md)
at **0d7f51c44** give fixed-arity certificates with unbounded witness values
for binary stabilization, binary target firing, repeated target firing,
and finite total global stabilization. Their supplied sources have
**11469/14778/17275/14571 operations**, **2566/3308/3865/3262 witnesses**
and **exact degree18**. Fresh checks of all58093 rows verify closure,
liveness, the literal sum-of-squares suffixes and a full-source degree18
specialization with coefficient48; root repeats normal/optimized receipts.
All320 member hashes and30 exact text-read spans are authenticated.
Raw physical-input decoding and an existential box/radix are paid, while
the imported physical universality simulations and raw machine-input
reduction remain separate dependencies. No complete residual-to-macro
reconstruction or universal-operation improvement is claimed.

The [eight arithmetic/compiler arrivals](Papers/research-wip/native-stream-queue/review_new_arithmetic_0d7f51c44.md)
at **0d7f51c44** have2622 authenticated entries and27 exact text-read records.
Fresh independent checks, repeated by root on the literal source, confirm
Report55's **184016=72093M+111923A**, **41309-witness**, **exact-degree12**
chronological matrix certificate and all23618 squared residuals. Its fixed
matrix context and imported module semantics remain explicit. Reports66/69
reduce witnesses for separately compiled finite-horizon tables; Report67's
**12** counts POWER leaves, with no optimized gate source supplied at that
interface. The two A196460 reports concern finite-table counts, while
Reports70/71 improve CA recognition radii and require new arithmetic
evaluators for their changed rules. No lower paid unbounded compiler was
found in the recorded read scope; the universal84/187 and85/155 points remain.

The [twelve signal/particle reports](Papers/research-wip/native-stream-queue/review_new_signals_0d7f51c44.md)
at **0d7f51c44** have2035 authenticated archive members and57 recorded
text-read spans. Reports64–65 supply the strongest future interface:
one guarded five-live-signal machine per fixed counter program, followed
by an exact `30D` instruction clock. Their integer formulas still have
arity growing with the chosen horizon `T`; the fixed-arity unbounded
history representation is missing. The reported **344/367**-operation
rotation certificates and **48/57**-operation local-realization certificates
represent decidable predicates, not universal halting. The real-input
nonexistence result does not prohibit integer-input Diophantine certificates.
Root independently authenticated all archive/member/read-span hashes.
Chronology proofs and reported arithmetic source counts were not rebuilt
in this scoped intake; no new universal bound is entered.

The [new hat-query threshold review](Papers/research-wip/native-stream-queue/review_hat_threshold_afd7ffabb.md) checks the main deterministic threshold2 proof chain in1147 TeX lines, authenticates all9 archive members and reads both provenance guides. The coloring/cylinder obstruction and rare-loss block construction support the inspected theorem with its deterministic, fairness and budget hypotheses. Expected query cost is not a paid arithmetic gate count: unbounded decision-tree depth, lookup and finite accepting-certificate compilation remain open. Packaged programs were not executed; remaining manuscript sections and external attribution are unreviewed.

The [hat-surplus Part II publication review](Papers/research-wip/native-stream-queue/review_hat_publication_95527cf73.md) confirms integration at95527cf73, retains65 old plus55 prefixed manuscript labels and checks all250 references. Its821 read lines cover provenance, the sound finite pairing/syndrome optimum and the effective-cost interface. The construction uses block-size-dependent Boolean computations and requires a computable sublinearity modulus for its effective general schedule; it supplies no paid fixed-arity halting compiler. Infinite growth/category proofs, external attribution and packaged programs remain outside this review.

The [three surreal publication reviews](Papers/research-wip/native-stream-queue/review_surreal_publication_5c32fda02.md) cover the Cantor-subfield integration at6f5f9954c, named-symmetry Part VIII at1404038df, and perfect-gap source04 at5c32fda02. All17 immutable blobs and nine raw diffs are authenticated;3779 precisely scoped diff lines were read. The label censuses are56→70,296→372 and236→313. Named operations remain distinct from a uniform evaluator, and the exact PA residue-image theorem uses nonstandard finite sums/overspill and one shared standard-system oracle. The inspected interfaces supply no paid ordinary-integer compiler. The perfect-gap proof and its imported Borel-standard-system theorem are not fully reviewed; PDF/build and historical finite-test claims remain outside the evidence.

The [Parts XI–XII publication review](Papers/research-wip/native-stream-queue/review_polish_publication_4f03443e0.md) separates merge4f03443e0 from the actual Polish-report write dd26f917c. It retains all784 old labels among923, checks2500 references, maps101 delivered labels and authenticates six placed support files. The full README diff,2013 selected TeX lines and two status notes were read. The fixed beta decoder still carries an internal universal recurrence, and its ordinary-exponentiation recoder is open; the group-completion criterion gives topology, not a finite integer certificate. Main fusion/class-manifold proofs and external ATR₀/HMS dependencies are outside certification. Root independently checks immutable blobs,14 archive members, all16 read spans and placement/label mappings. No paid compiler bound changes.

The CA, definable-operations, catalogue, matrix, sandpile, box, signal,
commuting-action, Polish-threshold and batch91/92 reciprocal publications
now have the bounded reviews linked below. All reported catalogue/box/signal/
reciprocal corrections are applied, with edited PDFs rebuilt. The six new
foundations/reversion archives have the bounded intake linked below; the
complex-transseries placementec91f8c7c itself retains only commit-summary/
diff-statistic intake. The foundations publication abba38172 and its five
ancillary placements at350b9a954 now have the bounded review linked below.
Batch93 reciprocal c70ced0dd and the Lean-scope correction b8bc36acc
also have the bounded review linked below. Transseries placement6132faa30
now has an archive/placement and selected-interface review. The unknot-recognition
adaptation78333302d now has a bounded computational-interface review; its
imported source implementations and archives are not audited. Batch95
reciprocal ddb36da6c now has the bounded review linked below. The BCH
history/adaptation abb123637/ad52ef11e now has a bounded formal-interface
review, an analytic-domain correction and a rebuilt combined PDF. The seven archives
at62846e17a,7be14aa84,fb9f5884b,26e036956 and78528873b now have authenticated
intake reviews: five complete manuscript reads, selected atom/hat interfaces
and a separate hat endpoint-dependency challenge. Earlier guide-only and
ancillary-placement reviews keep their exact boundaries. Padded
reversal now has complete129-operation sources:47 witnesses/SOS227/degree40
or46 witnesses/SOS224/degree52. Native AND remains in the loader, so a
cheaper loading/accepting-history compiler is still needed for a universal
improvement. The universal84/187 and85/155 points remain unchanged.

The [moving-gap/Borel publication review](Papers/research-wip/native-stream-queue/review_path_forest_publication_eea159818.md) checks the actual write eea159818 through the full231-line guide diff and1,458 selected article lines. All37 archive members,29 placement/reuse records and236 source-label routes authenticate; all216 prior labels survive among479. Its finite rod-coefficient algorithms and rational bounds supply no fixed-arity integer compiler, and the analytic completion cannot replace the original counts at all large integers. Root's [notation correction and build record](Papers/research-wip/native-stream-queue/review_path_forest_publication_eea159818_root.md) repairs one missed J→calligraphic-J renaming, retains its exact old term in the review, and rebuilds the114-page PDF with unchanged958 auxiliary label entries and no warnings or box diagnostics. Full analytic proofs, historical suites and numerical sign claims remain outside this bounded review.

The [Part XVII horizons publication review](Papers/research-wip/native-stream-queue/review_horizons_write_a21a42d8c.md) authenticates the actual write at a21a42d8c, all nine archive members, five placements and 70 original label routes. The full 557-line guide diff and 1,698 selected article lines support the arithmetic and fixed-standard-complexity interface review. Three overbroad summaries are corrected with numbered counterexamples: multiplication is not closed on every fixed Ω^[B], the set-likeness criterion needs A≥2 and nonempty B, and set-base collapse needs a set ordinal a≥2. The [Part XVI follow-up](Papers/research-wip/native-stream-queue/review_horizons_xvi_corrections_a21a42d8c.md) qualifies the earlier unqualified review passes: empty orders/schedules fall outside the supplied tower/history definitions. Explicit empty cases now repair the digit/converse arguments, the source converse and adjacent tower summary state their nonempty domain, and the GB completion proof remains valid. The [root correction and build record](Papers/research-wip/native-stream-queue/review_horizons_write_a21a42d8c_root.md) binds the repaired report without changing theorem numbers. Full spectrum/calibration/truth/variation/unrolling proofs remain outside this bounded review; no supplied helper ran and no paid fixed-arity integer compiler follows.

The [Beyond-Ord horizons placement review](Papers/research-wip/native-stream-queue/review_beyond_ord_horizons_placement_6571ee1af.md) authenticates all nine original members and five exact ancillary placements at6571ee1af, including four internal hashes and17 inherited read spans. Part XVII is a planned assignment at that checkpoint: the host guide, article and PDF are unchanged, despite the commit wording “printed whole.” The finite-tree arithmetic is relative to supplied ordinal coefficient operations; the natural-coefficient demo provides no paid fixed-arity history. Full source proofs, supplied tests and PDFs remain unreviewed. Root independently checks39 byte records and34 spans and rereads the216-line selected arithmetic interface.

The [Beyond-Ord Part XVI publication review](Papers/research-wip/native-stream-queue/review_beyond_ord_write_62b16914e.md), with [independent GB proof challenge](Papers/research-wip/native-stream-queue/review_beyond_ord_gb_62b16914e.md) and [root correction/build record](Papers/research-wip/native-stream-queue/review_beyond_ord_write_62b16914e_root.md), checks the selected choice-free history and completion chain at62b16914e, including internal finite-code induction. Three metadata errors are corrected and retained as numbered remarks:1,665 manuscript lines within2,468 archive lines, the actual Mathlibv4.32 pin, and the script output beside itself. Four archives/27members,13placements and227source-label routes authenticate; all2,188labels survive the correction and the994-page PDF rebuild. Full Part XVI, truth/separation/spectrum proofs and supplied programs remain outside the review. Class-order syntax supplies no paid fixed-arity ordinary-integer compiler or operation improvement.

The [packed counter-guard transfer obstruction](Papers/research-wip/native-stream-queue/korec_positive_guard_transfer_obstruction.md), with [independent proof and source review](Papers/research-wip/native-stream-queue/review_korec_positive_guard_transfer_obstruction.md), refutes a specific one-addition deletion from the current one-program376 source. Its rejected **375=143M+232A** variant admits positive zeros at E=2 for every ordinary x≥1, whereas the actual U21 machine diverges on that slice. A proved59-step prefix and30-step infinite cycle contrast with an explicit88-step forged halt containing one false zero branch; all other outer conditions and the complete positive native extension hold. This candidate is distinct from the accepted two-program375 interface. An ordinary product of packed local guard factors also fails by a two-step counterexample. The scalar complement and local Boolean savings remain valid; a cheaper synchronized unbounded-history encoding is still needed.

The [scalar complement reuse](Papers/research-wip/native-stream-queue/residue_affine_complement_reuse.md) and [vector positive-guard template](Papers/research-wip/native-stream-queue/counter_vector_positive_guard.md), with [independent proof and source review](Papers/research-wip/native-stream-queue/review_counter_positive_guard_extensions.md), extend the counter-step savings to every fixed program of the stated form. Reusing the scalar remainder-complement equation saves one addition: the complete SOS costs **10B+21**, with six positive witnesses; its B=14 fixture costs **161=76M+85A**, of exact degree28. For r counters and K states represented directly, positivity forces the branch selector using only two witnesses, giving a paid SOS template of **2(r+2)K+7r+11** operations and degree at most2K+2. This saves three operations against the same template with an explicit Boolean residual. The distinct endpoint interfaces cannot be compared without a paid conversion. The scalar source receives independent inert structure and polynomial checks; the vector result is proof-only. Neither result supplies unbounded iteration or improves the universal84 frontier.

The [centralizer-to-projective bridge](Papers/research-wip/native-stream-queue/positive7_centralizer_projective_bridge_aristotle.md)
now proves that the new universal word family retains the **3=2M+1A ordinary-input
loader**. Naming only the two query words gives four presentation generators,
17681 relator slots and35370 signed alphabet slots; the third word stays a
fixed conjugator. Britton's lemma removes both projective ambiguities, and
the seven-coordinate positive lift and generic column6 compiler apply.
The note supplies exact finite word-composition and coefficient recipes
without expanding the large matrices. Both full hand challenges pass;
the [mandatory scope correction](Papers/research-wip/native-stream-queue/positive7_centralizer_projective_bridge_metadata_correction_aristotle.md)
amends one frozen read-range endpoint. Actual fixed-data/source bindings
remain to be published and audited. The old specialized sparse paired
formulas do not automatically transfer to this conjugator, and the
**84-operation /18-positive-witness /degree187** frontier is unchanged.

The [bounded review of the latest four report topics](Papers/research-wip/native-stream-queue/triage_batch105_computational_relevance_pascal.md)
finds no new Turing-completeness or Diophantine interface in the inspected
guides and theorem statements. A398540's placement game supplies a
fixed-real approximation theorem, while its “universality” question
concerns convolution asymptotics. A224182 supplies a finite combinatorial
certificate; A279551 and A005163 concern enumeration/asymptotic corrections.
The note preserves the source-recorded corrections and questions without
claiming a full proof or numerical audit. Research continues with the
concrete group/word-to-arithmetic bridge.

The [Accepted centralizer branch](Papers/research-wip/native-stream-queue/positive7_higman_centralizer_branch_riemann.md)
now gives a literal **499-generator,17,679-relator** presentation with the
universal word query `W_n=[alpha^(beta^n),t]`. The
[hand membership-to-word-problem lemma](Papers/research-wip/native-stream-queue/positive7_higman_membership_word_problem_aristotle.md)
uses Britton's lemma and the inherited Accepted subgroup. The
[independent branch audit](Papers/research-wip/native-stream-queue/review_higman_centralizer_branch_root.md) passed
for the complete498-generator/17676-relator retained prefix, all three new
fixing relations, query ports and metadata. A separate
[finite two-generator embedding proof](Papers/research-wip/native-stream-queue/positive7_finite_two_generator_embedding_aristotle.md)
preserves all17679 relator slots using the full universal words, including
identity-valued named generators; a counterexample refutes the source's
unqualified shortened formula. The two-generator substitution is proved
but its large arrays are not expanded, and the paid matrix/input/history
interface remains open. **84 operations /18 positive witnesses /degree187**
is unchanged.

The [complete literal Higman presentation](Papers/research-wip/native-stream-queue/positive7_higman_literal_presentation_riemann.md)
now supplies all **499 generators and 17,678 relators** of the preembedding
construction. The [independent full comparison](Papers/research-wip/native-stream-queue/review_positive7_higman_literal_presentation_pascal.md)
passed for every generator, relator, all124 operation traces, all123 cached
lists and the three final words; both original programs ran once after
full preflight and are frozen. The [focused word-premise review](Papers/research-wip/native-stream-queue/review_positive7_higman_word_premises_aristotle.md)
records exact spellings and imported subgroup lemmas. The
[mandatory metadata correction](Papers/research-wip/native-stream-queue/review_positive7_higman_literal_linecount_correction_pascal.md)
amends a frozen primary-text line count (3483 lines,3482 LF separators),
retains the separate failed root metadata check, and changes no scientific
result or execution count. This closes the literal-expansion audit; the
historical20808 continuation remains invalidated by the Section7 kernel
counterexample below. A faithful paid arithmetic interface is still
required, and **84 operations /18 positive witnesses /degree187** is unchanged.

The [Section 7 embedding counterexample](Papers/research-wip/native-stream-queue/review_higman_section7_noninjective_root.md)
refutes an injectivity claim in the printed downstream group construction.
Four independent source conjugates map to the dependent target words
`vp, v, vq, vpq`; the finite presentation (7.10) already kills their
nontrivial four-letter relation. Root's proof passed full independent
challenges by Aristotle and Pascal, with the printed notation checked
visually. The historical **20,808 / 34,232 / 37,937 / 49,792** slot counts
are retained as syntactic substitutions with a refuted embedding premise.
An explicit faithful replacement and its audited count are open. The
earlier **499-generator / 17,678-relator** benign pair and its local
two-relator transducer end before this defect; their materialization
continues. The general **84 / degree 187 / 18-witness** result is unchanged.

The [two-relator affine-line transducer](Papers/research-wip/native-stream-queue/positive7_higman_affine_line_transducer_aristotle.md)
and [complete shared presentation schedule](Papers/research-wip/native-stream-queue/positive7_higman_shared_schedule_riemann.md)
give a hand-counted target pair with **499 generators, 17,678 relators and
three subgroup words**. A free rank-two HNN transfer sends the accepted
configuration directly to the commutator pattern, paying one generator and
two relations. Its exact Britton intersection preserves the old marker and
cached pairs; the new letter does not normalize the whole marker group.
The schedule pays all 48 affine edge leaves, 47 unions, global nonnegative
typing, history extraction and the initial-line restriction. Full independent
hand challenges pass. The valid full-marker decoder, theta projection and
Keep projection remain recorded, including the corrected Keep list length
622 and its two additional relations. The historical ledger gives
**20,808 syntactic relation slots**; its printed embedding premise is
[refuted by a separate review](Papers/research-wip/native-stream-queue/review_higman_section7_noninjective_root.md). A faithful replacement is open.
Materializing and independently auditing all literal presentation words,
embedding images and matrices remains open. The established universal
**84-operation / degree-187 / 18-witness** frontier is unchanged.

The [complete grouped-left compiler](Papers/research-wip/native-stream-queue/positive7_grouped_left_compiler_riemann.md), with [independent full-record review](Papers/research-wip/native-stream-queue/review_positive7_grouped_left_compiler_pascal.md), lowers the saved `r=1,2,4` totals to **798/862/1003 operations**. The exact left-pack identity saves `r` multiplications with unchanged additions, final polynomial, witnesses and comparisons. All **2,663 records** passed an independent literal audit: 2,613 unmoved and nine moved records are retained, while 41 insertions replace 48 old records. Both original metadata programs were fully preflighted, run once and frozen. The collected route remains an explicit hand-proved grammar; a numerical universal presentation, source degree and optimality are still open.

The [persistent Higman ambient](Papers/research-wip/native-stream-queue/positive7_higman_shared_ambient_aristotle.md) proves that cached benign pairs can share one presentation: binary operations use two new letters, marker changes use one paid HNN transport, and one initial shift letter implements all later fixed shifts by named-word conjugation. A direct affine-orbit lemma supplies constants, boxes and finite affine relations inside the same nine-generator group. The [affine-edge recognizer](Papers/research-wip/native-stream-queue/positive7_affine_typed_recognizer_pascal.md) uses 46 literal increment/decrement branches and one global `omega_1(N)` condition, with a full accepting-history proof and an affine final commutator pattern. Independent hand challenges passed; the reusable nonnegativity fragment has a 105-generator, 1,979-relator schedule. Actual presentation words, named embeddings and numerical universal arithmetic bounds still require materialization and audit.

The [grouped left-pack identity](Papers/research-wip/native-stream-queue/positive7_grouped_left_shared_tail_riemann.md) saves another **r multiplications and no additions** for every `r>=1`, using the already paid shared tail power. It collects the relator quartets and factors the two six-field history pairs, with the collected center correction retained inside the correct outer power. Root and Pascal independently passed the full hand proof; inert parent scans identify one preserved arithmetic exit and movable support rows. The resulting **798/862/1003** totals are prospective at this local-proof freeze; a complete successor and independent record audit are separate downstream work. No numerical universal presentation or new general bound is claimed.

The [normalized Higman presentation grammar](Papers/research-wip/native-stream-queue/positive7_higman_benign_recipes_aristotle.md), with [independent bounded source review](Papers/research-wip/native-stream-queue/review_positive7_higman_benign_boundaries_riemann.md), supplies explicit generator, relator and subgroup-word recipes for every primitive in the closed recognizer and commutator pattern. Hand checks correct omitted inherited relations, name collisions and several printed counts. The proposed block construction needs a zero block; all three actual inputs supply one, and a separate finite expression repairs arbitrary block inputs without deciding membership. These are conditional word-list recipes with the primary subgroup-identification lemmas stated as premises. Expansion of the actual group, named embedding images and a numerical universal arithmetic bound remain open.

The [complete grouped right-pack compiler](Papers/research-wip/native-stream-queue/positive7_grouped_right_compiler_riemann.md), with [independent full source review](Papers/research-wip/native-stream-queue/review_positive7_grouped_right_compiler_pascal.md), reduces the saved `r=1,2,4` graphs from **809/875/1021 to 799/864/1007 operations**. Grouped selector polynomials and a shared native/tail power give the general saving; three additional fixed-size power identities save another 3/2/1 multiplications. All **2,670 records** were independently compared: 2,570 literal survivors and 100 insertions replace 135 old records, preserving both exit names, the full final polynomial, witnesses and comparisons. The generic collected branch remains a hand-proved grammar with no fabricated saved example. Numerical universal group data, source degree and optimality remain open.

The [explicit universal unary recognizer](Papers/research-wip/native-stream-queue/positive7_higman_unary_recognizer_root.md), with [independent full proof review](Papers/research-wip/native-stream-queue/review_positive7_higman_unary_aristotle.md), closes the missing finite H-expression step. A literal nine-state loader reduces `n` to the exact U21 input `(0,e,x,0,...)` for `n=2^e(2x+1)`, rejecting zero ordinary inputs. Fifty fixed block alternatives and two `omega_18` alignments encode an actual accepting run; finite support forces a halted state before the zero delimiter. This yields the closed unary `E_U` and, by substitution, the exact universal commutator-pattern set. U21 strong universality remains the inherited foundation. The concrete benign pair, named finite presentation, numerical relators and matrix alphabet are still required; no numerical Diophantine bound follows from the H-macro counts.

The [grouped right-pack proof](Papers/research-wip/native-stream-queue/positive7_grouped_right_pack_riemann.md) gives a paid local saving of **at least `2r+5` multiplications**, with unchanged additions, for every `r>=1`. Three selector Horner polynomials share the cell-mask factor, and one explicitly paid tail power also supplies the native scale. The exact saving is `2r+5-C+D18+E24`; the right polynomial and native scale are preserved on all integer tuples. Root and Pascal independently passed the hand proof, and inert source inspection identifies the two required exits. A complete successor source has not yet been emitted; the numerical universal presentation remains open.

The [signed-integer addition H-expression](Papers/research-wip/native-stream-queue/positive7_higman_integer_addition_pascal.md) constructs exactly `(a,b,a+b)` from `Z,S` and Higman's actual primitives. Four signed local moves preserve the addition invariant until finite support forces a zero triple; the converse gives a finite trace for every sign combination. Root and Aristotle independently passed the complete hand proof. The shorter equality macro and the valid earlier construction are both retained, together with a counterexample to treating index reflection as value negation. This arithmetic relation has no numerical group or Diophantine cost attached.

The [conditional Higman commutator-pattern construction](Papers/research-wip/native-stream-queue/positive7_higman_commutator_pattern_pascal.md) and [independent proof review](Papers/research-wip/native-stream-queue/review_positive7_higman_pattern_riemann.md) give an explicit finite expression that converts a supplied unary `E_U` into exactly `(0,-n,1,n,1,-n,-1,n,-1,0)` for `n in U`. A finite-support pair-chain proof supplies opposite values, and eight explicitly expanded coordinate constraints impose the pattern; no free copy/sign operation is assumed. Four printed source-index/macro errors are retained with counterexamples and correctly derived replacements. The finite expression recognizing the actual universal unary set remains open, along with the benign pair, numerical presentation and matrix data. This fixed pattern conversion supplies no numerical Diophantine operation bound.

The [A279551/A279556 publication review](Papers/research-wip/native-stream-queue/review_a279551_terminal_support_80adcb910_aristotle.md) proves a concrete limit on the newly committed commitment-tree interface: both classes have a unit terminal path at every length, and the increasing inversion sequence supplies an independent direct witness. Bare terminal support therefore gives no nontrivial acceptance predicate. The report's pure-power stretched-exponential refutation passes conditionally on its stated two-sided deficit theorem; that theorem and the numerical campaign are not independently certified here. Exact weighted counts and enriched interfaces remain possible research questions, with no new universal or paid Diophantine bridge established by this bounded review.

The [universal-instantiation gap audit](Papers/research-wip/native-stream-queue/positive7_universal_instantiation_gap_pascal.md) traces the positive7 alphabet back to the missing finite Higman-operation certificate for the explicitly indexed universal commutator set. It identifies the subsequent required finite presentation and two named embedding words, and derives the conditional unpruned count `r=n_H+6m_H+k_H+133`, hence `r>=151` for that particular normalized recipe. Existing U15/229-matrix semigroup data supply a different interface. The note preserves a printed parity mismatch in the primary embedding paper, its `f=(1,0)` counterexample and the explicit generator/image relabelling that resolves the local naming issue. Root and an independent reviewer passed the bounded argument; this is neither a materialized universal alphabet nor an arithmetic lower bound, and the full external embedding proof is not re-certified.

The [complete common-center compiler](Papers/research-wip/native-stream-queue/positive7_common_center_compiler_root.md), [independent all-r review](Papers/research-wip/native-stream-queue/review_positive7_common_center_compiler_aristotle.md), and [complete source audit](Papers/research-wip/native-stream-queue/review_positive7_common_center_compiler_riemann.md) now compose both paid center-sharing schedules into the power-alias grammar. Uniform sharing for `1<=r<=7` and collection for `r>=8` save `max(r-1,2r-8+2eta)` operations; the full totals are `732+70r+gM+gA-A-2B-C` and `739+69r+gM+gA-A-2B-C-2eta`, respectively. The complete `r=1/2/4` examples cost **809/875/1021**, with all **2,705 rows** independently covered. Explicit `semantic_sum(L,W)` lane descriptions preserve the centered positive meanings after their separate arithmetic registers disappear; the full integer polynomial and positive witness tuples are unchanged. The collected branch is proved as general grammar, without a saved complete example. Numerical universal relators, degree and optimality remain open.

The [complete power-alias compiler](Papers/research-wip/native-stream-queue/positive7_power_alias_compiler_root.md), [independent all-r proof review](Papers/research-wip/native-stream-queue/review_positive7_power_alias_compiler_aristotle.md), and [complete source audit](Papers/research-wip/native-stream-queue/review_positive7_power_alias_compiler_riemann.md) compose the paid earlier power/factor aliases into the shared-decoder parent. The full family costs `(223+30r+gM-A-B-C)M+(508+41r+gA-B)A`, with **809/876/1024 operations** for the complete `r=1/2/4` graphs. All **2,709 rows** are covered: 2,693 literal, 16 rebound, seven deleted parent rows and no new arithmetic rows. The whole integer polynomial, positive witnesses and linked fixed recipe are preserved; the corrected gamma addition remains explicit. General seed7/B/C cases have a handwritten grammar proof, distinct from the saved examples. Numerical universal relators, degree, center-sharing composition and optimality remain open.

The [common-center pack proof](Papers/research-wip/native-stream-queue/positive7_common_center_pack_pascal.md) removes the2r separately computed additions A=L+W while preserving their positive semantic lane values. One exact schedule prepares (1+P)W once and adds it in each relator quartet, saving **r-1** operations. A collected schedule inserts W*P12*(Pm+P8)*(Rm-R8) after the four seven-field blocks and before the two six-field pairs, saving **2r-8+2eta**, where eta=1 when binary m=8+2r begins100 and the needed P8,R8 are already paid. The best displayed saving is their maximum; all products/supports/joins are charged and no geometric division is used. This is a local proof with two independent hand challenges, **not a new complete emitted source**. A future composition must rebind actual consumers and distinguish the unchanged semantic forms L+W from deleted executable ports. The valid weaker placements, omitted-center counterexample and gamma-addition correction are retained.

The [closed-lambda f1c0e8d8c addendum](Papers/research-wip/native-stream-queue/review_closed_lambda_f1c0e8d8c_aristotle.md) verifies the explicit sufficiently-large-N window statement and its retained small-N counterexamples. The exact upper-edge margin is (1/r-1/2)log u*+(log4-1)/r-gamma/2+o(1): it diverges forr1 and tends to the stated negative constant forr2, explaining where the older positive-margin bound applies. The tilt proof and six supporting statement/interface spans are byte-identical to the preceding revision, so the separate entropy extension retains its hypotheses. Earlier bounded reviews already used the asymptotic scope. The inventory, Rocq-size and trivial-bound test-range errors still persist. Numerical campaigns, PDF/build and full-article claims were not recertified.

The [complete shared-decoder compiler](Papers/research-wip/native-stream-queue/positive7_shared_decoder_compiler_root.md), with [independent mathematical review](Papers/research-wip/native-stream-queue/review_positive7_shared_decoder_compiler_pascal.md) and [complete source review and correction](Papers/research-wip/native-stream-queue/review_positive7_shared_decoder_compiler_riemann.md), realizes the shared5A decoder and5M5A per relator under an explicit canonical same-V recipe. The complete cost is **(224+30r+gM)M+(509+41r+gA)A =733+71r+gM+gA**, with96+6r positive witnesses,23 comparisons and6+15r linked fixed roles. All2,716 saved rows are covered, giving **812/878/1026** operations forr1/2/4 and preserving the entire polynomial and positive tuples of the matching parent. Every outside row and guard constant recipe remains unchanged. The frozen primary's all-roles-multiply wording is corrected in the companion: gamma occurs in one addition, and5+15r roles occur in multiplications; counts are unaffected. The first auditor's same overstrong assumption and failure are preserved beside a wholly fresh successful audit. Power aliases, numerical universal data, degree and optimality remain separate/open; r0=903/96 and general84 are unchanged.

The [closed-lambda entropy refinement](Papers/research-wip/native-stream-queue/closed_lambda_tilt_entropy_aristotle.md) sharpens the new tilted lower bound by keeping its logarithms: the normalization loss is at most **(1/2)log binom(u+kappa,kappa)**, hence at most (kappa/2)log(e(u+kappa)/kappa). Since kappa/u tends to zero for every alpha=b/u tending to infinity, it proves **log R(b,u)/u tends to1/2 whenever u and b/u tend to infinity and log(b+1)=o(u)**. This closes the report's remaining diverging-alpha question under the retained growth condition, including regimes where alpha-(1/2)log log u tends to minus infinity. The source proposition's weaker bound remains valid and its historical open status is retained. Two independent hand challenges pass; the general bounded-positive-alpha limit, second-order terms and the operational/Diophantine bridge remain open.

The [closed-lambda revision24e36bc20 review](Papers/research-wip/native-stream-queue/review_closed_lambda_24e36bc20_riemann.md) hand-checks the new Proposition18.2: its uniform tilted lower bound and both consequences, including the full saddle window, pass under the stated inherited counting estimates. The ratio-trend correction is integrated, and the earlier unconditional lower-bound and ambiguous residual-reference wording are explicitly retained and repaired. The Report110 count still says18 instead of20, and the claim that neither formal development defines a size still contradicts Rocq's size function. A new numbered counterexample shows that u=4*kappa already makes the lower bound follow from R>=1, despite the evidence paragraph's contrary range description. All36 delivered blobs remain unchanged and139 labels become141. Numerical campaigns/build claims were not replayed; syntax counting still supplies no halting-history or paid Diophantine compiler.

The [paid pack-support alias proof](Papers/research-wip/native-stream-queue/positive7_pack_power_alias_aristotle.md) finds a guaranteed **1M+1A** already computed in every retained geometric extension, with extra aliases depending on fixed binary prefixes of m=8+2r. Within the named support families the exact savings are deltaM=1+A+B+C and deltaA=1+B: A marks prefix101, B marks prefix1110 with at least five bits, and C marks prefix10011. This predicts 810/883/1043 from the repeated-left/shared-scale parent at r=1/2/4; it is **local and prospective**, without a successor emission or adoption into the full ledger. The note proves all integer identities, preserves the valid weaker powers-only observation, records the m=14 length counterexample, and lists every fanout and computed-port obligation, including the C-case native scale dropping to three products. It does not combine the separate decoder savings.

The [shared history-decoder proof](Papers/research-wip/native-stream-queue/positive7_shared_form_decoder_pascal.md) replaces each relator's direct 8M+8A form producers by 5M+5A after one shared 5A decoder, saving **3r M+(3r-5)A =6r-5 operations** for r>=1. The two centered forms are exactly the same integer polynomials under the same linked basis and action recipe. An explicitly proved canonical transposition permits uniform runtime wires; guard constants still use ell=V*C, since sparse coefficient bounds alone fail a recorded local positivity example. The valid earlier six-addition decoder is retained. This is a local proof with independent hand challenges, **not yet a complete emitted source**; the suggested 6+15r fixed-role interface and resulting whole-compiler savings require a separate audit.

The [complete repeated-left and shared-scale compiler](Papers/research-wip/native-stream-queue/positive7_left_scale_compiler_root.md), with [independent all-r proof review](Papers/research-wip/native-stream-queue/review_positive7_left_native_compiler_aristotle.md) and [complete source review](Papers/research-wip/native-stream-queue/review_positive7_left_scale_compiler_riemann.md), replaces both high-left Horner repetition and the remaining native exponent chain. It preserves the full integer polynomial and the same positive witness tuples. For r>=1 the complete cost is **(224+33r+gM)M+(504+44r+gA)A =728+77r+gM+gA**, with 96+6r witnesses, 23 comparisons and 6+18r fixed roles; the unchanged geometric extension defines gM,gA. All 2,743 saved rows are independently covered, giving **813/885/1045** operations for r=1/2/4, versus 888/964/1131 in the parent. All supporting powers remain charged; only two external consumers are rebound. The r=0 fallback remains 903/96, general84 is unchanged, and a numerical universal presentation, source degree and optimality remain open. Frozen predecessors retain their historical scopes.

The [repeated high-left pack proof](Papers/research-wip/native-stream-queue/positive7_left_pack_repetition_pascal.md) and [four-product native-power review](Papers/research-wip/native-stream-queue/review_positive7_shared_native_power_aristotle.md) establish a further exact local reduction, **pending complete composition**. Factoring the actual repeated history/form blocks costs (20+3r)M+(16+2r)A, saving 70+3r operations with every new support power and join paid. Since ell=3m+38, the already paid P^m, P^12 and P^7 then compute the prescribed native scale in four products, saving pc(ell)-5>=2 further multiplications while retaining the shared P^2. The combined predicted full ledger is **(224+33r+gM)M+(504+44r+gA)A**, giving **813/885/1,045** at r=1/2/4 with unchanged witnesses. These are all-integer identities and checked ledgers; no complete source yet carries those totals. Equal left inputs do not identify different selected-output words, and support powers are not free. The audited 888/964/1,131 sources remain the current complete instances until the joint replacement passes its own row and consumer audit.

The [complete repeated-pack compiler](Papers/research-wip/native-stream-queue/positive7_repeated_pack_compiler_root.md), its [independent polynomial/count proof](Papers/research-wip/native-stream-queue/review_positive7_repeated_pack_factor_aristotle.md) and [full source review](Papers/research-wip/native-stream-queue/review_positive7_repeated_pack_compiler_riemann.md) reduce the symbolic positive7 family to **793+80r+pc(62+6r)+gM(8+2r)+gA(8+2r)** operations for r>=1. Repeated right-mask blocks use paid geometric sums; left and output packs share one computed selector polynomial. The support powers, removed private masks and relocated first native square are all accounted for. If d binary extension bits remain after the prepared geometric seed and e are ones, gM=2d+e and gA=d+e; pc is the usual binary power cost. All **2,983 saved rows** are independently covered, giving **888/964/1,131 operations** at r=1/2/4 with the same **102/108/120 positive witnesses**. All three packed polynomials and the entire final polynomial agree at identical supplied tuples over the integers. The guard, native comparisons, actual fixed recipe and witness domains stay unchanged. The r=0 fallback remains 903/96, while numerical universal data, source degree and further left-pack sharing remain open. General84 is unchanged; both new metadata programs ran once and are frozen, with no arithmetic source evaluation.

The [equal-diagonal quotient-consumer theorem](Papers/research-wip/native-stream-queue/positive7_equal_diagonal_consumer_sharing_pascal.md) improves the fully appended local action to **10M+9A** for every noncentral P with equal diagonal entries, and to **9M+9A** when either reduced off-diagonal entry is a unit. A primitive left invariant makes the first and third output rows proportional through a fixed integral row; all three accumulator updates remain paid. In particular the previous pivot-obstruction family admits an 18-operation append despite its basis-change obstructions. The proof retains a concrete counterexample to dropping the positive-side conversion in an independent-basis change, and refutes any 20-operation lower-bound inference that the earlier note expressly excluded. Root's full handwritten challenge passes. These are local subclass savings: actual universal-list occurrences and a complete source using them remain open, so the generic compiler ledger is unchanged.

The [closed-lambda publication integration review](Papers/research-wip/native-stream-queue/review_batch103_lambda_publication_integration_riemann.md) and [bounded ratio-lemma review](Papers/research-wip/native-stream-queue/review_closed_lambda_ratio_b432720bf_aristotle.md) audit the new write at b432720bf. All 36 retained archive members match immutable placement/publication bytes, and the canonical closed-alpha-class to Term 0 syntax correspondence passes. All four assertions of new Remark 18.1 pass under the displayed counting lemmas, with the global analytic audit explicitly conditional. Three publication errors are retained with evidence: Report 110 contributes 20 files rather than 18; the cited Rocq file already defines the s=1 size function; and the printed full-ratio samples first increase despite the decreasing-sequence description. A reviewer draft's 1,440-line extent is separately corrected to 1,434. No source was silently edited, no scientific code or finite table was replayed, and syntax/counting still leaves the operational and paid Diophantine bridge open.

The [quotient pivot and companion obstruction](Papers/research-wip/native-stream-queue/positive7_quotient_pivot_obstruction_pascal.md), with an [independent proof review](Papers/research-wip/native-stream-queue/review_positive7_quotient_pivot_obstruction_aristotle.md), gives an explicit inherited quotient family that has **no unit entry in any common integral basis**, **no unimodular cyclic companion basis**, and **no rational triangularization**, even at arbitrarily prescribed principal congruence levels. A positive raw-coordinate example shows why the rational companion conversion requires a noninteger coordinate at the established local action cut. The valid equal-diagonal three-product rule changes the pair append from 10M+10A to 9M+11A, a total-cost tie. These are scoped counterexamples to specific shortcuts, with the failed claims retained; they do not establish an arithmetic-circuit lower bound or occurrence in the actual universal relator list. Broader integer circuits, fully charged independent input/output transformations and shared consumers remain open. The complete compiler bound is unchanged; the review uses handwritten algebra and byte metadata only.

The [complete integral quotient-pair compiler](Papers/research-wip/native-stream-queue/positive7_quotient_pair_compose_root.md), with its [local action proof](Papers/research-wip/native-stream-queue/positive7_relator_quotient_pair_action_pascal.md), [independent mathematical review](Papers/research-wip/native-stream-queue/review_positive7_relator_quotient_pair_action_aristotle.md) and [complete source review](Papers/research-wip/native-stream-queue/review_positive7_quotient_pair_compose_riemann.md), reduces the symbolic family to **898+92r+powcost(62+6r)** operations for r>=1, keeping **96+6r positive witnesses**. A primitive integral quotient section gives E_minus=-E_plus*T; the paired append becomes E_plus*(t_plus-T*t_minus), costing10M10A instead of12M12A. All3,362 saved rows for r=1,2,4 are independently covered, including the entire unchanged prefix, the new26r-row cut and every rebound suffix consumer. This exact all-integer identity preserves the whole guarded-parent polynomial and the same supplied positive tuple when fixed roles follow the actual-relator recipe. Native geometry, guard, comparisons, finalizer, exponent and witness domains remain identical. The valid13M11A two-sided-plane tie is retained; rank or determinant alone is not credited with a saving. r=0 still uses903 operations, the actual universal presentation and degree remain open, and general84 is unchanged. The new composer and independent validator ran once for metadata only; no frozen code or arithmetic source array was evaluated.

The [complete guarded two-form positive7 compiler](Papers/research-wip/native-stream-queue/positive7_guarded_two_form_compiler_root.md), with [independent proof/ledger review](Papers/research-wip/native-stream-queue/review_positive7_guarded_two_form_compiler_aristotle.md) and [complete literal-source review](Papers/research-wip/native-stream-queue/review_positive7_guarded_two_form_compiler_riemann.md), now costs **898+96r+powcost(62+6r)** operations and **96+6r positive witnesses** for r>=1, where powcost(t)=floor(log2 t)+popcount(t)-1. All3,390 saved rows for r=1,2,4 pass independent record, consumer, topology and liveness audit. The guard Cg*(DJ-S)=Ztot+g first proves the native input domain at full zeros; both its comparison and finalizer residual are explicitly rebound. All64 native rows,15 native comparisons,21 auxiliaries,198 paired rows and seven recurrences remain paid. The simultaneous state/form proof supplies ordinary-input projection with changed witnesses. The r=0 fallback remains903; numerical universal relators and source degree remain open, and general84 is unchanged. Individual-form negativity is distinguished from whole-pack negativity in the retained shear clarification. Pascal's separate quotient-pair action proposal receives no saving in this source. Only original one-time metadata construction/audit ran; no frozen code or arithmetic array was evaluated.

The [guarded two-form relator selection proof](Papers/research-wip/native-stream-queue/positive7_guarded_two_form_selection_pascal.md), with [independent mathematical review](Papers/research-wip/native-stream-queue/review_positive7_guarded_two_form_selection_riemann.md), resolves the prior affine-centering question for an exact finite relation: one common lambda*D*J offset and the guard Cg*(DJ-S)=Ztot+g allow two selected forms per signed relator. The guard proves native-domain positivity at every full zero; simultaneous state/form induction and positive completion preserve ordinary-input projection. The paid local cost is22M24A per relator plus shared4M2A, with96+6r positive witnesses and62+6r native lanes. Relative to the complete three-form cuts, the non-power difference is(3-8r)M-8rA, with the changed binary-chain cost accounted separately. A retained off-guard shear example proves that unconditional individual-form positivity no longer holds; only the guarded native theorem is used. The [root domain clarification](Papers/research-wip/native-stream-queue/positive7_guarded_form_domain_clarification_root.md) retains a draft wording correction: the negative form in that example still belongs to a positive whole left pack. The former28M24A schedule remains a valid unshared alternative. **Next required task:** emit and independently audit the complete guarded source, all new comparison endpoints, roles, consumers, native bindings and finalizer. No complete-source reduction is assigned by this local proof; the current audited complete family remains895+112r+lambda(62+8r), and the general84 result is unchanged. Proof/byte metadata only; no scientific program or array evaluation.

The [corrected lacunary/morphic interface scope review](Papers/research-wip/native-stream-queue/review_lacunary_morphic_interfaces_v2_aristotle.md) identifies two additional incoming arithmetic leads: uniform digit-sum divisibility with fixed-iterate Cartier automata, and exact positive low-rank compression of morphic prefix histograms. Their authors' fixed-parameter and chronology-loss limitations are retained; neither lead supplies a verified universal computational substrate, native coefficient identity or paid compiler saving here. All 45 archive-member byte identities and 15 actual read spans are pinned, while full theorem audits remain separate. Review remark 3 preserves root's correction of the first frozen review's omitted supported-N>1 hypothesis in the period formula (N=1 would require log(0)); the manuscript itself had the correct hypothesis. The superseded review pair remains unchanged. No supplied code, scientific array or build was executed.

The [complete three-form positive7 compiler](Papers/research-wip/native-stream-queue/positive7_three_form_compiler_root.md), with its [local projection proof](Papers/research-wip/native-stream-queue/positive7_three_form_relator_selection_pascal.md), [independent proof/ledger review](Papers/research-wip/native-stream-queue/review_positive7_three_form_selection_aristotle.md) and [complete literal-source review](Papers/research-wip/native-stream-queue/review_positive7_three_form_compiler_riemann.md), reduces the symbolic family to **895+112r+lambda(62+8r)** operations and **96+8r positive witnesses** for r>=1. Here lambda(t)=floor(log2 t)+popcount(t)-1. Three selected forms per signed relator replace four raw coordinates, with a paid weighted guard and simultaneous state/form carry proof. All 3,496 saved rows for r=1,2,4 pass the independent structural audit; the all-r ledger comes from the explicit grammar. Ordinary-input projection is preserved through changed witnesses and packs. The old r=0 source remains at 903 operations by choice: the frozen primary's claim that shared S4 would be unused there is corrected in both reviews, since S4 feeds S even at r=0. Unconditional AND-linearity and the old selected-mass bound are refuted by retained local examples; the two-homogeneous-form obstruction is limited to fixed linear reconstruction, leaving guarded affine centering open. No numerical universal relator list, new general84 bound or source-degree claim is supplied. Frozen code and arrays were not evaluated; the new emitter and independent checker performed one-time metadata-only construction/audit before freezing.

The [closed-lambda Reports 109–110 substrate review](Papers/research-wip/native-stream-queue/review_batch103_closed_lambda_substrate_riemann.md) checks the original counting/binding-model scope against the local scoped lambda reduction interface. These reports supply syntax enumeration, logarithmic count asymptotics and binding geometry; the reviewed scope supplies no operational-to-Diophantine compiler or arithmetic saving. A numbered same-size normal/looping-term example records why syntax counts do not certify termination, without attributing that inference to the authors. The syntax/substitution/history/universality bridge and full analytic proof audit remain separate questions. Exact read spans and original archive/member provenance are pinned in the companion metadata and `review_batch103_closed_lambda_substrate_archive_receipt_root.json`; root authenticated both immutable Git archive blobs and all four extracted text members. No supplied checker, Lean build or scientific array was executed.

The [relator-normal gcd obstruction](Papers/research-wip/native-stream-queue/positive7_relator_normal_gcd_obstruction_aristotle.md), with [independent review](Papers/research-wip/native-stream-queue/review_positive7_relator_normal_gcd_riemann.md), closes the permutation-only g=1 shortcut left open at the plane packet's freeze. The explicit determinant-one matrix **[[1651,1575],[630,601]]** has unique primitive common left normal **(6,10,-15)**, whose pairwise gcds are **2,3,5**. Thus every coordinate permutation leaves g>1, and deleting g*B with the same nonzero coefficient form changes the local polynomial. The proof also transfers uniqueness to the actual eight-column decoded difference using C's unimodular submatrix. It excludes neither other integral factorizations nor coefficient absorption, and does not claim this matrix occurs in the unmaterialized universal relator list. The complete **894+122r+lambda(62+10r)** compiler count is unchanged. All calculations are handwritten; metadata checks only authenticate frozen proof bytes and dependencies.

The [complete relator-plane positive7 compiler](Papers/research-wip/native-stream-queue/positive7_relator_plane_compose_root.md), with [local integer-factorization proof](Papers/research-wip/native-stream-queue/positive7_relator_plane_action_pascal.md), [independent local review](Papers/research-wip/native-stream-queue/review_positive7_relator_plane_action_aristotle.md) and [complete-source review](Papers/research-wip/native-stream-queue/review_positive7_relator_plane_compose_riemann.md), saves **3r multiplications and 5r additions** by replacing each uniform relator/inverse append with **21M+19A**. The full polynomial costs **894+122r+lambda(62+10r)**, with the same **23 comparisons** and **96+10r positive witnesses**. All **3317 rows** in three complete source graphs are reviewed, including nonidentity output permutations and all accumulator chains. The final polynomial and positive witness tuples are preserved under the same actual-relator coefficient recipe; old and new coefficient roles cannot be assigned independently. All gcd, Bezout and exact division work prepares fixed integer numerals. The reports retain the correction from the incomplete18M+25A append count to18M+28A. The universal presentation remains unmaterialized, so the complete general84 bound is unchanged. A permutation-only g=1 shortcut, smaller selection interfaces, other charts and degree remain separate research questions at this packet's freeze. The original metadata-only emitter is frozen and must not be replayed.

The [complete inverse-pair positive7 source](Papers/research-wip/native-stream-queue/positive7_inverse_pair_compose_root.md) integrates [Pascal's exact paired-action factorization](Papers/research-wip/native-stream-queue/positive7_inverse_pair_action_pascal.md), checked in the [independent local review](Papers/research-wip/native-stream-queue/review_positive7_inverse_pair_action_aristotle.md) and [complete-source review](Papers/research-wip/native-stream-queue/review_positive7_inverse_pair_compose_riemann.md). It removes **144 multiplications** with no additional additions, lowering the full polynomial to **894+130r+lambda(62+10r)** operations while retaining **23 comparisons** and **96+10r positive witnesses**. All **3357 rows** in three saved complete graphs are reviewed. Unlike the earlier dense-to-sparse change, this exact six-output substitution preserves the full final polynomial and the same supplied positive witness tuples. The formal r=0 source costs **903**, compared with **1047** for its sparse parent and **1382** for column6; r=0 is not a universal instance. The reports retain the valid earlier 136-saving candidate, the counterexample to treating signed factorization as a lifted-word expansion, and the uniform-support correction. Numerical universal relator data, further sharing, alternative charts and degree remain open; the complete general84 numerical bound is unchanged. Both original metadata-only emitters are frozen and must not be replayed.

The [complete sparse positive7 compiler](Papers/research-wip/native-stream-queue/positive7_complete_sparse_compiler_root.md), with [independent positive-projection and stage proof](Papers/research-wip/native-stream-queue/positive7_sparse_outer_schedule_aristotle.md) and [whole-source review](Papers/research-wip/native-stream-queue/review_positive7_complete_sparse_compiler_riemann.md), integrates the paid selected action into one complete polynomial source. For a fixed presentation with r relators it has **1038+130r+lambda(62+10r)** operations, **23 comparisons** and **96+10r positive witnesses**, where lambda(t)=floor(log2 t)+popcount(t)-1. Its three frozen complete source examples have **3789 rows**; the formal r=0 shape costs **1047**, versus **1382** for the preceding dense-column6 shape. The proof uses virtual omitted selections and **Ztot<=S**, retaining the explicit counterexample to dense equality and distinguishing ordinary-input projection from preservation of the same witness tuple. The separate review corrects the frozen proof's support wording: retained relator ports contain every nonzero coefficient but may also contain zeros, as an identity relator demonstrates. The universal relator list is still unmaterialized, so these are compiler-family counts and the complete general84 numerical bound is unchanged. Pascal's further paired-generator sharing remains a credited question pending its own proof and emitted-source audit. Saved arrays were processed only as inert metadata; the original emitter is frozen and must not be replayed.

The [paid sparse positive7 action](Papers/research-wip/native-stream-queue/positive7_paid_sparse_action_pascal.md), with [root proof and coefficient review](Papers/research-wip/native-stream-queue/review_positive7_paid_sparse_action_root.md) and [independent projection/count review](Papers/research-wip/native-stream-queue/review_positive7_paid_sparse_action_riemann.md), turns the four-port relator restriction into an explicit local schedule: **373+48r operations**, or **375+48r** including all seven recurrence products by B. The latter saves five multiplications by computing the scaled outputs directly. All 48 paired coefficient rows matched an independent fresh scalar derivation before freeze. Sparse selected mass satisfies Ztot<=S and may be strictly smaller; its corrected positive-slack proof is retained. A complete sparse source and numerical universal relator data remain open; the emitted dense/common-column family and general84 bound are unchanged.

The [emitted positive7 history compiler](Papers/research-wip/native-stream-queue/positive7_complete_dense_compiler_root.md), with [independent stage proof](Papers/research-wip/native-stream-queue/positive7_outer_schedule_aristotle.md), [complete graph review](Papers/research-wip/native-stream-queue/review_positive7_complete_compiler_riemann.md) and [native binding audit](Papers/research-wip/native-stream-queue/native_positive_scale_binding_audit_riemann.md), pays the preceding one-AND relation in full. For an alphabet of m positive letters, its constant-column version costs **(67m+54+lambda)M+(82m+61)A**, with **23 comparisons and 8m+36 positive witnesses**, where lambda is the binary-chain length for the fixed exponent 8m+2. One combined polynomial adds 23M+45A. Reconstructing the seventh action row from certified total mass saves **14m-8 operations** against the emitted dense-seven-row version. This is complete positive-zero equivalence, not an off-equation polynomial identity. The universal alphabet size remains unmaterialized; no numerical improvement over general84 is claimed.

The [one-AND positive history relation](Papers/research-wip/native-stream-queue/nonnegative_aggregate_dyadic_geometry_aristotle.md), with [independent review](Papers/research-wip/native-stream-queue/review_nonnegative_aggregate_dyadic_geometry_riemann.md), closes the preceding geometry and selection assumptions as one explicit finite positive-integer relation. For m fixed positive seven-coordinate letters, **8m+2 packed lanes and 8m+37 positive witnesses** recover an arbitrary nonempty duration, Boolean selectors, exact selected products and aggregate history ranges through one complete prescribed native AND component. Its full projection preserves the positive7 ordinary-input language; no separate duration-linked height component is needed in this construction. The universal alphabet remains numerically unmaterialized, and a full arithmetic source and gate count remain open; the general 84-operation bound is unchanged.

The [positive7 selected-action structure](Papers/research-wip/native-stream-queue/positive7_selected_action_structure_pascal.md), with [root review](Papers/research-wip/native-stream-queue/review_positive7_selected_action_root.md), reduces sufficient selected-source interfaces on the inherited raw alphabet from **56+14r to 52+8r**, where r is the unmaterialized presentation's relator count. Each relator letter needs only four positive history coordinates; the shared baseline and full seven-coordinate correction are proved explicitly. Rank alone yields no gate saving, and the shared output offset cannot be discarded. This is a concrete input-support reduction for a future paid action source, not a numerical universal arithmetic improvement.

The [aggregate range history theorem](Papers/research-wip/native-stream-queue/nonnegative_aggregate_range_history_aristotle.md), with [independent review](Papers/research-wip/native-stream-queue/review_nonnegative_aggregate_range_history_riemann.md), replaces seven state-range lanes by one for a nonnegative seven-coordinate matrix alphabet. A paid initial-mass bound and fixed dyadic radix margin let the recurrence recover each state before the aggregate mask sharpens its total, eliminating the separate duration-dependent height hypothesis. Explicit local range schedules improve **23 to 8 operations**; this is not a whole-source saving. A signed carry counterexample and the corrected zero-column-bound inequality remain numbered remarks. The positive7 application keeps its three-operation loader; native geometry, selection and full compiler costs remain open.

The [batch102 computational relevance triage](Papers/research-wip/native-stream-queue/triage_batch102_6ab1f1979_pascal.md) reviews thirteen recently placed reports through all primary guides and abstracts plus eight model interfaces (34 spans, 1,296 lines), with pinned parent archives and all 818 outer members. The inspected automata recognize finite languages; the other models supply finite counting recurrences and asymptotic procedures. No new universal substrate or paid integer Diophantine compiler was identified in that scope. Sorted-capacity enumeration remains only a weak lead: its count-preserving compaction does not preserve literal histories. This is bounded relevance triage, not certification of analytic proofs, external normalization claims, or placed postimages; the arithmetic frontier is unchanged.

The [weighted positive seven-coordinate lift](Papers/research-wip/native-stream-queue/positive_matrix_weighted_mass7_aristotle.md), with [independent review](Papers/research-wip/native-stream-queue/review_positive_matrix_weighted_mass7_riemann.md), reduces this matrix substrate's input loader to **three operations (2M+1A)** and seven strictly positive coordinates. One fixed positive integer alphabet preserves the inherited ordinary-input language by equality of terminal coordinates 1 and 7; every letter has common dyadic column sum C and a common positive weighted eigenvector. This is a substrate improvement, not a new complete Diophantine compiler. Numbered remarks retain unequal unweighted row sums, convergence without finite equality, an all-size carry counterexample to the scalar packed-mass shortcut, and the need to choose one normalization across the whole alphabet. Duration, height, selection and complete arithmetic costs remain open; the general 84-operation bound is unchanged.

The [U9 quotient-shear boundary](Papers/research-wip/native-stream-queue/neary_woods_quotient_shear_boundary_riemann.md), with [independent proof and source review](Papers/research-wip/native-stream-queue/review_neary_woods_quotient_shear_root.md), blocks one proposed241-operation positive-coordinate correspondence. Every positive parent zero at ordinary x=1 has recoder quotient_hat=1, whereas the suggested unshifted positive witness restores quotient_hat>=2. A separate b=1 boundary restores a zero old slack. These facts refute the proposed positive inverse; substituted zeros outside the parent domain remain unclassified. The accepted complete U9 bound stays242, and other reductions remain open.

The [joint three-adic parity and full125 order](Papers/research-wip/native-stream-queue/direct_X_three_adic_joint_order_pascal.md), with [independent proof and fresh modular review](Papers/research-wip/native-stream-queue/review_direct_X_joint_order_root.md), extends the exclusion of q=2^d*3^k,R=2*3^e-3 to every authentic **d=5^n with2<=n<=34**. The full order of3 modulo2^125-1 replaces the earlier partial-factor certificate. Independently, a Jacobi-character proof forces **k even, e odd and e-3k odd** for every odd d>=3 satisfying the repunit/index interface. The retained n35 example passes only partial necessary tests; the remaining odd-offset family and complete direct-X83 question remain open.

The [shared nine-operation positive-matrix input](Papers/research-wip/native-stream-queue/positive_matrix_shared_loader9_aristotle.md), with [independent full proof and source review](Papers/research-wip/native-stream-queue/review_positive_matrix_shared_loader9_riemann.md), improves the14-operation loader to **9**, with explicit **5M+4A** and **4M+5A** schedules. A fixed rational coordinate change and denominator-cleared integer alphabet make three input coordinates share one computed value. The signed action acquires a nonzero duration scale, while every word retains exactly the same zero test; the positive8 lift still accepts by equality of coordinates1 and8. All valid ordinary inputs remain positive. Unbounded-word certification is still unpaid, and the complete universal84 bound is unchanged.

The [batch101 relevance triage](Papers/research-wip/native-stream-queue/triage_batch101_f7c612c72_pascal.md) reads30 declared spans across13 newly placed report archives and identifies no new universal computational substrate or paid integer Diophantine compiler in that scope. Fixed-height event sums and rational diagonals are a possible representation lead, but their summation-coordinate bounds do not supply arithmetic-operation counts or universal input semantics. Archive/member/read-span bindings are authenticated; complete mathematical proofs and the full placement are not certified.

The [strictly positive matrix equality transfer](Papers/research-wip/native-stream-queue/positive_matrix_single_equality_transfer_aristotle.md), with [independent full proof and loader review](Papers/research-wip/native-stream-queue/review_positive_matrix_single_equality_riemann.md), realizes the inherited universal signed-matrix action using a fixed strictly positive **8-dimensional** integer alphabet with a common row sum and one terminal equality between coordinates1 and8. The exact difference decoder adds only one coordinate; the positive ordinary-input loader costs **14=5M+9A**. Normalized trajectories contract uniformly, but a retained explicit example shows why approximate agreement does not decide exact acceptance. The unbounded-word certificate remains unpaid, so this is a substrate result and does not improve the universal84 bound.

The [full99 rational-ordinate boundary](Papers/research-wip/native-stream-queue/complete84_full_ordinate_rational_boundary_root.md), with [independent proof and source-binding review](Papers/research-wip/native-stream-queue/review_complete84_full_ordinate_rational_riemann.md), rules out every fixed finite family of rational reconstructions of the auxiliary ordinate from all99 existing ordinate-independent values as a way to preserve an unbounded ordinary-input language. This includes the auxiliary quotient and its five computed descendants. The explicit bound comes from a nonzero integer root polynomial and the inherited quotient growth; literal substitutions require a nonzero denominator and integral output. Changing the auxiliary equation or eliminating several coordinates together remains open; the complete84 count is unchanged.

The [three-adic order certificates](Papers/research-wip/native-stream-queue/direct_X_three_adic_order_range_pascal.md), with [independent proof and fresh certificate review](Papers/research-wip/native-stream-queue/review_direct_X_three_adic_order_range_root.md), exclude q=B*3^k,R=2*3^e-3 for every authentic exponent **d=5^n with2<=n<=16**. Two exact modular orders force a divisor of k larger than the previously proved necessary size bound. The moduli need no primality assumption, and large compiler values are not materialized. An explicit n17 partial-test example retains the limit of these certificates; larger exponents, other canonical families and full direct-X83 remain open.

The [shared-repunit U9 compiler242](Papers/research-wip/native-stream-queue/neary_woods_shared_repunit242_riemann.md), with [independent full review](Papers/research-wip/native-stream-queue/review_neary_woods_shared_repunit242_aristotle.md), lowers the complete construction to **242=129M+113A**, with43 positive witnesses and degree at most936. Sharing J(P+1) between the range and controller masks removes one addition. Both mask exits and both complete polynomials are identical to243 over every commutative ring on unchanged supplied coordinates; no new native premise or witness substitution is used. The separate universal84 bound is unchanged.

The [varying-offset three-adic bound](Papers/research-wip/native-stream-queue/direct_X_varying_three_adic_offset_bound_pascal.md), with [independent full proof review](Papers/research-wip/native-stream-queue/review_direct_X_varying_offset_riemann.md), proves **3^k<=3B^3(B-1)** for q=B*3^k and R=2*3^e-3 under the literal repunit divisor and authentic numerical index window. This leaves finitely many exponent pairs even when e-3k varies. With the additional authentic no-wrap input theorem, any full zero in this precise family has ordinary input **1 or2**. Finite candidates are not ruled out; other canonical scales and wrapped cases remain open, and no universal operation bound changes.

The [shared-size U9 compiler243](Papers/research-wip/native-stream-queue/neary_woods_shared_size243_riemann.md), with [independent complete review](Papers/research-wip/native-stream-queue/review_neary_woods_shared_size243_aristotle.md), reaches **243=129M+114A**, with43 positive witnesses and degree at most936. Reusing the existing lower-transport sum in the global size removes one addition. Both complete sources compute exactly the same polynomial as244 on identical supplied coordinates; all positive domains and inherited carry obligations remain unchanged. The separate universal84 bound is unchanged.

The [repunit-divisor obstruction](Papers/research-wip/native-stream-queue/direct_X_fixed_offset_repunit_divisor_root.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_direct_X_fixed_offset_repunit_divisor_pascal.md), proves that the literal packed index is divisible by J. Any fixed relation D*R=P(q) therefore requires J to divide P(1), without canceling D. A nonzero P(1) gives an explicit finite cutoff. Every fixed integer offset e-3k in q=B*3^k, R=2*3^e-3 has a nonzero cleared remainder; the authentic radix-compatible progression is excluded directly by this divisor, before any marker or C bound. The P(1)=0 exception is retained with an integer counterexample. The full direct-X83 question remains open.

The [two-positive-group U9 compiler244](Papers/research-wip/native-stream-queue/neary_woods_positive_groups244_tesla.md), with [independent full proof and source review](Papers/research-wip/native-stream-queue/review_neary_woods_positive_groups244_aristotle.md), reduces the complete host to **244=129M+115A**, retaining43 positive witnesses and degree at most936. Supplying the second selector group and paying its selector into the global size saves one net addition. A nested-carry proof recovers both unaffected controller lanes before restoring the parent positive domain. Both complete program interfaces preserve all positive zeros under explicit inverse maps; the separate universal84 bound is unchanged.

The [radix-compatible canonical family](Papers/research-wip/native-stream-queue/direct_X_radix_compatible_three_adic_pascal.md), with [root proof challenge](Papers/research-wip/native-stream-queue/review_direct_X_radix_compatible_root.md), satisfies the literal fixed-radix repunit, exact cubic divisibility and both numerical outer bounds for infinitely many nondyadic scales q=B*3^k. The exact packed index nevertheless forces a marker too large for the pre-input bound C>=0, excluding every member. A broader marker congruence gives a finite cutoff for every fixed nonnegative offset e-3k. The draft endpoint identity is corrected in a retained numbered remark; the full direct-X83 obligation and separate universal84 bound remain unchanged.

The [positive-group U9 compiler245](Papers/research-wip/native-stream-queue/neary_woods_positive_group245_tesla.md), with [independent proof and full source review](Papers/research-wip/native-stream-queue/review_neary_woods_positive_group245_aristotle.md), reduces the complete universal host to **245=129M+116A**, retaining43 positive witnesses and degree at most936. Supplying one selector group removes two rows; a paid selector bound and reuse of J in the upper transport give a net two-addition saving from247. A new carry proof recovers the unaffected last controller lane before restoring the missing selector positivity. Both ordinary-input program interfaces and unbounded history remain paid, and the maps preserve complete positive zeros. The separate universal84 bound is unchanged.

The [forced-first-production U9 compiler247](Papers/research-wip/native-stream-queue/neary_woods_positive_first_production247_tesla.md), with [mathematical](Papers/research-wip/native-stream-queue/review_neary_woods_positive_first_production247_math_root.md) and [complete source](Papers/research-wip/native-stream-queue/review_neary_woods_positive_first_production247_pascal.md) reviews, lowers the complete universal host to **247=129M+118A**, with43 positive witnesses and degree at most936. The actual loaded word begins cb, forcing first tiles P_c,D_b; the positive P_c selector and selected lower word eliminate one shared packing addition. Independent signed pretyping proves the inverse slack is at least30 before parent soundness is used. Both ordinary-input interfaces and unbounded time remain paid; the separate universal84 bound is unchanged.

The [nonnegative polynomial reachability boundary](Papers/research-wip/native-stream-queue/nonnegative_threshold_reachability_boundary_aristotle.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_nonnegative_threshold_reachability_root.md), gives an exact finite quotient for finite-control nonnegative integer polynomial updates with fixed threshold and congruence guards. The map n to (min(n,K), n mod M) has K+M states per coordinate and preserves every reachable edge sequence from the actual input. Acceptance is decidable even when the finite instance data depend computably on that input. This rules out the proposed universal compiler using only those features; signed Markov coordinates, variable equality, division and unbounded existential initialization lie outside the theorem. The separate universal84 bound is unchanged.

The [exact three-adic canonical family](Papers/research-wip/native-stream-queue/direct_X_canonical_three_adic_family_pascal.md), with [independent valuation review and the root radix obstruction](Papers/research-wip/native-stream-queue/review_direct_X_canonical_three_adic_family_root.md), proves v3(Y_R)=e-1 at R=2*3^e-3. For every even k>=2, q=2*3^k and R=2*3^(3k+2)-3 satisfy the full scalar cubic divisibility q^3|Y_R and the strengthened outer size window, although q does not divide2^R. This entire family is nevertheless excluded from every inherited original compiler: its mandatory25|d makes the repunit equation demand incompatible exponent classes modulo31 and601. Other canonical radix families remain open; the universal84 bound is unchanged.

The [positive upper-history U9 compiler248](Papers/research-wip/native-stream-queue/neary_woods_positive_upper248_tesla.md), with independent [mathematical](Papers/research-wip/native-stream-queue/review_neary_woods_positive_upper248_math_root.md) and [source](Papers/research-wip/native-stream-queue/review_neary_woods_positive_upper248_source_aristotle.md) reviews, reduces the complete universal host to **248=129M+119A**, **43 positive witnesses**, and degree at most936. Every nonempty matching tag word uses a b-upper tile, so its selected upper history is positive. Supplying it directly saves one shared-pack subtraction. The explicit two-witness shift is a bijection at positive zeros: independent native typing first proves the new global slack is at least30. Both ordinary-input program interfaces and unbounded history remain paid; the separate universal84 frontier is unchanged.

The [canonical Lucas obstruction](Papers/research-wip/native-stream-queue/direct_X_short_period_lucas_obstruction_pascal.md), with its [required scope correction](Papers/research-wip/native-stream-queue/direct_X_short_period_lucas_obstruction_v2_pascal.md) and [independent review](Papers/research-wip/native-stream-queue/review_direct_X_short_period_lucas_aristotle.md), gives an exact base-prime test for R=2h*p^e−2j+1: p divides Y_R exactly when it divides a fixed positive integer N(h,j). The proposed short-period radix is coprime to33, excluding both R=2p^e−3 and R=4p^e−1 at each odd prime divisor. Arbitrarily many central-binomial carries do not repair these canonical families. The finite set constrains the designated base prime only; the retained R=7 counterexample refutes the original broader wording. Unbounded quotient h, the authentic outer constraints and full q^3 divisibility remain open.

The [scaled-strong binary orbit127](Papers/research-wip/native-stream-queue/residue_affine_scaled_strong127_aristotle.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_residue_affine_scaled_strong127_root.md), lowers the complete fixed shortcut-Collatz finite-orbit polynomial to **127=60M+67A**, with the same **21 positive witnesses** and degree at most668. Its whole output equals the128 parent times a discriminant that is positive before every equation, preserving all supplied positive zero tuples. The zero-step option costs129 with degree at most669;128/586 remains the lower-degree alternative. No Collatz termination or universality is asserted, and the separate universal84 bound is unchanged.

The [scaled-strong U9 compiler249](Papers/research-wip/native-stream-queue/neary_woods_scaled_strong249_degree_correction_tesla.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_neary_woods_scaled_strong249_aristotle.md), reduces the complete hierarchical host to **249=129M+120A** with unchanged **43 positive witnesses** and identical full positive zero tuples. Geometry-only scaling has corrected degree **at most936**; joint-only and both-core variants also cost249, with bounds1038 and1048. The [frozen original proof and six-source receipt](Papers/research-wip/native-stream-queue/neary_woods_scaled_strong249_tesla.md) are preserved; the separate correction refutes the geometry degree undercount and supersedes its unsupported934/1046 bounds. Cancellation uses discriminant positivity proved before any equations. **The separate universal84 frontier is unchanged.**

The [same-field auxiliary reuse](Papers/research-wip/native-stream-queue/complete84_same_field_auxiliary_root.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_complete84_same_field_auxiliary_pascal.md), has an **empty positive zero set**. Its exact two-row change retains84=47M+37A and18 witnesses, but the normalized strong rank and the new auxiliary Pell equation force c|R against0<R<c. The reviewer extends the contradiction to arbitrary positive numeral ports. This rejects the specified coefficient substitution without using the old auxiliary-index theorem; it is no general auxiliary gate lower bound. **Universal84 is unchanged.**

The [direct-X wrap lattice](Papers/research-wip/native-stream-queue/complete83_direct_X_wrap_lattice_pascal.md), [reviewed independently](Papers/research-wip/native-stream-queue/review_complete83_direct_X_wrap_lattice_root.md), strengthens every authentic wrapped zero to **7vXs<q** and leaves at most one index/sign pair for each fixed(q,X,s,v). The [canonical resonance repair](Papers/research-wip/native-stream-queue/direct_X_canonical_resonance_repair_aristotle.md), [independently reviewed](Papers/research-wip/native-stream-queue/review_direct_X_canonical_resonance_repair_tesla.md), excludes the old field choices and uniquely forces F=(K+W)(Z+W) within its stated nonnegative resonant field class, with W^2<q and an exact congruence/slack criterion. First-norm congruences alone still admit every wrap, and the repair supplies no canonical cubic-scale completion. **Direct-X83 remains open; universal84 is unchanged.**

The [hierarchical U9 history250](Papers/research-wip/native-stream-queue/neary_woods_hierarchical_history250_tesla.md), with [independent review](Papers/research-wip/native-stream-queue/review_neary_woods_hierarchical_history250_pascal.md), extends selector complementation to the actual universal binary-tag compiler. It replaces four flat controller lanes by a three-lane tree, reuses the paid physical selector pack and signed repunit product, and deletes an unused scale power. Both current253 interfaces become250=130M+120A with43 positive witnesses and degree at most926 (previously982). The ordinary-input loader, fixed program recipes, exact physical counter and unbounded chronology remain paid. The same31 nonjoint witnesses and all input/program coordinates can be retained; twelve private native witnesses may be rebuilt. Numbered counterexamples preserve the signed-mask and naive flat-deletion boundaries. This improves the alternative U9 construction; the separate universal84 frontier remains unchanged.

The [direct-X83 wrap isolation](Papers/research-wip/native-stream-queue/complete83_direct_X_wrap_isolation_pascal.md), with [root review](Papers/research-wip/native-stream-queue/review_complete83_direct_X_wrap_isolation_root.md), proves R=3 modulo4, excludes square X on authentic compiler slices, and confines each possible first-index wrap to an explicit interval of width less than one after fixing q,X,s,v and its sign. Fresh rational logarithm bounds exclude the entire arithmetic superset for even16<=q<=64; the all-q question remains open. The [authentic outer restrictions](Papers/research-wip/native-stream-queue/direct_X_authentic_outer_root.md), with [independent review](Papers/research-wip/native-stream-queue/review_direct_X_authentic_outer_aristotle.md), prove q even and J,Z odd, classify the input index as u or A*u<=R, and restore W=2^u<q on the no-wrap branch. A retained q=54,R=1223 kernel counterexample shows evenness alone still does not recover q|X. It is not a full compiler zero. No source or universal-operation bound changes: exclude all wraps and even nondyadic no-wrap scales to complete this83 proposal.

The [input-root82 chart](Papers/research-wip/native-stream-queue/complete82_input_root_chart_aristotle.md), with [independent root review](Papers/research-wip/native-stream-queue/review_complete82_input_root_chart_root.md), shares the main/input root multiplication to reach82=45M+37A with18 positive witnesses. Its full positive-zero set is in a same-input bijection with the already refuted shared-projection83 source, so it inherits unbounded-input false positives on the authentic empty-language compiler. The strict quotient-gap ordering also holds on those false zeros and cannot restore the missing projection divisibility. Numbered Remark1 retains this unsuccessful saving; no universal82 result is claimed and the established84 bound is unchanged.

The [binary residue-affine history128](Papers/research-wip/native-stream-queue/residue_affine_binary_lane128_tesla.md), with [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_binary_lane128_aristotle.md), removes a redundant selector lane from the complete134 construction. For the fixed shortcut Collatz map, it represents the ordinary positive orbit relation f^T(x)=y for an unbounded existential T>=1 at 128=61M+67A, 21 positive witnesses and degree at most586. The paid scale B P^3 types both radices, while binary complementation recovers the deleted selector condition. The positive-zero projection onto the two inputs and six outer witnesses is preserved; native witnesses may change. Allowing T=0 costs130, with degree at most587. Retained numbered counterexamples delimit the two-selector argument and the necessary radix factor. This is a fixed-map orbit construction, with no termination or universality claim; the universal84 frontier is unchanged.

The [direct-X83 boundary](Papers/research-wip/native-stream-queue/complete83_direct_X_boundary_pascal.md), with [independent root review](Papers/research-wip/native-stream-queue/review_complete83_direct_X_boundary_root.md), reverses the transport shear and deletes X=wq to obtain a literal83=46M+37A candidate. Its complete positive-zero inverse is proved on the sector q|X. Unconditionally, exact normalized Pell divisibility recovers the main index p=R; any first-index wrap requires X<q and s<q/X. With no wrap, the equations force X=2^R, but recovering q|X still requires the outer compiler constraints. The adjacent odd-q kernel counterexample rules out a kernel-only shortcut. The source remains open, with both soundness obligations explicit; the established universal bound stays84.

The [odd-scale kernel counterexample](Papers/research-wip/native-stream-queue/unscaled_x_odd_kernel_root.md), with [independent scalar and proof review](Papers/research-wip/native-stream-queue/review_unscaled_x_odd_kernel_pascal.md), shows why supplying X directly needs a new divisibility argument. At q=27,R=1223 the exact canonical half-binomial has v3(Y)=9, so q³ divides Y although X=2^R is14 modulo27. Positive first/main/input/index/normalized auxiliary components all exist. Numbered Remark1 retains and refutes the kernel-only dyadic inference. No authentic outer compiler tuple is supplied: this isolates a missing step, rather than proving false accepted inputs or an83 bound.

The [main-quotient gap theorem](Papers/research-wip/native-stream-queue/complete84_main_quotient_gap_aristotle.md), with [independent root proof review](Papers/research-wip/native-stream-queue/review_complete84_main_quotient_gap_root.md), proves psi_A(R−1)<gamma−rho<gamma<2psi_A(R−1) on every canonical independent-gamma83 zero; the complementary branch has gamma−rho<0. Thus identifying the missing gap with any of the existing mu, kappa, delta, rho or w gives no positive zero. The signed-w argument also excludes a negative-w escape for the coupled chart w=gamma−rho. A valid weighted split gamma=2rho+sigma_new costs85 operations. Numbered Review Remark1 retains the failed shortcuts and credits the older padding obstruction. The independent-gamma83 input language remains open and the universal bound stays84.

The [signed-w theorem and positive charts](Papers/research-wip/native-stream-queue/complete84_signed_w_charts_aristotle.md), with [independent full proof and source review](Papers/research-wip/native-stream-queue/review_complete84_signed_w_charts_pascal.md), prove that the current complete84 equation forces w>0 even when only this supplied coordinate is allowed to be any integer. The discriminant stays positive, and the main integer norm excludes w<0 by a strict square inequality and w=0 by divisibility. Supplying K+w therefore gives a full positive-zero bijection and an honest84-operation tie; supplying (K+w)/2 is also valid on authentic compiler slices but costs85 after restoring its consumers. The exact degree remains187 and all18 positive witnesses remain. Numbered Review Remark1 retains and refutes the literal dyadic saving proposal. This is a new domain theorem, not an83 source or a global lower bound.

The [bounded-marker complement obstruction](Papers/research-wip/native-stream-queue/complete83_bounded_marker_complement_obstruction.md), with [independent full proof review](Papers/research-wip/native-stream-queue/review_complete83_bounded_marker_complement_obstruction_tesla.md), rejects the combined positive coordinates U=q−F and beta=F+alpha. The literal83=47M+36A source has positive zeros for every ordinary input on every valid compiler, even with C=Z+2^u>0, the genuine width bound C+Z+2dx<q, positive main/input roots, positive restored alpha and all six normalized factors equal to one. The lost sign is restored F<0. A CRT construction keeps Z small while a binary-complement progression forces the exact half-binomial divisibility. Numbered Remark1 retains the failed width-based soundness proposal; all source arrays remain inert. This rejects this83 chart and leaves the complete universal84 frontier unchanged.

The [index/transport polynomial-scaling theorem](Papers/research-wip/native-stream-queue/complete84_index_transport_polynomial_scaling.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_index_transport_polynomial_scaling_aristotle.md), extends the exact nine-gate boundary to every nonzero polynomial multiplier in the same nine paid inputs. Every multiple needs at least4 multiplications and5 additions; dependence on simultaneous translation of the two index coordinates raises the multiplication bound to5. The original product attains nine gates and multiplying it by k attains ten in the second class. A directional-derivative argument covers arbitrary multiplier degree and cancellations, while Newton-polytope dimension preserves the addition bound. Extra donors, coordinate changes and whole-output zero-set substitutions remain outside the theorem; the universal84 frontier is unchanged.

The [coprime residue endpoint compiler](Papers/research-wip/native-stream-queue/residue_affine_endpoint_history_tesla.md), with [independent root review](Papers/research-wip/native-stream-queue/review_residue_affine_endpoint_history_root.md), removes all intermediate states and division quotients from a fixed T-step itinerary: its single polynomial uses 2T positive selector witnesses and (4b+3)T+2 operations for radix b. A triangular coprimality condition makes the endpoint equality recover every residue guard. The common-numerator specialization has degree independent of T, but its point-target orbit problem is decidable. Numbered Remarks 1–2 retain the nonunit false-endpoint counterexample and the common-slope limitation. Ten frozen synthetic arrays have independent static ledger and liveness checks; the variable-duration selector loader remains unpaid. The complete universal bound stays84.

The [guarded zero-line doubling construction](Papers/research-wip/native-stream-queue/markov_doubling_guarded_counter_chart.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_doubling_guarded_counter_chart_pascal.md) and [root interface review](Papers/research-wip/native-stream-queue/review_markov_doubling_guarded_counter_chart_root.md), gives explicit strictly positive rational masks for full decrement and preservation of only the zero-counter line at action scale1/3. The integral two-sine basis carries D/3 and diag(0,1)/3; the zero action resets nonzero counters and therefore still requires its paid guard. Three is the minimum reciprocal integer action denominator in this specified family; the mask coefficient denominator is nine. The inherited integer costs remain8/14/22 for the local interfaces and9T+1/15T+2 for fixed histories. Full increment, even with state-dependent projective scale, is impossible in this same fixed counter chart. Numbered Remark2 retains and corrects the original space-only increment claim by a basis-reversal counterexample. This is a smaller functional representation, not a universal compiler or arithmetic saving.

The [opposite-shear doubling obstruction](Papers/research-wip/native-stream-queue/markov_opposite_shear_doubling_obstruction.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_opposite_shear_doubling_obstruction_pascal.md) and a [second challenge](Papers/research-wip/native-stream-queue/review_markov_opposite_shear_doubling_obstruction_tesla.md), rules out full increment and decrement actions on every common two-dimensional finite Fourier space under strictly positive normalized doubling masks, even at different positive scales. A positive convex combination would create the already excluded full identity action; a separate fixed-point calculation confirms the obstruction. Phase-translated dilation-three masks attain both counter directions at scale1/5, making three the minimum allowed integer dilation for this interface. Restricted zero lines, changing charts and other computational designs remain outside the theorem. No universal arithmetic bound changes.

The [fixed-point Markov obstruction](Papers/research-wip/native-stream-queue/markov_distinct_scale_fixed_point_obstruction.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_distinct_scale_fixed_point_obstruction_pascal.md), a [second proof challenge](Papers/research-wip/native-stream-queue/review_markov_distinct_scale_fixed_point_obstruction_second.md) and [root review and sharp dilation corollary](Papers/research-wip/native-stream-queue/review_markov_distinct_scale_fixed_point_obstruction_root.md), closes the entire unequal-scale finite-Fourier question. An exact determinant identity forces the identity scale to equal 2 to the negative vanishing order at doubling's fixed point; strict positivity then contradicts the shared eigenfunction equation. Combined with the equal-scale theorem, this excludes the full identity/decrement pair at every positive pair of scales. The existing dilation-three construction proves minimum allowed integer dilation three even with independently chosen scales. A smooth escape would require the common eigenvector to be flat at zero. Vanishing masks and restricted-line actions remain outside this theorem; no arithmetic saving or complete integer compiler is supplied.

The [fixed-numeral padding boundary](Papers/research-wip/native-stream-queue/complete84_fixed_numeral_padding_boundary.md), with [independent proof and source review](Papers/research-wip/native-stream-queue/review_complete84_fixed_numeral_padding_boundary.md), excludes three specific arithmetic shortcuts under every permitted padding of the inherited modified75 recipe. The shifted MF coefficient can neither equal MC nor admit the integer gap translation needed to remove the outer mask remainder. Each of the six fixed numerals has an odd prime divisor, while every complete positive zero has dyadic w; absorbing any nontrivial monomial of those numerals into w therefore removes every positive zero. The failed Kconstant-absorption proposal and counterfactual five-gate schedules remain explicit. These are recipe-specific obstructions, not a global circuit lower bound; the universal84 bound is unchanged.

The [first distinct-scale Fourier profile exclusion](Papers/research-wip/native-stream-queue/markov_distinct_scale_first_profile_exclusion.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_distinct_scale_first_profile_exclusion.md), rules out the frequency-two/three case left by the earlier necessary conditions. Continuity forces both odd-part roots to cancel, so the identity mask is a cubic Laurent polynomial; its eigenvalue equations force an exact zero at a sixth root of unity. Every phase and common-factor case is covered. Together with the earlier theorem, this excludes maximum frequencies through five for the full normalized strictly positive identity/decrement interface. The frequency-four/six profile remains unresolved by this packet; no compiler or arithmetic saving is claimed.

The [distinct-scale Fourier boundary](Papers/research-wip/native-stream-queue/markov_distinct_scale_fourier_boundary.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_distinct_scale_fourier_boundary.md), narrows the remaining normalized positive doubling identity/decrement question when the two actions use different positive scales. Any full-action encoding on a real two-dimensional finite trigonometric space must have shear-basis maximum frequencies **2m and3m**, with odd-frequency difference2m, and a common Laurent factor of width at least3m. This excludes every space through frequency2, every rank-two top-frequency projection and Laurent-coprime coordinates. The first surviving profile is2/3 with a common factor of width at least3; its existence is not established. The proof is all-size algebra, with no finite-search or integer-compiler claim.

The [mixed-coordinate doubling obstruction](Papers/research-wip/native-stream-queue/markov_doubling_mixed_subspace_boundary.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_doubling_mixed_subspace_boundary.md), excludes the common-scale identity/decrement pair on any finite trigonometric coordinate space. A nonconstant finite trigonometric eigenfunction at a fixed nonzero eigenvalue determines its continuous normalized doubling mask uniquely; strict positivity also excludes a multidimensional fixed space. Together with the existing dilation-three construction, this proves minimum dilation three for the full-action/common-scale pair in this broader encoding class. A positive rational q=3 mixed sine/cosine example refutes an identity-only exclusion. Different action scales, identity required only on a zero-counter line, and nontrigonometric coordinates remain open. No gate bound changes.

The [doubling harmonic classification](Papers/research-wip/native-stream-queue/markov_doubling_harmonic_boundary.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_doubling_harmonic_boundary.md), proves that any continuous real normalized doubling mask satisfying `T_a sin(2πmx)=λ sin(2πmx)` has odd m and is exactly `a=1+2λ cos(2πmx)`. Strict positivity is equivalent to `|λ|<1/2`; λ=0 retains the constant-mask exception. Thus no mask has two distinct pure sine harmonics with nonzero eigenvalues. Dilation three is consequently minimal for the identity/decrement family on the span of any two sine frequencies, extending the earlier consecutive-basis obstruction without assuming an even or finite mask. Arbitrary mixed-frequency subspaces and the denominator minimum are not newly classified. Fresh exact finite checks and a separate continuous proof review pass; no arithmetic-operation bound changes.

The [positive-guard counter certificates](Papers/research-wip/native-stream-queue/markov_positive_guard_savings.md), with an [independent proof and source review](Papers/research-wip/native-stream-queue/review_markov_positive_guard_savings.md), remove a redundant Boolean residual: strict positivity and the ZERO/DEC equations already force the selector to be 1 or 2. The direct local graph falls from 12 to **8=3M+5A** operations; the linked homogeneous graph falls from 26 to **22=11M+11A** at the same integer endpoint interface. Complete fixed-T histories cost **9T+1** directly and **15T+2** homogeneously, each saving **4T+2** operations with unchanged 2T and 3T+1 witnesses and exact degrees 4 and 6. Fourteen fresh complete arrays (368 rows) cover T=1,2,4 and the q=5,7 masks; frozen sources received independent inert structure checks, without replay. These two-action histories recognize exactly positive x≤T and still grow with T. They do not improve the fixed-arity universal 84-operation construction or establish a minimum for these counter graphs.

The [projective Markov counter graph](Papers/research-wip/native-stream-queue/markov_projective_counter_step.md), with [root proof/structural review](Papers/research-wip/native-stream-queue/review_markov_projective_counter_step.md), pays selectors, positive integer links and the initial input ray. Projective ratios remove the target scale but the raw local graph costs26 versus12 direct operations. Removing redundant internal quotient witnesses by induction still gives fixed-T histories of19T+4 operations/3T+1 witnesses/degree6 versus13T+3/2T/degree4 directly. Eight frozen arrays and283 rows pass inert structural checks; the all-size proofs do not rely on samples. The new sine masks reduce the minimum initial scale from7^T to5^T in these schedules without changing their operation counts. No universal language or fixed-arity unbounded compiler is claimed.

The [sharp sine-coordinate Markov lift](Papers/research-wip/native-stream-queue/markov_sine_lift.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_sine_lift.md), reduces the arbitrary integer-matrix representation to dilation r+1 and degree at most r²+r−1, using a triangular coefficient transform. Normalization forces T sin(bx)=sin(x), proving that r+1 is minimal for arbitrary matrices in the standard consecutive sine coordinates. At that dilation, the finite even mask is unique for a prescribed scaled block. The identity/decrement pair admits exact positive masks with b=3 and minimal integer scale q=5 in that class. Fresh checks cover28 masks,112 basis images and448 two-step images. Representation size improves; ordinary integer history costs and the84-operation frontier do not.

The [integer-matrix Markov lift](Papers/research-wip/native-stream-queue/markov_mask_matrix_lift.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_markov_mask_matrix_lift.md), embeds any finite family of integer r-by-r matrices into strictly positive normalized trigonometric masks. With dilation2r+1 and common denominator q=2S+1, the signed cosine block is exactly M/q; finite products preserve zero and homogeneous tests. All-size frequency separation excludes leakage and retains the fixed constant block. Fresh rational checks cover24 masks,192 basis images and336 two-step images. This is an exact substrate bridge, not a universality proof or gate saving: admissible words, inputs and fixed-arity histories retain their original costs. The84/187/18 frontier is unchanged.

The [six-report analytic triage](Papers/research-wip/native-stream-queue/review_new_analytic_reports_e88ed8bf6.md)
reviews the new e88ed8bf6 archives through complete guide reads and selected
exact interfaces, with101 regular members authenticated. Fixed polynomial
certificates, order-dependent coefficient algorithms and infinite-profile
limit theorems supply no paid universal integer compiler in the inspected
material. Analytic Borel completion is distinguished from exact integer
counting. A new review-side spectral lemma gives a concrete boundary:
for a strictly positive degree-one Markov mask with uniformly computable-real
coefficients, a core eigenvalue lies on the critical circle exactly when
the encoded machine does not halt. This rules out a uniform finite
existential integer graph for that equality on arbitrary coefficient-program
indices; explicit rational/algebraic representations are outside the
obstruction. No full-manuscript certification or arithmetic saving is claimed.
84/187/18 and the unresolved independent-gamma83 status remain unchanged.

The [actual Borel publication review](Papers/research-wip/native-stream-queue/review_borel_write_20262718e.md)
checks the integration of four manuscripts as Parts XVIII–XXI at20262718e:
the full guide diff, selected article/proof interfaces,33 archive members,
17 placements and268 original-label routes. Separate
[support](Papers/research-wip/native-stream-queue/review_borel_support_20262718e.md) and
[flow](Papers/research-wip/native-stream-queue/review_pma_borel_flow_interfaces_20262718e.md) challenges retain their
exact reading scopes. The [root corrections](Papers/research-wip/native-stream-queue/review_borel_write_20262718e_root.md)
repair two summaries omitting `Gamma={0}`, a dense-group citation lacking
its dyadic-root hypothesis, and overstated archive-reading coverage.
Numbered remarks preserve each claim and its counterexample or scope;
the earlier flow sampling assessment is qualified by the publication's
finite-rank counterexample and infinite-rank repair. The corrected PDF
builds to744 pages with all1740 source labels preserved. These are bounded
publication and interface reviews, not a new full-manuscript certification.
No paid ordinary-integer compiler or arithmetic saving follows;
84/187/18 remains the proved universal operation point.

The [multiway Hadamard packing certificate](Papers/research-wip/native-stream-queue/hadamard_next_arithmetic.md)
isolates a k-fold coefficientwise product in one central digit band using
k-1 products after loading. A fully paid fixed-width, fixed-horizon cyclic
Boolean trajectory graph has `n(T+1)+5T` positive witnesses, exact degree6,
and `(13n+18)T+11n-1` operations with fixed numerals; numeral construction
is separately charged. The [independent review](Papers/research-wip/native-stream-queue/review_hadamard_next_arithmetic.md)
checks the general proof and all twelve saved arrays with fresh polynomial
calculations. A direct guarded certificate is cheaper by `18T+2n-2`.
Thus the identity gives no gate improvement; synchronized variable-width
loaders and an unbounded-history interface remain unresolved. The current
universal operation point remains84/187/18.

The [native seven-carry obstruction](Papers/research-wip/native-stream-queue/gamma83_seven_carry_obstruction.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_gamma83_seven_carry_obstruction.md), excludes the proposed quartic target `H=3[p(10p−9)]^f` for **every f≥1** on the established simultaneous7/31 filtered histories. The same local argument forbids factor parameters k≡1,3,5 mod7; the original ternary filter separately excludes3|k in the sufficient quartic prime-pair family. On31-filtered histories with3|R before the7 filter, k=10 instead requires every base7 digit of (R−1)/2 to be at most3, plus the recorded digit-count residue. Numbered remarks retain the earlier k=10 proposal and root's failed k=30 replacement. The sufficient quartic criterion remains valid; other histories and factor shapes are not excluded, and independent-gamma83 remains unresolved.

The [quartic gamma83 period criterion](Papers/research-wip/native-stream-queue/gamma83_quartic_complement.md), with [independent arithmetic review](Papers/research-wip/native-stream-queue/review_gamma83_quartic_complement.md), proves `m|3` on the established `v3(Delta)=1` native subclass whenever `2^[2^e(H^4−81)]=1 mod H`. It also weakens the complementary hypothesis to `oddpart(ord_rad(u)(2)) | u^4−1` for actual `H=3u^f`, `3∤u`. The small **nonnative** example H=2379 proves strictness over both older linear-exponent tests. A new prime-pair target `u=p(10p−9)` permits f=1 under the recorded mod31/dyadic conditions, but the actual half-binomial must additionally satisfy `13−2(R/5)+18(C/31)=0 mod31`. Neither CRT compatibility nor the new modular screen proves native occurrence. Fresh independent arithmetic checks supplement the proofs; a numbered review remark retains the failed preliminary k=4 strictness comparison. Independent-gamma83 and the universal84 bound remain unchanged.

The [composite-complement period criterion](Papers/research-wip/native-stream-queue/gamma83_composite_complement_certificate.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_gamma83_composite_complement.md), proves m|3 if the actual native H=3u^f has3∤u and oddpart(ord_rad(u)(2)) divides u²−1. This includes certain certified two-prime complements p[k(p−1)+1], extending the earlier prime-power target. On the existing filtered histories, however, the k=2 squarefree case is impossible: the exact mod31 table permits only f=13,17,23,29 modulo30. Native two-adic restrictions remain necessary; no such factorization or rejected-input history is constructed. Fresh root and reviewer field checks agree, and numbered remarks retain two nonnative boundary examples. Independent-gamma83 remains unresolved; no operation bound changes.

The [native gamma83 restrictions](Papers/research-wip/native-stream-queue/gamma83_native_next.md) prove that the exact
fixed-index modulus polynomial `H_r(T^k)` is irreducible over Q for every
`r>=0,k>=1`, by reciprocal Eisenstein at2. This does not imply primality of
its numerical values or exclude a constant cofactor. On genuine histories
from the existing finite-prime filter, a factorization `H=3u^f` forces
`gcd(f,30)=1`, `ord_31(u)=30` and `u=1+4q^3 mod8q^3`.
The [independent proof review](Papers/research-wip/native-stream-queue/review_gamma83_native_next.md) checks the
native hypotheses and exact two-adic valuation. The corrected residues
are `H=4` and `H/3=22 mod31`; the preliminary erroneous residues are retained
with their correction. No prime complement, numerical order certificate or
rejected-input alias is produced. **Independent-gamma83 remains unresolved**,
and the proved universal operation point remains84/187/18.

The [joint index/transport bound](Papers/research-wip/native-stream-queue/complete84_index_transport_joint_boundary.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_index_transport_joint_boundary.md), proves that the actual product `(k−R−hE)((K+w)C+U−tr)` requires **4M+5A=9 operations** at its nine paid, algebraically independent source coordinates. A support-dimension argument forces five additions, and a complete three-product classification excludes the quartic leader `−hE(wC−tr)`. The current schedule attains both bounds. This extends beyond the earlier finite replacement searches but retains a precise boundary: extra donor registers, cross-factor sharing, polynomial multipliers and positive-zero-only changes are not covered. No source array ran and the universal84 frontier is unchanged.

The [polynomial-scaled finalizer bound](Papers/research-wip/native-stream-queue/complete84_scaled_finalizer_boundary.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_scaled_finalizer_boundary.md), proves that every nonzero polynomial multiple of P(U−Q)(Q(A−B)+B)−D needs at least3M+4A at the six specified paid ports. Newton support forces four additions despite cancellation; degree and the squarefree quartic leader force three multiplications. The actual cuts are algebraically independent, and the attaining source retains75 literal rows, pays2 products for P, then7 residual gates: still84=47M+37A. This closes arbitrary polynomial scaling across that whole subtraction boundary, while additional donor registers, interleaving, changed producers and other positive-zero presentations remain outside the result.

The [nonlinear two-norm classification](Papers/research-wip/native-stream-queue/complete84_nonlinear_norm_next.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_nonlinear_norm_next.md), extends the actual-field restriction from affine maps to arbitrary polynomial re-factorizations: only separate norm similitudes or classical composition with a constant companion pair remain. A specific positive rational Cayley chart has no simultaneous integer outputs at any parent positive zero, since its determinant coefficient lies strictly between0 and1. Complete denominator-cleared evaluators cost87=49M+38A or98=56M+42A; these are implementation upper bounds, with all25 supplied ports live. Fresh root coefficient/graph checks and the independent proof pass. No operation saving, witness reduction or general circuit lower bound results.

The [affine norm-pair rigidity theorem](Papers/research-wip/native-stream-queue/complete84_affine_norm_pair_rigidity.md)
and [root proof challenge](Papers/research-wip/native-stream-queue/review_complete84_affine_norm_pair_rigidity.md)
classify every invertible affine change preserving the product of the main
and input Pell norms over the actual generic source field. Only separate
reciprocal norm similitudes, with a possible pair swap, survive; fixing both
ordinates leaves independent center signs. A fifteen-parameter exterior
field and an explicit rational inverse bind the theorem to the84 source.
On canonical positive zeros, the positive half-difference pair has norm at
most1−(a+2)², so dividing the ordinary difference by2 does not restore a unit.
This is a field/identity obstruction, not an arithmetic gate lower bound:
cheaper evaluation of unchanged roots, nonlinear composition and more general
positive-zero charts remain open. No source or universal bound changes.

The [cross-block multiplication bound](Papers/research-wip/native-stream-queue/complete84_cross_block_next.md)
and [independent review](Papers/research-wip/native-stream-queue/review_complete84_cross_block_next.md) show that
six retained scale/first-norm/index monomials require at least eight
multiplications from their stated paid coordinates, even if q² is dropped
as an extra output. The current eight rows attain the bound. A fixed-mask
refactor reconstructs an identical full polynomial at84=47M+37A, with all
84 rows and25 supplied ports live; it is an exact tie. Fresh author normal/
optimized checks and independent proof challenges pass; root reads frozen
evidence inertly. Additions, cancellation, outside donors and changed output
coordinates lie outside the lower bound, so no full-circuit optimality or
new arithmetic saving is claimed.

The [atom-action Part III publication review](Papers/research-wip/native-stream-queue/review_atom_write_03683e579.md)
at **03683e579** checks the complete guide diff and1588 selected article
lines covering rooted codes, definable kernels, presentation effectivity,
Replacement and forcing. All146 old labels remain among284, and96 source
labels have valid destinations; this is not a complete merged-body audit.
Root independently authenticates44 blobs,14 members, eight manifest entries,
14 read spans and all96 routes. The guide's false claim that no Part III
reviews existed is corrected at6d06f8952, retaining the original wording and
scope-qualified counterexample. Pure real/set parameters and the finite
commutative-presentation decision procedure supply no paid ordinary-integer
compiler. Source programs and the article/PDF are not rebuilt in this review.

The [hat Part V publication review](Papers/research-wip/native-stream-queue/review_hat_write_a21208b3f.md) at
**a21208b3f** verifies the seed-support repairs and declared main-body
preservation:42 source statements,29 proofs,38 equations and all80 delivered
labels. Two new errors are corrected and retained with counterexamples in
Remark75.9: finite public randomness has no uniform private-style success
gap, and atomic output labels require an inequality in Corollary75.7.
Root authenticates20 immutable blobs, eight members,17 spans and both raw
diffs, independently checks the counterexamples, and rebuilds the edited
article directly in three passes:175 pages, with the corrected page visually
inspected and no undefined references or bad boxes. Supplied programs and
frozen helpers remain unexecuted; normalized preservation does not certify
all unchanged proofs. Expected hat queries supply no paid integer compiler.

The [gamma83 radical-order theorem](Papers/research-wip/native-stream-queue/gamma83_next_arithmetic.md) and its
[independent proof challenge](Papers/research-wip/native-stream-queue/review_gamma83_radical_order.md) prove that
removing repeated prime factors from the actual modulus H changes the
ordinary-input alias period by only1,3 or9. On the genuine constructed
histories with v3(H)=1, the period is exactly unchanged. A fixed-cofactor
bound broadens the conditional H=3p target to **H=3p^e**, which still forces
m to divide3; C=15 also gives m|3 and C=9 gives m|9. Actual occurrence of
these factorizations in the native half-binomial history is unproved.
The H=75 separation from older power tests is explicitly nonnative.
Root authenticates seven dependencies and challenges both proofs without
replaying saved helpers. Independent-gamma83 remains unresolved and the
proved universal minimum-operation point remains84/187/18.

The [new Beyond Ord package review](Papers/research-wip/native-stream-queue/review_beyond_ord_package_d7cf7d554.md)
at **d7cf7d554** authenticates nine members and four delivered checksum
bindings. Selected GB localization, finite-support powers, hereditary-tree
and relative arithmetic proofs pass the bounded challenge:17 archive spans,
2269 lines and five context spans,519 lines. Arbitrary ordinal labels remain
inputs to relative procedures; the natural-coefficient demonstrator supplies
no addition/multiplication API or paid ordinary-integer compiler. Fixed
complexity syntax generation is distinct from semantic evaluation. Root
independently authenticates14 blobs,36 new/prior members and22 read spans.
No supplied program runs, full-manuscript certification or improved universal
bound are claimed; unread spectrum, unrolling and truth-promotion proofs
remain outside review.

The [hat-seed definition correction](Papers/research-wip/native-stream-queue/review_hat_seed_definition_correction.md)
and [root proof challenge](Papers/research-wip/native-stream-queue/review_hat_seed_definition_correction_root.md)
qualify the earlier endpoint reviews. Finitely many atoms do not imply
probability-one finite support: both a uniform public seed and a law with
one atom plus a continuous remainder admit the report's cap1 construction.
The finite-public exclusion is valid under explicit concentration on its
finite atom set; its written proof uses that missing mass-one premise.
The abstract's countable-support sentence is separately clarified as a
seed-of-our-choice claim or an infinite-support fixed-law claim. Original
wording and prior unqualified assessments are retained with counterexamples;
no frozen article or review is silently changed. Six source spans/559 lines
and the explicit block/cost/divergence argument are checked without running
supplied programs. This repairs review scope, not an arithmetic bound.

The [four Borel-report placement reviews](Papers/research-wip/native-stream-queue/review_borel_placement_54ece48ab.md)
authenticate all21 changed paths at54ece48ab:17 exact ancillary additions,
four archive retirements,33 members and29 checksum entries. The host guide,
article and PDF remain unchanged with17 Parts; XVIII–XXI remain planned
writes. Earlier complete manuscript challenges retain their distinct group,
support, Borel and effective-presentation hypotheses. The original broken
flow reference and pending qualifications remain recorded. Root independently
checks45 immutable blobs, all placements and20 span records. Supplied
programs and builds stay inert; no paid universal compiler is added.

The [Beyond Ord placement followup](Papers/research-wip/native-stream-queue/review_beyond_ord_placement_111c38012.md)
authenticates all17 changed paths at111c38012:13 ancillary files exactly
match the four retired archives, whose27 member hashes agree with the
original intake. The host guide, article and PDF remain unchanged with15
literal Part headings. The proposed Part XVI and its planned corrections
are not yet manuscript changes. Fresh root metadata checks pass normally
and under optimized Python; no supplied programs or prior helpers run.
The earlier bounded proof coverage remains, with no new arithmetic result.

The [atom-actions / commuting-injections placement review](Papers/research-wip/native-stream-queue/review_atom_injection_placement_27f200305.md)
checks all nine changed paths at27f200305: seven exact ancillary copies
and two archive retirements. All14 members and eight delivered manifest
entries are authenticated. The host guide, article, PDF and source audit
are unchanged, retaining two Parts and146 labels; Part III remains a
planned manuscript write. Earlier scoped atom and full commuting proof
coverage is inherited without expanding it. Root independently checks the
mappings, eleven read spans and immutable blobs. No supplied code or build
runs, and no paid arithmetic compiler or bound changes.

The [hat-randomness placement review](Papers/research-wip/native-stream-queue/review_hat_placement_635a3e026.md)
authenticates all six changed paths at635a3e026: five ancillary files exactly
match the retired eight-member archive. The host guide, article and PDF
are unchanged, and the source still has four Part headings; the commit's
Part V title does not establish manuscript publication. Three new read
spans cover241 lines. The previous endpoint review remains at its recorded
scope; supplied finite checks and builds were not replayed. Root independently
checks every mapping, diff, host blob and read span. No arithmetic bound changes.

The [two-type ordinal promise obstruction](Papers/research-wip/native-stream-queue/ordinal_two_type_effectivity_boundary.md)
and [root proof challenge](Papers/research-wip/native-stream-queue/review_ordinal_two_type_effectivity_boundary.md)
strengthen the earlier invalid-code decoder boundary. A uniformly decidable
order is always a well-order, of type omega when a machine halts and
omega+1 otherwise. Thus even this two-type promise does not permit effective
semantic normalization or finite verifiable existential witnesses for the
upper type on arbitrary program indices. The generated lower-type side
still has halting-time certificates. Explicit constructor syntax, restricted
coefficient systems and oracle interfaces remain outside this obstruction;
no claim of a defective Beyond Ord theorem or new arithmetic bound is made.

The [four Beyond Ord archive reviews](Papers/research-wip/native-stream-queue/review_beyond_ord_e3839ad2c.md)
authenticate all27 members delivered at e3839ad2c, all16 delivered checksum
entries, and38 read spans covering2,468 lines plus446 context lines.
Their selected interfaces distinguish finite ordinal-labelled set codes,
relative comparison and supplied truth/class-recursion resources from
ordinary effective integer computations. The standalone choice-free power
argument passes its targeted challenge; the broader GB canonical-history
refinement retains unaudited dependencies. Root separately authenticates
all44 archive/context spans and source routes. No supplied programs,
builds or PDFs were executed or rendered. The reviewed passages provide
no paid fixed-arity universal compiler; the arithmetic bound stays84.

The [two-derivations intake review](Papers/research-wip/native-stream-queue/review_two_derivations_78528873b.md)
at **78528873b** reads the complete1347-line manuscript and independently
challenges the scalar coordinate, simultaneous normal form, finite-dimensional
Lie classification and whole-field action boundary. All pass within their
rank-one, left-finite, ordered coefficient-Borel hypotheses. A new review-side
lemma fixes Gamma=Z and uses noncommuting pairs already in canonical form:
conjugacy to one fixed pair is co-c.e.-complete for a uniformly computable
family of coefficient-program presentations whose supports have at most two
terms. The unknown terminal support bound is essential; the conclusion does
not concern explicit finite coefficient lists or obstruct cutoff normalization.
Thus Borel cross-sections and unique conjugators do not supply a uniform
existential integer conjugacy test at this interface. Archive authentication
and fresh checks leave the saved669 assertions unreplayed; no paid universal
Diophantine compiler or arithmetic improvement is supplied.

The [hat endpoint follow-up](Papers/research-wip/native-stream-queue/review_hat_endpoint_26e036956.md) adds the
missing418 lines of covariance, Fourier and aggregate-cost dependencies,
completing the630-line model-to-endpoint proof interval at26e036956.
Private-seed nonattainment at expected query cap1 passes the challenges.
The finite-public conclusion requires probability-one finite support; the
[definition correction](Papers/research-wip/native-stream-queue/review_hat_seed_definition_correction.md) qualifies the earlier unqualified PASS.
The proof uses marginal cost caps and never
assumes the same cap after conditioning on a seed. Its nonsharp private
success gap does not settle the open positive-probability question.
A fresh scalar example illustrates why correlated costs defeat the analogous
independence argument; it is explicitly not a hat strategy. Fresh metadata
and scalar checks pass before freezing, with no supplied program replay.
Upper constructions and the full article remain outside this follow-up;
query counts still provide no paid Diophantine operation saving.

The [three action/randomness intake reviews](Papers/research-wip/native-stream-queue/review_new_actions_26e036956.md)
at **26e036956** authenticate all22 archive members and read4086 selected
member lines. The complete1887-line commuting-injections proof receives a
mathematical challenge, and fresh code independently reproduces its148 finite
presentation, necklace, subgroup and permutation cases. Atom-actions and
hat-randomness receive the precisely listed interface reads; their remaining
proofs are not certified by this packet. The original no-defect assessment
is now qualified by the [hat-seed definition correction](Papers/research-wip/native-stream-queue/review_hat_seed_definition_correction.md).
Pure component codes are not finite integer loaders, and the hat threshold1
charges inspections while computation and permitted randomness are free.
Fresh normal/optimized receipts pass; no supplied program or builder ran.
The reports supply no paid fixed-arity Diophantine compiler or arithmetic
saving. External literature, PDFs and unread dependencies remain unaudited.

The [Borel flows intake review](Papers/research-wip/native-stream-queue/review_new_borel_flows_fb9f5884b.md) reads the
complete1724-line manuscript at **fb9f5884b**, authenticates all nine members
and eight delivered checksums, and checks the cited143-line BCH interface.
The finite-window flow and unique time-one embedding arguments survive the
recorded proof challenge. Infinite-rank examples show that separately
integrable derivations need not remain integrable under sums, brackets or
products of time-one maps. One malformed literal cross-reference is retained
as an editorial finding; the theorem itself is correctly labeled and proved.
Fresh metadata checks pass, while the supplied5372 tests remain unreplayed
claims. The divisible exponent-group hypothesis differs from the preceding
conjugacy report, so its review-side nondivisible-group obstruction is not
transferred. No paid integer compiler, Turing-universality construction or
operation-count improvement is supplied; PDF and external-source checks
remain outside this intake.

The [support-complexity intake review](Papers/research-wip/native-stream-queue/review_new_support_complexity_fb9f5884b.md)
authenticates the eight-member archive arriving at **7be14aa84**, unchanged
at fb9f5884b, and reads the complete1629-line manuscript plus the pinned
145-line Lean interface. No proof defect was found within its stated
classical dependencies. The infinite certificate spaces and continuous
regularizations do not provide a finite integer compiler. Two new review-side
observations sharpen the boundary: a computable legal array can have no
computable incidence-certificate sequence, and even singleton-support
strong-summability recognition on arbitrary computable arrays cannot have a
uniform existential Diophantine compiler. These statements do not contradict
the report's explicit scope. Fresh metadata checks pass; supplied tests were
not replayed, and the PDF, external papers and prior Library question were
not independently verified. The universal84 frontier is unchanged.

The [Borel conjugacy intake review](Papers/research-wip/native-stream-queue/review_new_borel_62846e17a.md) covers the
complete1874-line manuscript at **62846e17a**, all six archive members and
all five delivered checksum entries. Its rank-one classification, centralizers
and time-regularity arguments survive the recorded mathematical challenge;
the supplied143 jet checks remain saved claims, with no report code replayed.
A new review-side construction gives a fixed exponent group with decidable
rational membership whose finite rational Euler-conjugacy slice is
**co-c.e.-complete**. Thus that orientation cannot have a uniform ordinary
existential Diophantine certificate. The source itself leaves effectivity open.
Fresh metadata/finite-height checks pass before freezing; the PDF and external
bibliography were not independently verified. No paid integer compiler or
operation saving is supplied, and the established universal84 bound remains.

The [shared83 / independent-gamma83 comparison](Papers/research-wip/native-stream-queue/shared83_to_gamma83_interface.md)
and [root proof review](Papers/research-wip/native-stream-queue/review_shared83_to_gamma83_interface.md) identify the
exact rational coordinate map and its integral boundary H|U. The new shared
W=0 family cannot transfer: independent gamma's input norm is divisible by
H=4a+3, so its raw finalizer would force H to divide9, while the positive
domain gives H>=99. This obstruction holds before any compiler or Pell
decoding. The two83-operation sources are distinct; their rational identity
does not equate positive integer zero sets. Independent-gamma83 remains
unresolved for different outer data, and the universal bound stays84.

The [PLUS resonant population proof](Papers/research-wip/native-stream-queue/complete83_plus_resonant_population.md)
and [MINUS resonant population proof](Papers/research-wip/native-stream-queue/complete83_resonant_minus_binary.md),
with a [root mathematical review](Papers/research-wip/native-stream-queue/review_complete83_resonant_binary.md),
close the binary population condition on the growing subpower selector
families. Exact resonance fixes the repeated low selector word; literal
compiler sparsity supplies a positive population margin. PLUS uses four
high complement blocks and a dense low region; MINUS uses a joint cyclic
population bound and signed carry normalization. Both proofs apply to
all sufficiently large parameters and survive the odd-prime input lift.
Root independently checks54 relaxed index examples and11,935 Mersenne
controls, without executing predecessor programs or materializing Pell
witnesses. Together with odd completion these yield positive83 zeros at
constructed inputs; their semantic consequence is a separate question.
No new universal operation bound is asserted.

The [growing resonant selectors](Papers/research-wip/native-stream-queue/complete83_growing_resonant_selectors.md)
and [independent proof review](Papers/research-wip/native-stream-queue/review_complete83_growing_resonant_selectors.md)
shift the coprime search to indices1 through L, forcing the exact selector
quotient h to grow at least quadratically in n while log(h)/log(Q) tends
to zero. The canonical resonant residues are proved in both shapes.
The selector bound doubles to2Zbound; the correspondingly doubled
positivity threshold preserves transport and the complete odd-scale
construction. Fresh bounded arithmetic and independent inert-source
checks support the proof. This packet leaves binary population to a
separate argument and makes no complete-zero or improved-bound claim.

The [shorter selector search](Papers/research-wip/native-stream-queue/complete83_subpower_selector_bound.md)
and [independent proof review](Papers/research-wip/native-stream-queue/review_complete83_subpower_selector_bound.md)
sharpen the fixed-prime construction to z<=Q^(1+o(1)), and likewise F=Kz,
on each fixed compiler subsequence. Inclusion-exclusion needs only
floor(2^omega(N)*N/phi(N))+1 representatives for N=A_out>1; its prime-factor
product is subpower without any prime-distribution theorem. This search is
no longer than the earlier square-root bound, so the recorded positivity
threshold and unconditional odd-scale theorem remain valid. The estimate
is an upper bound, not an asymptotic equality for the chosen selector.
The uncontrolled low Q digit still prevents importing the small-z binary
population proof. This proof-only refinement supplies no complete zero or
new universal arithmetic bound and executes no supplied program.

The [fixed-prime quotient-carry theorem](Papers/research-wip/native-stream-queue/complete83_fixed_prime_quotient_carries.md)
and [independent review](Papers/research-wip/native-stream-queue/review_complete83_fixed_prime_quotient_carries.md) remove
the odd-scale hypothesis on explicit infinite subsequences of each fixed
original compiler. Forcing quotient digits at a fixed finite set of primes
retains the exact linear depths and gives enough central-binomial carries
to fit every remaining odd-prime input congruence into the positive interval.
The complete supported factor exceeds Bn; its squared gain exceeds6ell.
A quantitative CRT search keeps the enlarged selector below the source slack
for all sufficiently large subsequence parameters. Thus A³ divides Y with
positive outer/input coordinates and exact transport. The enlarged-z binary
population condition is still open: the earlier small-z proof does not apply,
so full18-witness source zeros remain conditional and no universal83 result
is claimed. Fresh author and independent checks authenticate the literal
source interface and corroborate the new lemmas; neither evaluates an actual
compiler instance or executes a predecessor program.

The [aggregate positive input budget](Papers/research-wip/native-stream-queue/complete83_aggregate_input_budget.md)
uses the whole positive input interval in the unchanged83 source. Its exact
least CRT representative must satisfy `ell*k0<S0`; a sufficient guarantee is
`Hreq<=ceil(S0/ell)`, where `Hreq=A³/gcd(A³,C0)` and C0 is the central binomial
coefficient. The capped carry factor is exactly `A²/Hreq`; with half the
radix left as slack, a factor of at least `6ell` suffices. This replaces the
older separate per-prime thresholds by a combined requirement of polynomial
size. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_aggregate_input_budget.md)
checks the complete proof,23 actual source rows,269793 CRT endpoint cases,
5652 cap cases and a full504-term local example. Fresh normal/optimized
receipts passed before freezing. The local example fails the actual source
slack and is explicitly scoped accordingly. Occurrence of the required
carry factor and the enlarged-z binary population condition remain open;
no actual compiler zero or universal83 theorem is claimed.

The [source-coupled input-lifting theorem](Papers/research-wip/native-stream-queue/complete83_source_coupled_input_lifting.md)
constructs exact linear resonances at every odd radix prime while preserving
the actual fixed compiler and, for sufficiently large family parameters,
positive outer slack. The normalized exponential difference is a bijection
on each prime-power input residue space. If every central binomial valuation
is at least2a, the required common CRT input fits within A representatives,
where A is the odd part of q. The binary condition remains the separate,
input-invariant test `pc(R)>=3v2(q)+2`. The
[independent review](Papers/research-wip/native-stream-queue/review_complete83_source_coupled_input_lifting.md)
checks the complete proof, the literal supplied-port interface and fresh
finite residue/carry examples; normal/optimized receipts passed before freeze.
Both central-carry hypotheses remain unproved for the constructed larger z.
This is conditional completion of the unchanged83 source, with no actual
compiler zero, rejected input or new universal operation bound asserted.

The [odd-primary carry budget and source obstruction](Papers/research-wip/native-stream-queue/complete83_odd_primary_carry_budget.md)
prove the exact quotient-carry identities at linear and quadratic resonances.
A linear tie still needs additional quotient carries; an unbounded family
refutes an inference from resonance, parity and size alone. Quadratic ties
supply at least2a carries, but the actual `F=Kz` source and positive slack
imply **A² does not divide either R+1 or R+3 for every permitted n>=5**,
where A is the entire odd part of q. Thus neither all-prime quadratic ties
nor all-prime linear depths of at least2a can be forced by this shortcut.
The [independent review](Papers/research-wip/native-stream-queue/review_complete83_odd_primary_carry_budget.md)
checks the complete proof, literal source expansion, both exact congruence
remainders, digitwise carry identities and64 synthetic slack obstructions.
Fresh normal/optimized receipts passed before freezing; no predecessor was
run. Retained Correction remark1 restricts the r+1/r+2 translation to odd R.
Mixed branches, quotient carries and full odd-primary completion remain open;
the obstruction does not exclude the family or change the universal84 bound.

The [sparse-coefficient two-primary theorem](Papers/research-wip/native-stream-queue/complete83_outer_family_sparse_two_primary.md)
strengthens the actual outer-family cutoff to **every permitted n>=5**.
The literal clause census gives `pc(K)<=30M`, `v2(K)=3ab`, `M<3b`, and
`b>=125`. Counting the populations of the three high-digit deficits proves
that their combined loss is less than `d/2`; the two or more unchanged
low mask cells then give `pc(r)>3D+1`. The inherited unique-central-term
argument supplies the full binary cubed-scale divisibility condition.
The [independent review](Papers/research-wip/native-stream-queue/review_complete83_outer_family_sparse_two_primary.md)
checks the complete proof and literal compiler spans, with fresh36 synthetic
clause cases,16400 subtraction identities and13440 signed deficit cases;
normal/optimized receipts passed before freezing. Author and predecessor
helpers were not replayed. The first member n=1 and every odd-primary
completion remain open; no full source zero or universal83 result follows.

The [uniform two-primary cutoff](Papers/research-wip/native-stream-queue/complete83_outer_family_uniform_two_primary.md), with [independent proof challenge](Papers/research-wip/native-stream-queue/review_complete83_outer_family_uniform_two_primary.md), proves that every permitted outer-family member with n>=9 passes the power-of-two cubed-scale condition for every original powers-of-five compiler. The exact complement identity pc(Dmask)=|E| and the fixed support bound give pc(MC)>4d/5. Counting every bit in the unchanged low cells, rather than one bit per cell, and bounding the high deficits by ell<3d/2+1 removes the compiler-dependent threshold. Fresh author arithmetic checks and root's independent quantified proof challenge pass; n=1 and n=5 are not decided here. The odd-primary conditions, complete noncanonical zeros and universal83 remain open. No compiler numeral, source instruction or arithmetic bound changes.

The [eventual two-primary success theorem](Papers/research-wip/native-stream-queue/complete83_outer_family_two_primary.md), with [independent carry and source review](Papers/research-wip/native-stream-queue/review_complete83_outer_family_two_primary.md), removes the power-of-two condition on an explicit infinite tail of the actual-compiler non-dyadic outer family. For Astar=64(4dK+4d+1), ell=bitlength(Astar), every permitted n>=3ell+5 has v2(M_r(X))=popcount(r)>=3v2(q)+1. Low repeated MC digits exclude denominator resonances; three disjoint high complement blocks provide the population bound. The proof keeps all compiler numerals fixed and retains the corrected missing-constant identities and extra-factor congruence in a numbered review remark. Fresh independent exact expansions and digit checks corroborate the quantified argument without materializing X, Y or Pell witnesses. Full completion on this tail now depends only on the odd-prime scale conditions, which remain unproved; no full zero, rejected input or universal83 bound is claimed.

The [actual-compiler non-dyadic outer family](Papers/research-wip/native-stream-queue/complete83_nondyadic_outer_family.md), with [independent proof and literal-source review](Papers/research-wip/native-stream-queue/review_complete83_nondyadic_outer_family.md), keeps every fixed numeral of the original powers-of-five compiler and constructs infinitely many positive outer tuples with W=0. A residue split chooses q=Q(Q+1)/2 or q=Q(2Q-1), where Q=B^n and n=1 modulo4. Small source-bound C=Z and a constructed ordinary input satisfy the original slack, packed-index and exponent congruences; q(q-1) divides X, giving a positive literal transport quotient. A full18-witness completion follows conditionally from the single four-term congruence modulo2q^3, which remains unproved and untested for actual compiler members. Independent review checks65 literal rows and all83 rows' topology/liveness, plus135 explicitly synthetic arithmetic cases. No passing full zero, rejected input, prescribed-input construction or universal83 conclusion is asserted.

The [odd-prime cubed-scale boundary](Papers/research-wip/native-stream-queue/complete83_odd_prime_boundary.md), with [independent mathematical and source review](Papers/research-wip/native-stream-queue/review_complete83_odd_prime_boundary.md), gives an exact three-term test at every odd prime p dividing q, including the exceptional quadratic tie at p=3. Outside the two denominator ties, the central valuation and its denominator loss decide the local condition; at a tie, a simple residue root lifts uniquely to every precision. If p^a exactly divides q and the central valuation is below3a, the whole prime power p^a must divide Z-Dmask*J or Z-Dmask*J+2. The literal transport condition is (K+w)C=F modulo q-1. Fresh independent exact polynomial expansion authenticates the26 source rows behind these identities, and independent local arithmetic checks pass. Local lifts remain coupled to the actual exponent, packing, and transport; no full non-dyadic zero or universal83 result follows.

The [exact 2-adic cubic stratification](Papers/research-wip/native-stream-queue/complete83_two_adic_cubic_stratification.md), with [independent proof and exact-arithmetic review](Papers/research-wip/native-stream-queue/review_complete83_two_adic_cubic_stratification.md), classifies the 2-primary cubed-scale condition for even non-dyadic q with t=v2(q)>=2. Away from two valuation ties the least term determines the answer; each tie has one liftable odd root class at every precision. If the central valuation is below 3t+1, a passing case must lie in the linear tie or in the explicit exceptional family r=2^(3t+1)-3, v2(X)=t. The actual compiler bound excludes that exception when 3t+1<=d. The threshold depends on v2(q), not log2(q); neither native mask typing nor a complete positive zero follows. Fresh author and reviewer checks passed before freezing, including independent exhaustive residue enumeration. Odd-prime conditions and source coupling remain; the established universal bound is84 operations.

The [dyadic W=0 exclusion](Papers/research-wip/native-stream-queue/complete83_dyadic_zero_offset_exclusion.md), with [independent source and proof review](Papers/research-wip/native-stream-queue/review_complete83_dyadic_zero_offset_exclusion.md) and a [separate finite-digit lemma challenge](Papers/research-wip/native-stream-queue/dyadic_vertical_borrow_lemma_challenge.md), closes the entire dyadic branch of shared-projection83. After partial decoding, passing vertical tests cannot create a borrow; a zero digit resets any existing borrow within the first one-hot block. All five later blocks must have even shifted-negative population. The negative predecessor of the origin Start has top row H,H,H, forcing population one in its last two blocks, a contradiction. Thus W=0 is impossible. Combined with the negative-offset exclusion, every valid dyadic zero has X=2^R, W=2^u and U=H_Pell*rho with rho positive, restoring the literal parent84 tuple. Fresh finite checks corroborate the all-alphabet proof without executing predecessors or constructing huge witnesses. Odd q was already excluded; even non-dyadic q is the only remaining soundness sector. This does not provide a paid power-of-two guard or an unconstrained universal83 equation: the established bound remains84 operations.

The [signed-transport partial decoding theorem](Papers/research-wip/native-stream-queue/complete83_signed_transport_partial_recovery.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete83_signed_transport_partial_recovery.md), handles the difference of two rotations on the typed dyadic W=0 branch. Cyclic binary borrows and a clean clause band recover genuine local windows; positive anchor contributions stop borrows before the parity tests, forcing a nontrivial whole-cell positive rotation. Further positive contributions restore every cell's occupancy and exact horizontal overlap. The low vertical tests retain a negative shifted copy and possible borrow, so this packet does not invoke the old computation or marker theorem. Fresh independent cyclic-subtraction and separated-layout checks pass normally and under optimized Python. No source, witness count or universal-operation bound changes.

The [dyadic native-mask recovery theorem](Papers/research-wip/native-stream-queue/complete83_dyadic_native_mask_recovery.md), with [independent proof and source review](Papers/research-wip/native-stream-queue/review_complete83_dyadic_native_mask_recovery.md), proves that every valid-compiler shared-projection83 zero with dyadic q and W=0 has popcount(R)=3log₂(q)+2 and both native AND masks. The four binomial valuations confine any low-population escape to one tied case; the literal transport then forces a repeated maximal word whose low field digit contradicts the actual +4 mask. The representative argument permits internal subtraction borrows. Independent exact source expansions, polynomial identities, 292,571 nonexception valuation cases, 7,942 rotation examples (6,690 with borrows) and 21,336 inverse-population cases pass. Z=C is now typed, with Start present and End absent, but the field multiplier remains a difference of two rotations: synchronization and computation recovery are still open at this packet. No arithmetic source or universal bound changes.

The [dyadic negative-offset exclusion](Papers/research-wip/native-stream-queue/complete83_dyadic_negative_offset_exclusion.md), with [independent proof review](Papers/research-wip/native-stream-queue/review_complete83_dyadic_negative_offset_exclusion.md), uses the actual modified compiler layout to prove that q=2^t and u<t force W=2^u and X=2^R, restoring positive rho=U/H. On the proposed W=2^u−q branch, the scalar layout bounds first force Z>Dmask·J; two packed-index residue exclusions make the central binomial term the unique least-valuation term. The recovered population threshold then forces the native mask and Z≤Dmask·J, a contradiction. The proof retains the scalar counterexample to omitting the second valuation guard. Independent fresh coefficient, inverse-population and origin-bit checks pass normally and under optimized Python; no predecessor program or giant tuple is evaluated. At that stage the surviving sectors were non-dyadic even q and dyadic q with u≥t and W=0; the later zero-branch exclusion above now settles the dyadic sector. This conditional inverse leaves the universal 84-operation bound unchanged.

The [even-radix boundary](Papers/research-wip/native-stream-queue/complete83_even_radix_boundary.md), with [independent proof and arithmetic review](Papers/research-wip/native-stream-queue/review_complete83_even_radix_boundary.md), proves that every valid-slice shared-projection83 zero has even q: odd q makes the packed index even, contradicting R=3 mod4. The exact offset bounds then give X>2^(R−1), recover Y=M_r(X)/2 and reduce the cubed scale to four binomial terms modulo 2q³. A full positive parametric diagnostic at q=76, R=30,562,815, W=−28 and e=−540 shows that evenness and these scalar conditions do not restore H|U; its native AND checks explicitly fail and its fixed numerals are not certified compiler data. Fresh independent Legendre/Kummer, residue and truncation checks corroborate the proof without materializing huge witnesses or executing predecessor code. No source row or operation bound changes; actual valid-program soundness in the surviving sector remains open.

The [shared-projection83 scout](Papers/research-wip/native-stream-queue/complete83_shared_projection_scout.md), with [independent complete-source review](Papers/research-wip/native-stream-queue/review_complete83_shared_projection_scout.md), emits83=46M37A operations,18 positive witnesses and exact degree187 by supplying U in place of rho*(4a+3). The full all-ring forward identity and all83 live rows are proved; the conditional inverse requires (4a+3)|U. Its [positive-zero analysis](Papers/research-wip/native-stream-queue/complete83_shared_projection_math.md), with [independent mathematical review](Papers/research-wip/native-stream-queue/review_complete83_shared_projection_math.md), proves that every valid-slice zero still has input index v=u, but only the shifted power relation X-W=2^R-2^u. The missing divisibility is exactly the vanishing of their common offset e. All18 positive coordinates are parametrically constructed for an explicit scalar diagnostic with q16,R49023,W0,e=-512, cubed Y-scale and both binary masks; the numerals are not certified compiler data, so this is neither a rejected-input counterexample nor an improved universal bound. Fresh source/degree checks and the [scalar diagnostic receipt](Papers/research-wip/native-stream-queue/complete83_shared_projection_math.json) remain distinct from the symbolic huge-witness proof; root independently verifies all14 mathematical source pins and the scalar residues, valuations and masks. The valid-program nonzero-offset sector and ordinary-input language remain open.

The [affine input-coupling theorem](Papers/research-wip/native-stream-queue/complete83_affine_input_coupling.md), with [independent source and proof review](Papers/research-wip/native-stream-queue/review_complete83_affine_input_coupling.md), controls joint cancellation between delta and rho in independent-gamma83. For fixed integer coefficient polynomials P,Q,S on exactly71 bounded exterior values, a full positive zero satisfying P delta+Q rho=S with (P,Q) nonzero is canonical or has R²<8t+4+ceil(log2(23L²)). Thus the noncanonical ordinary inputs are explicitly bounded; if this cutoff is at most49², every such zero is canonical. The nonsquare Pell-conic eliminant proves the height bound without separately bounding the two input witnesses. The simultaneous-zero coefficient sector remains unrestricted. Fresh author/reviewer checks authenticate the unchanged83 rows, all71 exterior values and ten literal input rows, with exact coefficient identities and normal/optimized receipt equality. No relation is added for free, no completeness result or new circuit is claimed, and no universal bound changes.

The [BCH import and finite-coefficient review](Papers/research-wip/native-stream-queue/review_bch_ad52ef11e.md), with [independent bounded mathematical challenge](Papers/research-wip/native-stream-queue/review_bch_ad52ef11e_independent.md), reads752 selected immutable lines and all six adaptation text diffs atad52ef11e. It corrects an overbroad analytic inverse-law sentence, retains its global reading with the A=2πi counterexample in a numbered remark, and rebuilds the79-page combined PDF. The formal word-cut proof supplies exact rational coefficients; n!lcm(1,...,n) clears every degree-n denominator. Fresh word-selecting nilpotent matrices independently reproduce all126 words through degree6, while5,190 supplied rows pass denominator/schema checks. Fully supplied finite rational cutoff evaluation is decidable and supplies no unbounded halting representation or paid fixed-arity compiler. General Lie/PBW and convergence proofs, the Lean build, original papers, external attribution and degree7–12 numerator recomputation remain outside this review.

The [batch94B transseries placement review](Papers/research-wip/native-stream-queue/review_transseries_6132faa30.md) reads all three guide/attribute diffs and 2,767 explicitly scoped lines of the action-cone and modular-cusp packages at6132faa30. All45 archive members,43 exact placements and43 manifest entries are authenticated; a [separate fresh reauthentication](Papers/research-wip/native-stream-queue/reauth_transseries_6132faa30.md) checks the immutable records in862 checks. No correction was found in the selected interfaces. A computable proper-weight example shows that finite truncations, even with a computable size bound, need not admit uniform complete enumeration; this clarifies the source's retained effectivity questions. Analytic factor counts, finite wall counts and coefficient truncations supply no paid fixed-arity integer compiler. Full analytic proofs, external attribution, PDFs and supplied numerical programs remain outside this review.

The [batch-95 reciprocal review](Papers/research-wip/native-stream-queue/review_new_reciprocal_ddb36da6c.md) reads all four text diffs at ddb36da6c and 888 selected cited-interface lines. The notes retain the difference between a one-way interpretation and a canonical comparison, the same-parameter birthday condition, Con(ZFC) and the class sort; no new correction was found. A [separate metadata reauthentication](Papers/research-wip/native-stream-queue/reauth_new_reciprocal_ddb36da6c.md) verifies six diffs, 33 declared spans, unchanged label/bibliography inventories and all 25 label locators in 240 checks. PDFs are hashed only, and imported foundations and unread proofs remain outside certification. Single surreal representatives and fixed semantic formulas do not supply a finite ordinary-integer evaluator or improve the universal bound.

The [imported knot-report interface review](Papers/research-wip/native-stream-queue/review_unknot_interface_78333302d.md) reads both guides and four selected synthesis spans at78333302d, totaling546 lines with immutable byte records. It preserves the report's open quasi-polynomial target, validated one-component input requirement, UNKNOWN resource-limit outcome and separation of iteration counts from full costs. A total decidable finite-diagram predicate cannot itself be a universal halting target under a total computable reduction; an unbounded history/certificate family and its paid fixed-arity compiler would still be needed. A [separate independent check](Papers/research-wip/native-stream-queue/reauth_unknot_interface_78333302d.md) reauthenticates all six spans and verifies that conditional computability argument. It does not certify the recognizers or their external topology dependencies. Source code, six source archives, PDFs, benchmarks and unread report sections remain outside the review; no arithmetic bound changes.

The [batch-93 reciprocal and Lean-scope review](Papers/research-wip/native-stream-queue/review_reciprocal_c70ced0dd.md) reads all 18 textual diffs at c70ced0dd and b8bc36acc, plus selected cited interfaces and the actual Laurent-residue Lean declarations. The real-vector guide now repeats a≠0 in its rank-one image formula; a numbered Polish guide remark retains the old all-fields primitive-existence assertion and its counterexample in F₂((X)). The current characteristic-zero declaration scope is correct. A [fresh independent reauthentication](Papers/research-wip/native-stream-queue/reauth_reciprocal_c70ced0dd.md) verifies 27 changed-file records, 100 declared read spans and nine unchanged label/bibliography inventories in 1,121 checks; its broader parser resolves 37 new reference occurrences, including one uppercase Cref outside the original collector's 36-occurrence extraction. PDFs are authenticated as bytes only. Complete manuscript proofs, imported forcing/classification results and historical builds remain outside scope; these interfaces provide no paid finite integer compiler or changed universal bound.

The [surreal-foundations Part IX review](Papers/research-wip/native-stream-queue/review_surreal_foundations_abba38172.md) reads the complete 392-line guide diff and 4,010 selected article lines at abba38172, including interpretation, canonical-reduct and class-domain interfaces. It authenticates two archives with 12 members, five ancillary placements and 113 source-label locators. Two corrections are retained in numbered article remarks: the general persistence lemma needs an effective source axiom set and computable translation, and the delivered sources have 59/54 labels rather than 76/70. A [fresh independent reauthentication](Papers/research-wip/native-stream-queue/reauth_surreal_foundations_abba38172.md) checks the immutable records and separately challenges the corrected persistence argument. The edited 212-page PDF was rebuilt directly in three passes, with 525 unique labels, all 1,100 references and 129 citation occurrences resolved, and no warnings or bad boxes; both correction pages were visually inspected. Imported sign, Hahn, class-forcing and incompleteness foundations and unread proof sections remain outside certification. The semantic interpretations supply no paid finite ordinary-integer compiler or improved universal bound.

The [Mellin–Borel/Stokes placement review](Papers/research-wip/native-stream-queue/review_mellin_stokes_placement_05304d5ec.md) authenticates all 20 changed paths at 05304d5ec: 16 placed files exactly match 18 archive members, with both retired checksum ledgers verified. It reads all 241 modified-guide diff lines, 466 delivered guide/review lines and 978 selected manuscript lines. Conditional finite reflection/Vandermonde, selected inverse and ramification interfaces pass; the guide now repeats the reflection domain (0,1), retaining its earlier broad phrase and excluded a=0 input in a numbered remark. A [separate fresh reauthentication](Papers/research-wip/native-stream-queue/reauth_cyclotomic_mellin_reviews.md) of this and the cyclotomic review checks 68 blob records, 23 diffs, 35 spans and their archive/placement records without executing either collector. Full Mellin contour proofs, external conjecture/priority claims, PDFs and supplied numerical programs remain unreviewed. Finite phase counts and analytic exponential actions do not provide a paid ordinary-integer compiler or change the universal bound.

The [cyclotomic directional-correction review](Papers/research-wip/native-stream-queue/review_cyclotomic_7389d7de4.md) reads all three textual diffs at 7389d7de4, the full new counterexample and its 497-line Borel source, plus bounded moving-parameter interfaces. The pole-free positive and diagonal rays have different convergent sums; the contour sign and nonvanishing proof pass. General rotation and inverse assertions remain conjectural. The only new defect is a missing exponent in the positive-ray majorant, corrected with its old false identity and counterexample retained in Remark 36.17. Direct three-pass compilation of the edited monograph and installed index processing give 412 pages, 1,129 unique labels and 2,043 resolved references with Libertinus fonts and no bad boxes; the generic manual-index reminder remains, while index stability and PDF page 320 were checked. Full Mellin proofs, unrelated manuscript claims and historical numerical/validator evidence remain outside scope. No finite integer compiler or arithmetic-bound improvement follows.

The [Polish arithmetic Parts XVI–XVII publication review](Papers/research-wip/native-stream-queue/review_polish_borel_9a8894d0a.md) reads the full 608-line guide diff and 3,407 selected article lines at 9a8894d0a. It authenticates 17 archive members, nine placements, 126 source labels and 3,793 references among 1,344 unique labels. The guide now restores a≠0 for the rank-one kernel/image, θ>0 for the ring obstruction, and nonzero/nonatomic hypotheses for the zero-dual obstruction; numbered remarks retain all omitted-condition claims and concrete counterexamples. The article already includes those hypotheses. A [separate fresh reauthentication](Papers/research-wip/native-stream-queue/reauth_two_publication_reviews.md) reproduces both this review's and the definable-surreal review's immutable records in 1,175 checks. Borel classification and summability remain semantic interfaces; effective flag/cutoff extraction and a paid finite integer compiler are open. Full proofs, external dependencies, PDFs and supplied diagnostics are outside this scoped review.

The [definable-surreal Parts II–III publication review](Papers/research-wip/native-stream-queue/review_definable_publication_c7d65e30b.md) reads the complete 388-line guide diff and 3,138 selected article lines at c7d65e30b, authenticates 17 archive members and seven exact placements, and maps 198 source labels. An independent fresh checker reproduces the immutable records and 820 references; current corrections preserve 346 labels and resolve 823 references. The article now completes two notation renames and distinguishes proved Levy-level preservation from source 06's proposed length bound, retaining the original summary/ledger wording and credited Question 42.14. Direct three-pass no-shell-escape compilation gives 160 pages without warnings or bad boxes; four changed PDF pages were visually checked. Set-sized certificates, ordinal-valued codes, infinite supports and definability formulas supply no paid finite ordinary-integer evaluator. Full normal-form/forcing proofs, external dependencies and delivered-program execution remain outside scope.

The [batch92 reciprocal-note review](Papers/research-wip/native-stream-queue/review_reciprocal_9bffd43d5.md) reads all16 changed text diffs (390 raw lines) across ten reports at9bffd43d5, plus37 selected source spans (1,619 lines counting overlap). It authenticates48 before/after blobs, unchanged label/bibliography sequences in eight articles,47 explicit label references and three links; root independently rechecks these and both publication snapshots. The CSF note now retains nonzero rational-vector-space exponents; new Remark3.5 preserves the broader subgroup wording and refutes its positive-character classification by t→−t on the Laurent-series field. Both guides state the exponent hypotheses, and the SSE guide restores countability while retaining its original summary as an omitted cited-theorem hypothesis, without asserting the uncountable extension false. The edited CSF PDF rebuilds directly in three no-shell-escape passes to32 pages, with71 unique labels,129 resolved references,29 citations and no warnings or bad boxes; PDF page13 was visually checked. Forward summability remains distinct from invertibility; the selected game and integer-part interfaces give no paid compiler saving. External references, full manuscript proofs and historical program execution remain unreviewed.

The [six-archive foundations and reversion intake](Papers/research-wip/native-stream-queue/review_new_foundations_f300069cf.md) authenticates all75 regular members at their actual arrivals: foundations at ec91f8c7c, two reversion archives at516049bf9 and the Stokes pair atf300069cf. Complete guides/status/abstracts and selected birthday/graph and finite-action interfaces total2,548 read lines. Root independently authenticates all archive/member/read-span pins and the five complete checksum ledgers. The two foundations suggest a conditional comparison between quotient birthday and native birthday precedence, but complete round-trip proofs remain unread; ordinal-length storage and universal subset tests are not a paid ordinary-integer evaluator. Finite action bounds give growing finite enumeration, not fixed cost. Remaining bodies, external theorems, PDFs, supplied programs and analytic completion claims are explicitly outside this intake. The complex-transseries placement commit itself remains unreviewed. No universal arithmetic bound changes.

The [batch91 reciprocal-note review](Papers/research-wip/native-stream-queue/review_reciprocal_1fdcaf5a6.md) reads all13 changed text diffs at1fdcaf5a6 and27 exact interface/instruction spans. It verifies the same15-equation POWER system and the separate containment lemma across the CDC and group reports, exposing their incorrect exhaustive shared-result summaries and stale one-result tally. The current articles and guides name both results without claiming an exhaustive count; GTS Remark1.1 retains and refutes all former phrases, and CDC retains its sentence with the same refutation/pointer. Root independently authenticates all38 before/after blobs,19 diffs,27 spans and24 named targets. Edited CDC/GTS sources rebuild directly in three no-shell-escape passes to742/186 pages; PDF pages646/24 were visually checked. All current1,940/464 labels (including optional-type labels) and local references/citations resolve, with no overfull boxes; one/three underfull messages remain in untouched text, and CDC reports disabled shell escape. The review's earlier1,924 CDC count explicitly counts literal untyped labels only. Imported Pell/physical simulations, full DAGs and historical execution remain qualified. No paid universal arithmetic bound changes.

The [Polish arithmetic Parts XIII–XV review](Papers/research-wip/native-stream-queue/review_polish_thresholds_4af6f191d.md) reads the full637-line guide diff and3,776 selected article lines at4af6f191d. The inspected one-real-dimensional normal form, exponent-group obstruction, division-plus-one-root argument and finite/infinite rational-rank Levi-Civita inverse chains pass with their hypotheses. Root independently authenticates changed/parent bytes, both diffs,13 article spans,28 archive members and16 unchanged placements;175 source labels are retained among1,156 total, with3,235 references resolved. Continuous partial subtraction, uncountability, algebraic-real coefficients and left-finite supports are substantive conditions. Earlier group completion/classification and external descriptive-set/defectless/QE results remain imported; the complete body mapping, unread refinements, PDF and packaged diagnostics are not certified. Fixed-modulus additive QE and topological dimension do not supply variable multiplication or a paid finite integer evaluator. The effective inverse input model remains an open question, and no universal arithmetic bound changes.

The [commuting-action and Replacement publication review](Papers/research-wip/native-stream-queue/review_naming_publication_8a7f289b8.md) reads the complete630-line guide and1,461-line article diffs at8a7f289b8, with exact926-line normalized source-body preservation. The component/profile, commuting staircase, definable-kernel, uniform-evaluator and fixed-action forcing proofs pass within the stated foundations. Root independently authenticates all primary/parent blobs, raw diffs and24 new-side spans, eight archive members, five unchanged placements at three checkpoints and61 source labels among146 total. A uniform named evaluator and a pure word-selector parameter are definability interfaces without a computability or finite arithmetic-cost requirement. Infinite staircase membership may carry an arbitrary set; finite plotted windows do not compile it. The imported group-existence example remains explicitly unverified, and older graded-level dependencies, external attribution and PDF/execution claims stay outside scope. No paid ordinary-integer compiler or universal-bound change follows.

The [signal publication mathematical-interface review](Papers/research-wip/native-stream-queue/review_signal_math_61c9e3eb2.md) challenges26 exact article spans (3,808 lines) at61c9e3eb2. The order-two periodic sign compiler, local matrix certificate, section invertibility, counter-encoding margins and30D instruction clock, and inspected clipping/POWER reductions pass within their recorded scope. “One witness” means one unique tuple where the explicit ledger says so. Five live signals simulate each fixed counter program on all encoded inputs, but the trace arity grows with its horizon; the later constant-witness formulas precompile a different finite acceptance table for each horizon. The missing paid varying-table/history compiler prevents a universal-bound claim. The attained strict-test error remains refuted, and incomplete chronologies, the missing terminal audit/Gaussian proof, external Pell results and unread source proofs remain qualified. No physical simulator, archived DAG or frozen helper was executed.

The [signal Parts IX–XIII publication review](Papers/research-wip/native-stream-queue/review_signal_publication_61c9e3eb2.md) authenticates all1,568 placed files against fifteen original archives and their immediate parent, maps842 delivered labels into1,663 total labels, and records exact guide/editorial read boundaries at61c9e3eb2. Root freshly reauthenticates all3,311 inherited archive-member pins,103 TeX-member pins, all placements, changed/parent blobs and recorded reading spans. The current guide/article replace five misleading scalar-witness summaries with “witness tuple” (the ledger has4A+Gamma coordinates) and correct “three other archives” to five; the immutable review retains both findings. Three direct no-shell-escape pdflatex passes rebuild the edited673-page report, with1,663 labels,3,076 resolved references and473 resolved citations. There are no warnings or overfull boxes; eight underfull messages concern untouched provenance-table/bibliography text. PDF page362 was visually checked. Delivered programs, full manuscript proofs and archived arithmetic DAGs were not replayed; the companion mathematical review states the precise remaining compiler boundaries.

The [adaptive-box and expected-query publication review](Papers/research-wip/native-stream-queue/review_box_publication_721cf8196.md) reads the complete guide diff and 2,375 precisely scoped TeX lines at 721cf8196. It authenticates 23 archive members and 13 placements, checks 199 delivered labels and the selected adaptive-extension and deterministic expected-cost proofs, and preserves two findings. The current report refutes the newly overstated Q9 open range: for finite n>=1, q>=2 and t dividing m above floor(m/q), the legal and blind optima are m/(qt), attained by zero-query guesses at one shared box. Remark 15.2 retains the wrong sentence and its counterexample. The unbraced indicator in Theorem 65.3 is repaired. The edited article rebuilds in three direct no-shell-escape pdflatex passes to 144 pages, with 335 unique labels, resolved references/citations and no bad boxes; PDF pages 29 and 131 were visually checked. The only build warning reports disabled shell escape. Unread Fourier/limit proofs, external attribution and packaged execution remain outside the immutable review; no paid universal bound changes.

The [two inline reversal129 sources](Papers/research-wip/native-stream-queue/native_binary_reversal_inline129.md), with [independent full-polynomial review](Papers/research-wip/native-stream-queue/review_native_binary_reversal_inline129.md), eliminate defined positive witnesses from reversal130. Both cost129=66M+63A producers. Inlining Ahat=D+1 gives47 witnesses,33 equations and a complete227-operation degree40 polynomial; also substituting P=(2q-1)J+1 gives46 witnesses,32 equations and224 operations at degree52. Both restored coordinates are positive on every remaining positive assignment, including q=1 before the input equation, and uniquely restore all parent positive zeros. The reviewer independently checks every129 retained register value, every residual, deleted residuals identically zero, and full parent-polynomial substitution identities; expansions have411/1,207 terms. All rows and ports are live. Fresh author/reviewer normal and optimized exact checks pass before commitment, with2,035 outer words per author variant and1,296 positive restoration assignments plus1,012 independently checked words. No full native Pell zero tuple is materialized. The explicit padded-width interface and native AND remain; these component savings do not lower the universal84/187 or85/155 frontier.

The [complete padded binary reversal130](Papers/research-wip/native-stream-queue/native_binary_reversal130.md), with [independent full-source review](Papers/research-wip/native-stream-queue/review_native_binary_reversal130.md), represents exactly q=2^n, n>=2, 0<x<q and z=rev_n(x) in fixed arity. It pays 130=66M+64A producer operations, 48 positive witnesses and 34 equations; its complete single polynomial costs 231=100M+131A and has exact degree40. A proved raw-geometry bootstrap at J>=5 permits B=2q and removes one product; population synchronizes both repunits with the external width. The reversed mask and positive-residue quotient retain all-ones and zero-quotient cases. The independent checker reconstructs all130 rows and34 residuals and expands the full polynomial to362 monomials with a unique degree40 leader. Fresh author/reviewer normal and optimized checks pass before commitment, with8,177/2,035 outer word cases and five partial Pell prototypes; no full native Pell zero tuple was materialized. This is padded reversal with an explicit width, not canonical-length normalization. The two native kernels and every bound are charged. The Hadamard connection still uses AND in its loaders and has no emitted cheaper paired source; the universal84/187 and85/155 frontier is unchanged.

The [finite-word skew Hadamard scout](Papers/research-wip/native-stream-queue/finite_word_hadamard_skew.md), with [independent exact-source review](Papers/research-wip/native-stream-queue/review_finite_word_hadamard_skew.md), proves a carry-free binary packing: exponents n*i+(n−1)*(n−1−j) are all distinct, and the band starting at (n−1)^2 contains exactly x AND y. For each externally fixed n≥2, all four loaders and bit guards are paid: 14n producer operations, 2n+4 positive witnesses, and a complete degree-four SOS costing 18n+14 with fixed numerals. A second emitted family pays to construct all derived numerals from 1 and 2. The ten arrays receive full independent polynomial/loader/guard/ledger checks (994 rows, 7,080 expanded terms), 2,856 positive zeros and 22,848 perturbation rejections. Root's fresh author/reviewer normal and optimized checks pass before commitment. The conditional eleven-operation extraction still assumes synchronized powers, variable spacing and reversal; concrete omitted-condition aliases and the necessary positive output domain are retained. Direct per-bit multiplication is a simpler fixed-width baseline. This is a candidate algebraic ingredient, not a fixed-arity unbounded compiler or a change to the universal frontier.

The [definable-surreal-operations review](Papers/research-wip/native-stream-queue/review_definable_operations_de37a66d1.md) authenticates all four archive members at de37a66d1 and reviews 2,225 selected TeX lines plus both guides. The read coding, support and enriched-language interfaces are coherent relative to their imported foundations; Levy-hierarchy definability and set-sized evaluation tables do not supply finite integer evaluators. Two independent boundary arguments show why the omnific square-ratio order test fails over ordinary integers and why a total effective decoder with a decidable zero test cannot handle all computable order presentations. Neither is attributed as an erroneous source claim. Unread proofs, the PDF/build and external foundations remain outside scope. Finite-word Hadamard multiplication is a concrete next target, with representation validity and loading still charged; no universal arithmetic bound changes.

The [CA publication review](Papers/research-wip/native-stream-queue/review_ca_publication_4cabe3899.md) reads the full changed guide/article text at 4cabe3899, verifies both normalized manuscript bodies and literal abstracts, all 233 ancillary mappings and the 317-to-407 label transfer with 620 resolved references. The two-scale selection, same-anchor uniqueness, signed corridor boundaries, shorter triple recognition and unchanged-rule 6b−1 support refinement pass the bounded mathematical challenge. Root independently authenticates all changed files, diffs, 508 archive members and 233 mappings. The radius-two 428-table/423-collision execution, PDF build, older source universality and new paid arithmetic evaluators remain outside this review. Smaller sufficient CA radii do not change the universal polynomial frontier.

The [catalogue review](Papers/research-wip/native-stream-queue/review_catalogue_cd514f61b.md) reads all fourteen changed text diffs at cd514f61b and preserves four findings with the original wording: the missing completed A196460 report/count, a reversed ant cost comparison across different grammars, the lost union-size and universal-expansion qualifications for Replacement, and the lost almost-sure/noncomputability qualifications for hat surplus. The current catalogue corrects all four and retains the precise fixed-table versus exact-sector scope of A196460. Root reauthenticates sixteen changed files and ten supporting reads, verifies all 192 current entries against an independent directory inventory (73 generating-function reports, 65 OEIS), and rebuilds the edited manifest directly with three no-shell-escape pdflatex passes. The 70-page PDF has no final warnings or bad boxes; pages 1, 10, 56 and 69 were visually checked. This review does not certify every report or lower a universal operation bound.

The [Borel/Hilbert placement review](Papers/research-wip/native-stream-queue/review_polish_borel_placement_5e4d8eed8.md) authenticates all nine added files (43,062 bytes) against seventeen regular archive members at 5e4d8eed8. Both retired archives equal their arrival bytes, and the host README, article and PDF are unchanged. Parts XVI–XVII are prospective publication destinations at that revision. The earlier five-guide intake remains the mathematical read boundary; ancillary placement adds no proof certification or paid integer compiler.

The [definability/commuting-action placement review](Papers/research-wip/native-stream-queue/review_definability_placement_47a77daba.md) authenticates all twelve added files (201,068 bytes) against 25 regular archive members at 47a77daba. All four retired ZIPs equal their arrival bytes. Both hosts retain unchanged guides, articles and PDFs, so the proposed new parts are not yet integrated at that revision. Earlier guide-only and selected-operation-proof reviews retain their exact boundaries; this placement adds no arithmetic compiler claim.

The [chronological matrix publication review](Papers/research-wip/native-stream-queue/review_matrix_publication_b93c4a0b5.md) reads both complete text diffs at b93c4a0b5 and challenges the new Part VI proof relative to its declared Pell/group interfaces. It checks the normalized body, appendices and bibliography, 388-to-463 label preservation, 842 references, all 44 placed files and eleven copied dependency pins. Fresh reconstruction of 97 affine maps confirms the carry bounds, including the optional 2^103 threshold. Root independently authenticates 68 archive members, all placements/dependencies and changed source/read-span hashes. The fixed fixture retains 184,016 operations, 41,309 positive witnesses and exact degree 12; its arbitrary-program compiler remains unimplemented. The PDF is hashed only and the earlier full-DAG audit is inherited rather than rerun. No universal frontier changes.

The [complex-transseries guide intake](Papers/research-wip/native-stream-queue/review_complex_transseries_bd1de458b.md) authenticates 37 members in three archives at bd1de458b and reads eleven complete guide/status/provenance files (626 lines). Root independently checks all archive/member bytes, three complete internal checksum ledgers and eleven read-span hashes. The stated selected-sheet radius, q-cusp inversion and phase-precision results retain their hypotheses and remain manuscript claims; the scientific bodies, numerical outcomes, PDFs and alleged prior-gap closures are not certified by this intake. The suggested transseries route supplies no paid fixed-arity integer compiler.

The [sandpile Part XXI publication review](Papers/research-wip/native-stream-queue/review_sandpile_publication_fb2287290.md) reads both complete publication diffs at fb2287290 and preserves all four event/domain distinctions. It authenticates 320 archive members and 185 placed files, retains all 1,672 old labels among 1,940, and checks 212 displayed mathematical blocks plus the exact duplicated-section changes. Root independently authenticates all source/placement/parent bytes and full raw-diff spans. The bounded proof challenge checks least action, chronological count-before-carry reasoning, shell faces and both capacity bounds. The scalar-code real-witness obstruction follows from infinitude and coinfinitude without a hardness assumption. The four degree-18 costs 11,469/14,778/17,275/14,571 remain inherited audited counts; old DAGs are not replayed. Physical simulations, Cairns-source corrections and the fully charged machine-to-physical compiler remain separately qualified. This is no construction below 84 operations or proof of global minimality.

The [Polish-report placement check](Papers/research-wip/native-stream-queue/review_polish_placement_e24ce2ce0.md) authenticates all sixteen ancillary files at e24ce2ce0 against28 regular members of the three original archives. The retired ZIPs match their arrival bytes; the host README, article and PDF remain unchanged, with Parts I–XII still the full heading list. Parts XIII–XV are prospective at that revision. Root independently rechecks all placed/member/primary bytes. The earlier guide intake remains the mathematical read boundary, with no new proof certification or paid compiler bound.

The [OEIS publication review](Papers/research-wip/native-stream-queue/review_oeis_publication_9f924ac47.md) confirms that9f924ac47 integrates both main manuscripts, resolving the earlier placement gap. All65+61 original labels survive among135 unique labels;242 internal references,285 delivery-map rows and286 listed paths check. The full928-line guide and2169-line article diff were read. Exact finite-sector bounds remain distinct from fixed-order logarithmic/inverse expansions, and the clipping-table polynomial still depends on its entire fixed table. Root rechecks immutable bytes,101 read spans, label maps, unchanged ancillary files and embedded predecessor copies. One Git-ignore guidance error was corrected separately atf0c56034c; the immutable review retains the original finding. Analytic proofs, builds and external attribution are not newly certified.

The [hat/box placement check](Papers/research-wip/native-stream-queue/review_hat_placement_e38f368c2.md) authenticates all thirteen added files and149407 bytes at e38f368c2 against23 original archive members. The host README, article and PDF remain unchanged: the proposed Parts III–IV have ancillary placement only at this checkpoint. Earlier threshold-proof and guide-intake scopes remain distinct. No supplied program ran, no new mathematical claim is certified by byte matching, and no paid compiler bound changes.

The [five-guide intake](Papers/research-wip/native-stream-queue/review_five_arrivals_2faa3b37a.md) at2faa3b37a authenticates five archives and38 regular members, and reads all468 lines of their primary guides. Borel summability, Hilbert-order rigidity, commuting named actions and two definable-surreal reports retain their analytic, transfinite, parameter and evaluator hypotheses. The guides supply no new paid ordinary-integer compiler; the manuscript bodies and proof audits remain unread in this packet. Stored tests, PDF/build claims, external attribution and claimed resolutions of prior questions are not certified by guide intake.

The [batch90 reciprocal-note review](Papers/research-wip/native-stream-queue/review_batch90_reciprocal_e50dde15b.md) reads all 23 text diffs at e50dde15b across thirteen reports, authenticates all 33 changed files and checks 128 raw/normalized read spans. All 5223 article labels retain their ordered sequences; 46 cited label strings and eleven relative links resolve. Selected source readings preserve finite actual atom kernels, uniform named-action languages, positive-dimensional class manifolds, specified class Replacement and the single-standard-system-oracle boundary. No concrete correction is requested. Ten PDFs are hash-only; external Glazer premises, builds and unread proofs remain unverified. The new comparisons provide no paid ordinary-integer compiler or arithmetic-bound change.

The [OEIS placement review](Papers/research-wip/native-stream-queue/review_oeis_placement_ec8ae3dc7.md) authenticates all285 files atec8ae3dc7 against760 original members. The new host article and guide reproduce the first release; the second release has ancillary proof/evidence placement, with its main811-line article and172-line guide unintegrated. The inspected clipping-table theorem allows unbounded positive inputs but fixes the entire finite table in its coefficients; its zero/one-witness classification does not give a uniform paid compiler as the table grows. Root checks all member, placed-file and read-span hashes. The later sharp-uniform analytic proof, stored checks, PDF builds and external attributions remain unverified.

The [batch91 ancillary placement review](Papers/research-wip/native-stream-queue/review_batch91_placements_22a8ca89e.md) authenticates2030 added files and42954437 bytes atb0a536b63/d750d98dd/22a8ca89e against the original24 archives. The22 retired ZIPs supply sandpile, signal/gap, matrix and CA evidence; all eight host article/guide blobs remain unchanged, so these commits do not integrate the new main manuscripts. Fresh normal/optimized receipts are identical. The earlier mathematical reviews retain their exact scopes; byte placement adds no proof certification or arithmetic bound. The subsequent OEIS publication is reviewed separately.

The [batch90 placement review](Papers/research-wip/native-stream-queue/review_batch90_placement_12076b2e8.md)
authenticates all32 added files against the53 pinned archive members at
**12076b2e8**. Only the new Cantor-subfields report receives its article and
guide; the other five manuscripts have ancillary evidence placed, with
all eight existing host article/guide files unchanged. Thus Polish PartX
is present, while the proposed PartsXI–XII and other listed integrations
remain pending at that revision. Root repeats the exact placement receipt
in normal and optimized modes. No mathematical read scope is enlarged by
byte equality. A [later five-archive intake](Papers/research-wip/native-stream-queue/review_latest_five_9dc8db274.md)
at **9dc8db274** reads436 lines across the five primary READMEs and pins
all42 members; exponent/rank topology, one-dimensional classification and
game-query claims remain distinct from a paid integer compiler. Manuscript
bodies in this latest intake are unreviewed.

The [seven-report reciprocal-note review](Papers/research-wip/native-stream-queue/review_reciprocal_fc1ad4275.md)
covers all fourteen text diffs at **fc1ad4275**. All3359 labels in the seven
articles remain identical and all54 introduced label references resolve.
The notes preserve the expanded-Separation, inherited-topology,
set-versus-class and pure-set-versus-atom-model distinctions; the external
localized-choice interface remains explicitly unreviewed. Exact old/new
blobs, diff hashes and selected target-theorem read spans are recorded.
PDFs were authenticated only. No finite arithmetic compiler or operation
bound follows from these reciprocal notes.

The [PartX publication and six-archive intake review](Papers/research-wip/native-stream-queue/review_polish_partx_c9bc70d8f.md)
confirms that the missing Presburger PartX is now written at **c9bc70d8f**.
The full new guide and entire article diff were read; all708 prior labels
survive among784 current labels, including all55 delivered source16 labels.
The rational-product, additive-language and inherited-topology hypotheses
remain explicit. Effective pivot computation and inverse-row cost remain
questions, with no finite paid Diophantine compiler in the text read.
Six new archives at **a162e4386** have53 authenticated members; all seven
delivery/code READMEs were read, with additional selected local-geometric-code
sections. That route assumes an existing beta code and its bounded universal
recurrence; conversion to ordinary exponentiation and general code construction
remain separate obligations. Root independently rechecked all publication
blobs, diff hashes, label transfers and archive member hashes. Unread proofs,
PDF layout and stored finite test results are not promoted to reviewed
evidence. The new topology archive's partial-subtraction completion criterion
is routed for later proof review. This resolves the older revision-specific
PartX gap without changing the arithmetic bounds.

The [batch89 follow-up review](Papers/research-wip/native-stream-queue/review_batch89_remaining_writes_e3e58a882.md)
confirms that global-choice PartXV and cuts/choiceless PartsVI–VII are now
present at193e2e942/e3e58a882. All prior labels survive and all47/42/52
original manuscript labels are included. The [root corrections](Papers/research-wip/native-stream-queue/review_batch89_topology_corrections.md)
fix two source-label counts and restore omitted hypotheses in a README
summary. The exact corrected source patch leaves all labels and theorem
statements unchanged; PDFs were authenticated but not rebuilt. Presburger
PartX remains absent at the checked merge. The actual central statements
read retain their important scope limits, and no finite paid Diophantine
compiler was found. These findings replace only the three resolved
placement gaps in the older revision-specific review below.

The [later publication review](Papers/research-wip/native-stream-queue/review_report_publications_aa9a7ec80.md)
now confirms the actual arithmetic PartsVI–VIII and ant PartsII–IV at
85ea6145d/119a1325d. Their checked domains, candidate identities and cost
conventions agree with the frozen evidence; one README table-description
error is corrected. The six reciprocal-note text deltas preserve all
1672/732/266 article labels. Batch89 still omits four advertised topology
manuscript integrations at23adb85f9 andaa9a7ec80; the later naming write
repairs its own replay documentation but references those absent Parts.
Root rechecked all21 placed byte copies and six unchanged article/guide
blobs. Exact read scopes and remaining proof dependencies are explicit.
The universal84 bound and unresolved independent-gamma83 status remain.

The [three-commit publication review](Papers/research-wip/native-stream-queue/review_report_publications_83926d574.md)
covers upstream through83926d574 with exact textual read scopes. All616
new arithmetic/ant evidence files match prior archive members, but the
promised manuscript parts and updated main guides are absent at that
revision. The Polish-arithmetic PartsVI–IX preserve their stated scope
limits, including the unreviewed ATR0 claim; no finite paid compiler was
found. Root independently rechecked all616 byte mappings and the recorded
Polish read spans. These arrivals do not change the84-operation bound.

The [later reciprocal-note diff](Papers/research-wip/native-stream-queue/review_batch87_reciprocal_notes_8d7d03c3e.md)
covers all eight changed text diffs through2dd07f282.
All708/236/553 article labels are unchanged and356 cited formalization
labels resolve. The notes clarify source relationships and hypotheses;
no finite paid compiler or arithmetic-bound change is introduced.

The [independent-gamma83 scout](Papers/research-wip/native-stream-queue/complete83_independent_gamma_scout.md)
removes the private main/input quotient sum from the actual84 source,
giving **83=47M+36A,18 positive witnesses, exact degree187**. Its
**ordinary-input language remains unresolved**. The complete signed
pullback preserves every parent positive zero, while an exact two-branch
Pell/order criterion characterizes the remaining input fiber. Infinitely
many full same-input zeros defeat the literal positive inverse without
showing a falsely accepted input. Native rank and the original bound
remain present, so the other refuted candidates below do not settle
this candidate. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_independent_gamma_scout.md)
and fresh normal/optimized receipts check the full source and criterion.
The established universal minimum remains **84 operations**.

The [input-witness power gap](Papers/research-wip/native-stream-queue/complete83_input_witness_power_gap.md)
sharpens the unresolved83 dichotomy: every noncanonical full positive zero
has both delta and rho greater than c^(L-1), where L=floor(A*u/R)>=55.
Canonical zeros instead have delta<c/Delta and rho<gamma<c. Thus either
witness bound at c^54 suffices for a positive parent84 inverse. The
[independent review](Papers/research-wip/native-stream-queue/review_complete83_input_witness_power_gap.md) checks
full-zero premises, both strict inequalities and all twenty source cuts;
normal/optimized replays pass. These bounds are not imposed by the circuit,
and same-input noncanonical zeros already exceed them. The83 language
remains unresolved; variable powers here are mathematical estimates only.

The [input-quotient dichotomy](Papers/research-wip/native-stream-queue/complete83_input_quotient_dichotomy.md)
classifies every full positive independent-gamma83 zero: the literal
parent-restorable branch has rho<gamma<c, and every other completion has
rho>c>gamma. Only the first branch has the intended input Pell index u;
noncanonical even/odd indices are at least A*u / u+2Delta. The
[independent review](Papers/research-wip/native-stream-queue/review_complete83_input_quotient_dichotomy.md)
checks the complete source mapping and noncircular native proof. Normal and
optimized replays, 2,300 additional threshold cases and 608,850 fresh residue
checks pass. The upper branch includes accepted same-input completions,
so neither a false input nor a new universal bound is established.

The [sparse-marker obstruction](Papers/research-wip/native-stream-queue/complete83_sparse_marker_obstruction.md)
excludes the root-gap80 outer family from independent-gamma83: no positive
zero on authentic compiler numerals has Z=1, F=4 and W=2^(2d*x+b), even
after changing its input Pell witnesses. On the full half-binomial curve,
the main congruence forces X=2^R; the actual raw compiler field then excludes
F=4 for every dyadic rotation. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_sparse_marker_obstruction.md)
checks the unchanged 83-gate source and both proofs. Normal/optimized replays,
512 additional curve points and 5,243 fresh local rotation checks pass.
This is a family obstruction; the full 83-operation language remains open.

The [main-root-gap80 chart](Papers/research-wip/native-stream-queue/complete80_main_root_gap_collapse.md)
replaces five main-root producers by one positive root-gap addition, giving
**80=45M+35A**,18 positive witnesses and exact degree207. It is refuted:
**every positive input** has a full positive zero on each authentic fixed
compiler slice. An arbitrary-large-X half-binomial construction solves
transport while retaining both ratio bounds and the first-index/input/
auxiliary factors. The [independent review](Papers/research-wip/native-stream-queue/review_complete80_main_root_gap_collapse.md)
checks the all-input construction, all80 rows,80 additional whole-source
maps and four complete degree expansions; normal/optimized receipts pass.
This chart drops the main exponent congruence and is distinct from the
unresolved independent-gamma83. The universal bound remains84.

The [signed-quotient domain theorem](Papers/research-wip/native-stream-queue/complete84_signed_quotient_soundness_scout.md) and [independent review](Papers/research-wip/native-stream-queue/review_complete84_signed_quotient_soundness.md) close the signed-T compiler gap on the **entire valid inherited numeral recipe**: every zero with only T allowed signed already has T>0 at the same tuple. Odd-R ratio bounds recover the power and half-binomial values without auxiliary positivity; their population threshold recovers the actual masks, which force R≡3 mod4. Both unsquared auxiliary congruences then remove the possible parity twist and force V,T>0. Simultaneous f/T sign symmetry likewise forces f>0 when only f was allowed signed. This strengthens domain control without changing the84-row source. It does not apply to arbitrary masks or merely local Pell-component tuples; the earlier rational scout's local negative-root example remains outside the full source.

The [rational-root boundary scout](Papers/research-wip/native-stream-queue/complete84_rational_root_scout.md) and [independent challenge](Papers/research-wip/native-stream-queue/review_complete84_rational_root_scout.md) show why the all91 obstruction is specifically polynomial: one fixed quotient of integer polynomials in those values reconstructs f at every original positive zero. Its denominator has no pole on the full positive supplied-port domain. Squaring gives an integral reconstructed root whenever the denominator is nonzero, but does not settle its positive sign under all native constraints. An explicit negative-root local example is not a full native tuple. A fully paid21=13M+8A local elimination schedule and the distinct whole-output resultant are recorded, with no complete compiler, witness reduction or gate-saving claim. Fresh exact source/algebra receipts agree in normal and optimized modes.

The [full independent-boundary root theorem](Papers/research-wip/native-stream-queue/complete84_full_independent_root_absorption.md) and [independent review](Papers/research-wip/native-stream-queue/review_complete84_full_independent_root_absorption.md) extend the fixed-polynomial obstruction to **all91 existing f-independent values (67 computed,24 supplied)**, adding the actual quotient T, ordinate y and computed y² to the earlier88. Every fixed integer-polynomial replacement f=G has finite whole ordinary-positive-input projection on a valid fixed compiler slice. The proof excludes zero G before decoding and restores signs by changing both f and T. It specializes the actual auxiliary conic first: a nonzero resultant bounds T, while an identically zero resultant gives a rational88 expression whose nonsquare quadratic bounds i. Both branches have explicit cutoffs. Fresh author and independent source/algebra checks pass in normal and optimized modes; the84-operation source and its bound are unchanged. This is a fixed-substitution theorem, not a global arithmetic lower bound.

The [multiplier-dependent strong-root theorem](Papers/research-wip/native-stream-queue/complete84_multiplier_dependent_root_absorption.md)
extends the polynomial substitution obstruction to all88 values independent
of f,T,y_aux, including i and its two computed products. For fixed G of degree
t and coefficient norm L>=1, every substituted zero satisfies
**G!=0 and 2d*x+b<R<c<max(12t,5)+1+ceil(log2(L^2+2))**.
Fixing the old85 values produces an integer polynomial in i; a nonzero
strong-norm polynomial gives a Cauchy bound that conflicts with i>c^(c-1).
The signed f/T map and zero-f exclusion retain their precise earlier domains.
The [independent review](Papers/research-wip/native-stream-queue/review_complete84_multiplier_dependent_root_absorption.md)
checks all84 source rows, all88 argument weights, complete sign/zero identities
and the quantified root bound. Fresh normal/optimized checks pass. The whole
input projection is finite on this fixed-polynomial interface; universal84 is unchanged.

The [strong-root substitution theorem](Papers/research-wip/native-stream-queue/complete84_strong_root_absorption.md)
rules out every fixed integer polynomial replacement f=G(E) on the85-value
interface independent of i,f,T,y_aux: every resulting positive zero satisfies
**G!=0 and 2d*x+b<R<c<4*deg(G)+ceil(log2 L)**. Normalized strong rank gives
f>c^c for every completion. Simultaneous sign reversal of f and T restores
signed G to the proved signed-quotient domain while preserving all arguments.
The zero-f sector is empty by a full-source divisibility identity before
index recovery. The [independent review](Papers/research-wip/native-stream-queue/review_complete84_strong_root_absorption.md)
checks the precise signed domain, strict cutoff, all85 arguments and complete
sign/zero-root contractions. Fresh author/review normal/optimized checks pass.
This closes a polynomial substitution class; the universal84 circuit is unchanged.

The [signed auxiliary-quotient substitution theorem](Papers/research-wip/native-stream-queue/complete84_signed_quotient_absorption.md)
rules out fixed polynomial replacements T=G(E) on the93-value interface
independent of T and y_aux: every resulting positive zero satisfies
**G!=0 and 2d*x+b<R<=3*deg(G)+ceil(log2 L)+3**. The proof permits either sign
of T, directly recovers the Pell rank R and all exterior bounds, and proves
|T|>f^(R-4). It does not assume positive restoration of old auxiliary coordinates,
R=3 modulo4 or canonical input decoding. The [independent review](Papers/research-wip/native-stream-queue/review_complete84_signed_quotient_absorption.md)
checks the quantified sign/rank argument, all84 source rows, all93 boundary
values and the complete factorization. Fresh normal/optimized checks pass.
This is a finite-input obstruction on the stated substitution interface;
a full signed-T compiler theorem is not claimed, and universal84 is unchanged.

The [auxiliary-ordinate substitution theorem](Papers/research-wip/native-stream-queue/complete84_auxiliary_ordinate_absorption.md)
rules out every fixed polynomial replacement y_aux=G(E) with infinite input
projection, where E contains all70 computed and23 supplied values independent
of the auxiliary quotient and y_aux. At every resulting positive zero,
**2d*x+b<R<=3*deg(G)+ceil(log2 L)**, with L the coefficient norm, at least1.
The proof recovers an odd auxiliary Pell index n>=R for either sign of V,
then uses y_aux>f^(R-1) and the bound |E_j|<=f^3. Signed nonzero G restores
the parent by y_aux=|G|. The G=0 sector is empty by a full-source divisibility
identity before native recovery. The [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_auxiliary_ordinate_absorption.md)
checks the complete93-value boundary and the noncircular sign/zero arguments.
Fresh normal/optimized source checks pass. This excludes a substitution
class while retaining universal84; quotient-dependent substitutions remain open.

The [exterior auxiliary-substitution theorem](Papers/research-wip/native-stream-queue/complete84_exterior_auxiliary_absorption.md)
rules out every fixed polynomial replacement i=G(E) with an infinite input
projection in its nonzero sector. E consists of all 64 computed values and
21 free values independent of i, f, the auxiliary quotient and y_aux.
At a positive parent zero, each exterior value is below c^4 while
**i > c^(c-2)**. For polynomial degree t and coefficient norm L, every
substituted zero with G nonzero therefore has c <= 4t+2+ceil(log2(max(1,L))).
Evenness in i allows signed G via i=|G|. The exact G=0 sector is separately
G=0, f=y_aux=1 and P5=1, with no native-rank conclusion.
The [root source/proof review](Papers/research-wip/native-stream-queue/review_complete84_exterior_auxiliary_absorption.md)
and [independent mathematical challenge](Papers/research-wip/native-stream-queue/review_complete84_exterior_auxiliary_absorption_math.md)
pass, including all 85 exterior bounds, the actual shifted compiler numerals,
full-source evenness and zero-i contraction. Fresh normal/optimized checks pass.
This excludes a broad substitution class; auxiliary-dependent expressions,
changed constraints and the zero sector remain open. Universal84 is unchanged.

The [unprotected auxiliary ten-gate theorem](Papers/research-wip/native-stream-queue/complete84_auxiliary_direct_q_exclusion.md)
closes the remaining direct-Q cancellation case. Simultaneous production of
V=cTf-c-Rf², Q=Delta²*i²*c⁴ and S=Delta*f²-Q needs **exactly ten gates**
from independent Delta,c,i,f,T,R and the two additional paid ports c²,Delta*c².
The existing7M+3A schedule attains this bound without protecting any Q producer
or final S subtraction. The [independent proof review](Papers/research-wip/native-stream-queue/review_complete84_auxiliary_direct_q_exclusion.md)
checks all three-addition placements with temporarily free monomials, restores
the original interface before product-count arguments, and checks both the
factor-origin obstruction and the first quadratic-i-degree contradiction.
Root independently challenged the complete proof. This is a local arithmetic
theorem; the full universal bound remains84=47M+37A,18 witnesses,degree187.

The earlier [nine-gate frontier](Papers/research-wip/native-stream-queue/complete84_auxiliary_nine_gate_frontier.md),
[proper-pivot exclusion](Papers/research-wip/native-stream-queue/complete84_auxiliary_proper_pivot_exclusion.md),
[no-i-monomial-product condition](Papers/research-wip/native-stream-queue/complete84_auxiliary_no_i_monomial_products.md)
and [mixed-cut bound](Papers/research-wip/native-stream-queue/complete84_auxiliary_mixed_cut.md) are authenticated
intermediate steps. Their formerly open direct-Q case is now excluded at this
same paid interface. The new proof does not assert global84 optimality,
a lower bound for changed interfaces, or an obstruction to positive-zero
replacements and coordinate charts. No new circuit or numerical search is
used to establish the theorem.

The [joint auxiliary rescaling bound](Papers/research-wip/native-stream-queue/complete84_auxiliary_monomial_scaling.md)
charges f^2, the full quotient, auxiliary coefficient and strong factor
together. Every monomial rescaling of the strong factor needs at least
7M+3A when monomials are produced first and then combined by binary linear
operations. A complete equivalent84 source attains this restricted bound.
The [independent review](Papers/research-wip/native-stream-queue/review_complete84_auxiliary_monomial_scaling.md)
checks the unbounded exponent proof, actual dependent paid inputs and full
source identity; normal/optimized replays pass. Mixed arithmetic circuits,
additional paid relations and changes to the retained coefficient are outside
this result; no global lower bound is claimed.

The [polynomial-scaling obstruction](Papers/research-wip/native-stream-queue/first_norm_polynomial_scaling_bound.md)
extends the first-norm result to every nonzero polynomial multiplier G,
including nonmonomials and multiples of the norm itself. At exactly the six
paid ports T,X,Y,k,XY,kY, computing G times the first norm still requires
**at least 3M and at least 2A**, with no degree or support restriction on G.
Generic specialization preserves its relevant degree; the remaining quartic
case and a support-width argument give the two independent lower bounds.
The [independent proof review](Papers/research-wip/native-stream-queue/review_first_norm_polynomial_scaling_bound.md)
checks all quantifiers, the two-product normal form, binomial-factor exclusion
and the literal current84 boundary. Fresh normal/optimized checks pass.
Extra paid registers and joint computations remain open; no global minimum
or new complete circuit is claimed. Universal84 is unchanged.

The [monomial-rescaling bound](Papers/research-wip/native-stream-queue/first_norm_monomial_scaling_bound.md)
shows that every nonzero monomial multiple of the first norm still needs
at least 3M and 2A at its six dependent paid inputs. Each bound permits
unboundedly many operations of the other kind. The
[independent review](Papers/research-wip/native-stream-queue/review_first_norm_monomial_scaling_bound.md)
checks the quantified degree and factorization arguments and the actual84
source cut; normal/optimized replays pass. This excludes four-gate monomial
rescalings in that component. The polynomial extension above now also excludes
isolated nonmonomial scaling; joint computations and other paid registers
remain outside both component theorems.

The [simultaneous shared-fork scout](Papers/research-wip/native-stream-queue/complete84_shared_fork_scout.md)
finds no saving in a larger finite rewrite grammar: two producer outputs,
a shared binary intermediate, at most three new gates, and later independent
registers are allowed. Across 26,680 prefixes, all 791 matching acyclic
schedules cost at least 84 after full-output liveness. The
[independent review](Papers/research-wip/native-stream-queue/review_complete84_shared_fork_scout.md) checks the
exact rejection logic; normal/optimized replays and a separate 151,728-branch
subset enumeration pass. This is a named-schedule result for all-ring
identities, not a global lower bound or a restriction on positive charts.

The [computed-wire census](Papers/research-wip/native-stream-queue/complete83_computed_gamma_obstruction.md)
rejects **all72 acyclic existing-wire replacements** for the main quotient,
including later producers that can be rescheduled. Every full source costs
**83=47M+36A**, with17 positive witnesses and exact degree187–301, but
has no positive zero on a valid compiler slice. A sign-safe bootstrap and
consecutive-Pell gaps cover the full grammar. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_computed_gamma_obstruction.md)
checks all5,976 gates,432 additional full-source assignments and144 dense
modular degree expansions; normal/optimized receipts pass. This extends
the supplied-witness census without excluding new expressions or general
rewrites. Universal84 and unresolved independent-gamma83 remain unchanged.

The [direct-witness census](Papers/research-wip/native-stream-queue/complete83_direct_gamma_witness_obstruction.md)
rejects all seventeen ways to replace the main quotient by another supplied
positive witness. Each complete source costs **83=47M+36A**, has17 positive
witnesses and exact degree187, but has **no positive zero on a valid compiler
slice**. Size, parity and consecutive-Pell-coefficient gaps cover every
literal port; the equal-rho boundary is also excluded. The
[independent review](Papers/research-wip/native-stream-queue/review_complete83_direct_gamma_witness_obstruction.md)
checks the complete arrays, all positive proof interfaces and the uniform
degree. Installed normal/optimized receipts and408 additional full-source
assignments pass. This finite grammar does not resolve independent-gamma83
or exclude nonlinear reuse; the universal bound remains84.

The [multiplicative-gamma83 chart](Papers/research-wip/native-stream-queue/complete83_multiplicative_gamma_obstruction.md)
transfers the historical quotient-divisibility obstruction to the current
source: **83=47M+36A**,18 positive witnesses, exact degree188, but **no
positive zero on any valid compiler slice**. Sharing rho*H by imposing
gamma=rho*sigma forces an impossible divisibility between native Pell
projection values. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_multiplicative_gamma_obstruction.md)
checks all retained source rows, the sigma=1 boundary, the uniform degree
and the monic remainder proof; installed normal/optimized receipts pass.
This rejects that literal shortcut. The separate independent-gamma83
language remains unresolved, and the universal bound remains84.

The [squared-scale charts](Papers/research-wip/native-stream-queue/complete83_squared_scale_collapse.md) emit two
complete **83=46M+37A** sources, with18 positive witnesses and exact degrees
**156 and174**. Both are **refuted on every positive input** of every
inherited modified compiler. The historical population construction now
transfers through the current first root, direct-w transport and positive
Bezout quotient. Complete pullbacks and uniform degree leaders are checked
in the [independent review](Papers/research-wip/native-stream-queue/review_complete83_squared_scale_collapse.md);
fresh normal/optimized receipts pass. These are distinct from both the
upper-ratio deletion and unresolved independent-gamma83. The established
universal polynomial bound remains84.

The [upper-ratio deletion](Papers/research-wip/native-stream-queue/complete83_upper_ratio_deletion_collapse.md)
emits a distinct **83=47M+36A**,18-witness,degree187 source by supplying
k instead of eta+zeta. It is **refuted on every positive input** for every
inherited valid compiler: the retained first-index, shared input, original
bound and current auxiliary factors all complete positively, while the
restored zeta is negative. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_upper_ratio_deletion_collapse.md)
checks the literal current-source transfer and all seven factor values;
normal/optimized replays pass. This closes the current version of the
historical upper-ratio failure and does not settle independent-gamma83.

The [gamma83 power tests](Papers/research-wip/native-stream-queue/complete83_gamma_power_tests.md)
give exact sufficient conditions for a false ordinary input, without
factoring the native modulus H. On a genuine accepting history at input4
for the positive-even language, `2^[2^e(H-1)]=1 mod H` permits input3;
the corresponding H-3 test permits input1. Both shifts preserve positive
width. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_power_tests.md)
checks the full conditional implication, exact finite input fiber and
native valuation; fresh normal/optimized receipts pass. **Occurrence on
a genuine compiler history remains unproved**, so gamma83 is unresolved
and the established universal polynomial bound remains **84**.

The [native prime-index reductions](Papers/research-wip/native-stream-queue/complete83_gamma_native_prime_scaling.md)
prove exact half-binomial residue identities for every odd prime, including
paired-prime-factor removal and a specialization to the canonical compiler's
five-power congruence. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_prime_scaling.md)
checks the exceptional residue, actual compiler hypotheses and two precisely
scoped valuation counterexamples; normal/optimized replays pass. These are
native residue filters, with no prescribed-history realization or bound on
the full order gcd. The 83-operation language remains unresolved.

The [residual-order obstruction](Papers/research-wip/native-stream-queue/gamma83_residual_order_obstruction.md)
proves that both input-Pell parity branches have the same exact spacing
modulus m on a fixed full positive gamma83 zero, subject to positive width.
It also constructs free arithmetic hosts satisfying the extracted finite
three-power filters but with **17^k dividing m** for every k, while both
old power tests fail for every squaring exponent. The
[independent review](Papers/research-wip/native-stream-queue/review_gamma83_residual_order_obstruction.md)
checks the all-k argument and independently reconstructs all six saved
CRT hosts; installed normal/optimized receipts pass. These hosts omit
the native formula and computation constraints, including the native
finite range at fixed t. This proves a limitation of the extracted
filters, not an unbounded native modulus or a false-input zero. The
83-operation language remains unresolved and the universal bound is84.

The [odd-prime compiler transfer](Papers/research-wip/native-stream-queue/complete84_odd_prime_compiler_transfer.md)
extends the actual fixed-numeral recipe to **every fixed odd prime ell>=5**,
with the same ordinary-input language and unchanged84-operation source.
After parity normalization, every fixed finite u>=1 admits genuine histories
with **gcd(Delta,2^(2*3^u*dh)-1)=3** and the coprime quotient after removing
3^(u+1), where d and h are ell-powers. The joint Boolean construction,
actual high-monomial correction and independent spatial/time padding are
checked in the [independent review](Papers/research-wip/native-stream-queue/review_complete84_odd_prime_compiler_transfer.md).
Installed normal/optimized receipts pass. The prime is fixed before compiling;
this is a new coefficient recipe, not a change of prime in old numeric
instances or an infinite simultaneous filter. The universal bound remains84
and independent-gamma83 remains unresolved.

The [native repunit filter](Papers/research-wip/native-stream-queue/complete83_gamma_native_repunit_filter.md)
uses the actual source identity **Jrep dividing R** to extend the finite
prime exclusions. Fix a reference five-power N0 and any divisor D0 of
(B^N0-1)/(B-1) before time padding; every sufficiently large later length
preserves D0 dividing R. For n=3^u*dh*D0, the genuine-history construction
achieves **gcd(Delta,2^(2n)-1)=3** and the coprime quotient after removing
3^(u+1). The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_repunit_filter.md)
checks the full packing cone, physical switches and noncircular padding.
An elementary prime-divisor argument proves a strict extension beyond
orders dividing2*3^u*5^j for every actual compiler. Installed normal and
optimized receipts pass. The order8 case at17 and the full alias modulus
remain unresolved; the source and universal84 bound are unchanged.

The [native three-power construction](Papers/research-wip/native-stream-queue/complete83_gamma_native_three_power_control.md)
controls every fixed finite u>=2 on genuine accepting histories of the
parity-normalized compiler. It arranges **3^u*dh dividing R** and
**gcd(Delta,2^(2*3^u*dh)-1)=3**, with coprime quotient after removing
**3^(u+1)**. A new Boolean subset lemma modulo3dN initializes R modulo9;
upper-bit CRT then controls the higher ternary digits and minus-prime
carries together. This includes finite prime sets with orders dividing
2*3^u*5^j, such as19,73,262657. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_three_power_control.md)
checks the actual coefficient valuation, padding order and fresh positive
extension; installed normal/optimized receipts pass. Other order factors
remain uncontrolled, and gamma83's language and the universal84 bound
remain unchanged.

The [compiler parity padding](Papers/research-wip/native-stream-queue/gamma_parity_padding_scout.md) makes the
stronger finite-prime filter available for a representation of **every
c.e. language**. The actual ordered-window API permits an odd alphabet
and, when needed, one additional all-fresh-symbol window. Horizontal
overlap and the unchanged origin Start exclude that window from every
marked history, preserving ordinary input and End distance2x. The
[independent review](Papers/research-wip/native-stream-queue/review_gamma_parity_padding_scout.md) and root source
inspection verify the actual API, marker conventions, cyclic connectivity
and fresh positive completeness. All fixed numerals are rebuilt; this
does not remove the hypothesis for a previously fixed coefficient slice
or equate unresolved gamma83 languages across slices. The arithmetic
schedule and universal84 bound are unchanged.

The [modulo-17 grid criterion](Papers/research-wip/native-stream-queue/gamma17_carried_prefix_obstruction.md)
derives the exact endpoint interval of the existing physical dummy moves.
A shared carried base17 prefix forces every move to preserve the same
native residue; bad states11 and16 then prevent that particular grid
from removing17 from Delta. The [independent review](Papers/research-wip/native-stream-queue/review_gamma17_carried_prefix_obstruction.md)
checks the normalized digit rule, actual packing change and interval proof,
with378 additional complete binomial rows and72 scalar identities.
Normal/optimized receipts pass. No bad genuine baseline is constructed;
the earlier unrestricted formula-state theorem is not a history realization.
The universal bound remains84 and independent-gamma83 remains unresolved.

The [small-prime digit rules](Papers/research-wip/native-stream-queue/complete83_gamma_small_prime_digit_rules.md)
extend the genuine-history filter for actual compilers with an even
window-selector count and odd tile-alphabet size. For E=dh, each accepted
input has witnesses with **gcd(Delta,2^(6E)-1)=3**, coprime quotient
**(2^(6E)-1)/9**, and v3(m)<=1. This adds finite control of primes such
as7,151 and331. A separate complete digit-state theorem shows that scalar
congruences and finite lower digits alone leave every native-formula
residue possible at the listed bases other than1, modulo5,7,13,17, when
higher digits are unrestricted. These extensions are not asserted to be histories. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_small_prime_digit_rules.md)
checks both proofs, all75 prefix certificates and the corrected weighted
congruence. Fresh normal/optimized receipts pass. Compiler parity remains
a hypothesis, and independent-gamma83 remains unresolved.

The [finite native prime filter](Papers/research-wip/native-stream-queue/complete83_gamma_native_finite_prime_avoidance.md)
strengthens the accepting-history construction: for every fixed adequate
spatial padding h there are genuine positive witnesses with
**gcd(Delta,2^(2dh)-1)=3 and v3(m)<=1**. Every canonical history already
has gcd(Delta,2^(dh)+1)=3. A simultaneous prefix/CRT choice on ignored
upper bits excludes the minus-factor primes while preserving all compiler
conditions and the original positive slack. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_finite_prime_avoidance.md)
checks the order of padding choices, actual valuations and fresh witness
reconstruction; normal/optimized receipts pass. Only a finite prime set
is controlled on each history. Remaining order factors and the83-operation
ordinary-input language stay unresolved; the universal bound remains84.

The [genuine-history ternary control](Papers/research-wip/native-stream-queue/complete83_gamma_native_ternary_escape.md)
constructs, for every accepted input, actual positive compiler witnesses
with **a=0 mod9 and v3(m)<=1**. Moving permitted upper dummy bits
preserves the computation and five-adic temporal alignment; a new q/2
margin proves the original slack remains positive before fresh Pell
witnesses are rebuilt. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_ternary_escape.md)
checks masks, population, congruences and the native converse; normal and
optimized replays pass. Thus the earlier v3(m)=2 exclusion is avoidable
on accepting histories. Other order factors remain uncontrolled: neither
a false-input alias nor a universal83 bound has been proved.

The [native ternary exclusion](Papers/research-wip/native-stream-queue/complete83_gamma_native_ternary_exclusion.md)
gives an explicit digit class with **v3(m)=2 exactly**, so both gamma83
power tests fail there for every number of squarings. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_gamma_native_ternary_exclusion.md)
checks the central-binomial recursion, native tail expansion and local-order
argument; normal/optimized receipts pass. Its numerical example satisfies
kernel range/population prerequisites but is not a compiled history.
The 83-operation language remains unresolved.

The [joint auxiliary/strong cut](Papers/research-wip/native-stream-queue/complete84_aux_strong_joint_cut.md)
requires exactly five gates at its four independent computed ports. The
proof covers scalar constants, reuse and cancellation; the [independent review](Papers/research-wip/native-stream-queue/review_complete84_aux_strong_joint_cut.md)
checks its two-multiplication argument and full source integration. The
saved regrouping is the identical 84-operation polynomial, with all
producer costs retained. This local bound leaves extra registers,
source-specific relations and changed producers open.

The [actual-modulus scout](Papers/research-wip/native-stream-queue/complete84_actual_modulus_scout.md) emits a
complete **86=48M+38A** alternative using the actual H=4a+3 relation;
it is the identical degree187 polynomial and gives no saving. Uniform
rational specializations also prove that neither H nor Delta divides the
actual main/input norm product. The [review](Papers/research-wip/native-stream-queue/review_complete84_actual_modulus_scout.md)
checks the full source and corrects the boundary scope: Delta=0 does give
a complete signed rational zero, consistently with F84=Delta*F85.
No positive counterexample or general circuit lower bound follows.

The [joint root producer checks](Papers/research-wip/native-stream-queue/complete84_joint_root_cut.md) emit two
complete all-value rewrites: sharing the main/input quotient product stays
at84 gates, while first/main product expansion costs87. The
[independent review](Papers/research-wip/native-stream-queue/review_complete84_joint_root_cut.md) checks both
identities and a9-gate minimum only for the separated bilinear root cut
with independent a,H and two final offsets. The actual relation H=4a+3
is outside that bound. Fresh normal/optimized receipts pass; no improved
universal bound or global circuit minimum is claimed.

The [local producer scout](Papers/research-wip/native-stream-queue/complete84_local_producer_scout.md) finds no
saving among zero-, one- or two-operation replacements at70 actual84
producer rows. It enumerates4741 aliases and719027 inner expressions;
all1064 matching schedules retain at least84 live gates. Modular values
serve only as rejection filters, and full-output liveness charges every
retained consumer. The [source and coverage review](Papers/research-wip/native-stream-queue/review_complete84_local_producer_scout.md)
and fresh normal/optimized replays pass. This excludes only the stated
single-producer all-value grammar, leaving joint identities and sound
coordinate changes open.

The [first-index deletion collapse](Papers/research-wip/native-stream-queue/complete80_first_index_deletion_collapse.md)
refutes the literal **80=45M+35A**,17-witness, exact-degree180 candidate
obtained by deleting four current84 rows. Report41's full factorial/Pell
family retains every other block and supplies positive zeros at every
positive input on every authentic compiler slice. The [independent review](Papers/research-wip/native-stream-queue/review_complete80_first_index_deletion_collapse.md)
checks the full source, identities `F80=Delta*F81` and
`F84+Delta=(F80+Delta)*Nk`, all positive coordinates and uniform degree.
Fresh normal/optimized receipts pass. The [five-report arithmetic intake](Papers/research-wip/native-stream-queue/review_incoming_arithmetic_reports_39_46.md)
records exact provenance and read scope for Reports39/41/43/45/46, separates
historical candidate names, and scopes the new height/minimality results.
This is a rejected candidate; the established bound remains84 and the
independent-gamma83 ordinary-input language remains unresolved.

The [auxiliary-product-only83 collapse](Papers/research-wip/native-stream-queue/complete83_auxiliary_product_collapse.md)
refutes another literal one-multiplication deletion: **83=46M+37A**,
18 positive witnesses and exact degree185. The square f*f stays paid;
supplying only T*f independently still admits every positive input on
every inherited valid compiler slice. A square-preserving Pell/CRT
extension proves the exact auxiliary projection and completes the full
outer counterfamily. The [source review](Papers/research-wip/native-stream-queue/review_complete83_auxiliary_product_collapse_source.md)
independently expands101078 factor monomials and the full uniform leader;
the [mathematical review](Papers/research-wip/native-stream-queue/review_complete83_auxiliary_product_collapse_math.md)
checks all positive witnesses. Fresh author/reviewer normal and optimized
replays pass. This isolates the lost f-divisibility, leaves independent-
gamma83 unresolved, and does not lower the established84 bound.

The [outer-slack 83 candidate](Papers/research-wip/native-stream-queue/complete83_outer_slack_collapse.md) saves
one addition by supplying alpha+Z, giving a fully paid **83=47M+36A**
source with 18 positive witnesses and exact degree 187. **Its inherited
compiler representation is refuted:** every positive input has full positive
zeros on every valid compiler slice, including the explicit rejecting
program. A rebuilt signed Pell/CRT family gives the seven actual factors
(1,1,1,1,−1,−1,Delta), whose product equals the final target Delta.
The witnesses are specified by an existence proof, not materialized as a
full tuple. The [independent source review](Papers/research-wip/native-stream-queue/review_complete83_outer_slack_collapse_source.md)
and [mathematical challenge](Papers/research-wip/native-stream-queue/review_complete83_outer_slack_collapse_math.md)
check the complete source map, fixed compiler conditions and positive
auxiliary reconstruction. Fresh normal/optimized receipts pass. This is a
different candidate from the free-coefficient 83 and square/product
82 constructions below; the established universal bound remains **84**.

The [82-operation all-input collapse](Papers/research-wip/native-stream-queue/complete82_all_input_outer_collapse.md)
refutes the inherited compiler representation of the square/product chart.
Its unchanged **82=45M+37A** source, with 18 positive witnesses and exact
degree185, has infinitely many full positive zeros at every positive input
on every valid compiler slice, including the explicit rejecting program.
The original outer slack and computed input root stay positive. An exact
input Pell index and an unbounded main progression give all five retained
factors +1; the positive auxiliary extension gives the remaining factors
1 and Delta. Thus this is a false-input theorem, stronger than the earlier
failure of a witness inverse. The [source cross-read](Papers/research-wip/native-stream-queue/review_complete82_all_input_outer_collapse_source.md)
and [mathematical review](Papers/research-wip/native-stream-queue/review_complete82_all_input_outer_collapse_math.md)
pass, as do fresh normal/optimized component receipts. The complete zeros
are specified by an existence proof, not materialized. The established
universal bound remains **84 operations**.

The [prime-index free-coefficient83 collapse](Papers/research-wip/native-stream-queue/free_coefficient83_prime_outer_collapse.md)
refutes the inherited compiler representation of the **83=46M+37A**,
18-witness, exact-degree111 source. Every positive input on every valid
compiler slice has infinitely many full positive zeros with original
positive alpha and input root. A reduced prime main-index progression,
Vinogradov equidistribution and a positive auxiliary CRT reconstruction
give all seven intended factors `(1,1,1,1,1,1,Delta)`. This supplies actual
false membership on the rejecting compiler, without relying on nonunit
factor cases. The [source review](Papers/research-wip/native-stream-queue/review_free_coefficient83_prime_outer_collapse_source.md)
and [mathematical review](Papers/research-wip/native-stream-queue/review_free_coefficient83_prime_outer_collapse_math.md)
pass, together with fresh normal/optimized exact component receipts.
Prime distribution is an explicit existence dependency; no enormous full
zero is numerically materialized. The established universal bound stays84.

The [materialized nonunit diagnostic](Papers/research-wip/native-stream-queue/complete83_nonunit_positive_diagnostic.md)
evaluates all83 rows at a positive supplied tuple and obtains factors
(1,1,1,1,1,−675,−1), discriminant675 and output zero.
Its **fixed numerals fail the compiler recipe**. It proves that positivity
alone cannot force the intended factor values; it supplies no falsely
accepted compiled input. The [independent review](Papers/research-wip/native-stream-queue/review_complete83_nonunit_positive_diagnostic.md)
reconstructs all25 supplied integers and83 registers and independently
recovers all four Pell indices. Author and review pass fresh installed
normal/optimized replay. The separate prime-index proof above now refutes
valid-program soundness; this diagnostic alone does not establish it.

The [native index mismatch](Papers/research-wip/native-stream-queue/free_coefficient83_native_alias.md) strengthens
that proof obstruction: a scaled Pell family retains positive integral h and
both auxiliary equations while its main index differs from the abstract target R. The required auxiliary CRT condition is checked separately.
A uniform modulo-17 argument nevertheless excludes this entire family from
the necessary base-16 masks for every compatible q=16^k. The input and
transport factors are outside the construction; there is no full compiler
counterexample or new universal bound. The [independent review](Papers/research-wip/native-stream-queue/review_free_coefficient83_native_alias.md)
checks the index, congruence and mask arguments with fresh exact arithmetic.

The [full arithmetic index mismatch](Papers/research-wip/native-stream-queue/free_coefficient83_full_arithmetic_alias.md)
completes that native family with positive input, shared rho/sigma,
packing and transport witnesses at diagnostic numerals. All seven intended
factor values hold in the actual83 source, yet its main index p differs
from its computed R. Exact finite CRT/packing arithmetic and a constructive
Pell proof specify the full positive zero; the enormous tuple is not
numerically materialized. The [independent review](Papers/research-wip/native-stream-queue/review_free_coefficient83_full_arithmetic_alias.md)
checks all83 rows by a formal rational substitution and expands the complete
726-term output. **The radix and width fail the fixed-program recipe**,
so this remains an arithmetic obstruction, not a compiler counterexample.
Fresh installed normal/optimized receipts pass; the universal bound stays84.

The [uniform binary timed-orbit certificate](Papers/research-wip/native-stream-queue/timed_binary_shuttle18_projection.md)
reduces an explicit source18 polynomial from **39 operations and four natural
witnesses to 31=8M+23A and two witnesses**, still at exact degree four.
Spatial equations recover phase and cycle; nonnegative external time proves
the restored cycle is natural. Shared clocks, a duplicate square and an
integer-valued Boolean term provide the remaining savings. The
[independent source review](Papers/research-wip/native-stream-queue/review_timed_binary_shuttle18_projection.md) and
[mathematical challenge](Papers/research-wip/native-stream-queue/review_timed_binary_shuttle18_projection_math.md)
verify the full maps, corrections and required domains. All six complete
sources are saved. Normal/optimized installed replays pass. The result
retains nonnegative-real witness exactness at integer external inputs;
the final polynomial is not nonnegative on the whole real orthant.
This is a decidable orbit component, so the universal bound stays **84**.

The latest reciprocal-note reviews cover the
[five-particle cross-references](Papers/research-wip/native-stream-queue/review_recent_reciprocal_five_particle.md)
and [sandpile/turmite cross-references](Papers/research-wip/native-stream-queue/review_recent_reciprocal_sandpile.md).
These are scoped checks of the added claims and their cited local context;
they do not recertify the complete manuscripts or supply a new universal
operation bound. The separate [incoming topology triage](Papers/research-wip/native-stream-queue/review_recent_incoming_glazer_scope.md)
records all 25 archive members and three complete README reads from the
new Presburger/omnific bundles, with no manuscript or program validation.

The [five later topology/surreal reports](Papers/research-wip/native-stream-queue/review_topology_surreal_arrivals_20261003.md)
are separately routed at their `7c0f2d9f9` and `8ea27d6c0` arrivals.
All36 members and the exact selected read spans are authenticated. The
inspected additive embeddings, class-choice coding, support spectra and
named-map results supply no finite ordinary-input polynomial or paid
arithmetic schedule. This is scoped research routing, not full theorem
approval; no archived code executes and the arithmetic frontier is unchanged.

The [six-archive Baire/Polish review](Papers/research-wip/native-stream-queue/review_baire_polish_arithmetic_intake.md)
authenticates the later arrival at `fa0a0576e` and records its exact read scope.
The [independent audit](Papers/research-wip/native-stream-queue/review_baire_polish_arithmetic_intake_independent.md)
checks all 49 members and 26 manuscript spans. Internal MRDP, promised
finite-oracle table extraction and finite stream truth revisions provide
useful structural results, but no complete paid universal polynomial was
found in the inspected material. Full manuscript claims are not certified;
all archived programs remain inert and the arithmetic frontier is unchanged.

The [new Glazer/Polish intake](Papers/research-wip/native-stream-queue/recent_incoming_substrate_triage_20261003.md)
pins five further archives and 33 members. Its scoped source read identifies
a quadratic-atom compiler over one infinite ring interval. Universal
quantifiers, negation and varying formula size remain, so it supplies no
fixed existential natural-witness equation or paid operation saving. The
other bundles remain topology/presentation leads. The archive and read-source
hashes were independently checked; no archived code was executed.

The [Reports21–22 publication review](Papers/research-wip/native-stream-queue/review_reports21_22_publication_20261003.md)
finds no scope conflict in the new signal-machine Part VIII. Both arrival
archives, all61 placed files and21 inherited byte comparisons match the
reviewed sources; the [byte record](Papers/research-wip/native-stream-queue/review_reports21_22_publication_20261003.json)
is saved. The historical fixed-source counts604/479/477/480, exact integer
domains, unique outer history and infinite native fibers remain distinct.
These are nonuniversal fixtures; the later direct clean-clock savings are
separately attributed. No archived software or rebuild was executed, and
this publication check adds no circuit-cost or universal-bound theorem.

The [publication integration review](Papers/research-wip/native-stream-queue/review_reports_publication_20261003.md)
finds no conflict in the checked sandpile and particle-report additions.
All 24 selected Reports 35–38 archive members and 119 placed particle
evidence files retain their reviewed bytes. The separate
[source18 intake](Papers/research-wip/native-stream-queue/review_timed_four_mass_source18_intake.md) reads the complete
conditional timed-chart proof and confirms the explicit binary certificate's
73 coefficients and nonnegative-real exactness at integer inputs.
Its generic compiler still assumes a bijective chart description; witness
and square counts are not arithmetic operation counts. These scoped reviews
do not certify an implemented rule-to-chart compiler or improve universality.

The [shared matrix-action fusion](Papers/research-wip/native-stream-queue/matrix193_shared_action_fusion.md)
lowers the four complete sources to **1,399 / 1,396 / 1,396 / 1,393 operations**.
Combining two scaled input rows before applying their common fixed matrix
saves4M+2A per chart. The coefficient component is534=288M+246A; all supplied
coordinates, every retained old value and each full polynomial are unchanged.
Witness counts141/140/140/139 and exact degrees35,587/53,345/53,347/71,105 remain.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_shared_action_fusion.md) reconstructs
all5,584 rows, verifies the eight-port identity, all16 coefficient words and
every actual finalizer under the same computed Q. Fresh normal/optimized
checks pass. Earlier terminal/IDLE inverse scopes and universal84 are unchanged.

The [joint matrix-state factor rewrite](Papers/research-wip/native-stream-queue/matrix193_joint_state_factor.md)
reduces the four complete sources to **1,405 / 1,402 / 1,402 / 1,399 operations**.
Deferring paid powers through five state blocks removes twenty products and
restores ten, saving10M with no new witnesses or fixed numerals. The coefficient
component is540=292M+248A. Full polynomial identities preserve the same supplied
positive zeros, witness counts141/140/140/139 and exact degrees35,587/53,345/53,347/71,105.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_joint_state_factor.md) reconstructs
all5,608 rows, checks124 changed intermediate values per chart, fourteen restored
contributions, all16 complete coefficient words and each entire finalizer/output.
Fresh author and review normal/optimized checks pass. Earlier terminal/IDLE
maps retain ordinary-input scope; the separate universal84 bound is unchanged.

The [cleanup-tail fusion](Papers/research-wip/native-stream-queue/matrix193_cleanup_tail_fusion.md) lowers the four
complete matrix sources to **1,415 / 1,412 / 1,412 / 1,409 operations**.
Two joint Horner evaluations absorb the X cleanup cubics into their paid
state terms, saving two multiplications in every chart. The coefficient
component is now550=302M+248A; selector242, native63 and grouped97 rows remain
literal. Full polynomial identities preserve supplied positive zeros,
witness counts141/140/140/139 and exact degrees35,587/53,345/53,347/71,105.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_cleanup_tail_fusion.md) reconstructs
all5,648 rows and checks every retained value by automatic normalization in
the actual computed Q, all16 coefficient words and all four finalizers.
Fresh author and review normal/optimized checks pass. The six new fixed
numerals are explicit; earlier terminal/IDLE maps retain ordinary-input scope.
The separate universal84 bound remains unchanged.

The [selector/scaled-power composition](Papers/research-wip/native-stream-queue/matrix193_selector_scaled_composition.md)
combines both arithmetic edits in four complete matrix sources:

| Controller chart | M | A | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|---:|---:|
| None |685|732|1,417|141|35,587|
| Flow |684|730|1,414|140|53,345|
| Population |684|730|1,414|140|53,347|
| Both |683|728|1,411|139|71,105|

The [scaled-power reuse](Papers/research-wip/native-stream-queue/matrix193_scaled_power_reuse.md) uses an existing
negative multiple of Q^12 with Q^150 to replace two Q^162-related products
by one. Its [independent review](Papers/research-wip/native-stream-queue/review_matrix193_scaled_power_reuse.md)
checks the private deletion and all paid dependencies. The combined sources
retain the 242 shared-selector rows and use the same complete 552-row
coefficient arrays as that separate branch. Entire polynomial identities
preserve immediate-parent positive zeros and exact degrees; all 5,656 rows
are live. Fresh normal/optimized replays pass. The earlier terminal/IDLE
comparisons retain ordinary-input scope, and universal84 is unchanged.
The [independent composition review](Papers/research-wip/native-stream-queue/review_matrix193_selector_scaled_composition.md)
checks the full source identities, both literal components and actual finalizers;
its separate normal/optimized replays also pass.

The [shared selector blocks](Papers/research-wip/native-stream-queue/matrix193_selector_block_sharing.md) reduce the
complete matrix sources to **1,418 / 1,415 / 1,415 / 1,412 operations**, with
141 / 140 / 140 / 139 positive witnesses and unchanged exact degrees
35,587 / 53,345 / 53,347 / 71,105. Nine identical interior runs in the X and Y
selector words share their Horner evaluations. Every concatenation is paid;
five existing powers suffice. The full saving is 46M + 46A per source.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_selector_block_sharing.md) expands
both entire words through the actual grouped additions into raw edge hats,
then proves the whole output identities and checks all 5,660 live rows.
Fresh author and independent normal/optimized replays pass. Fixed coefficient,
native and finalizer definitions are unchanged. Positive zero tuples match
the immediate parents; earlier terminal/IDLE projection limits remain.
This branch retains the 553-row coefficient component. Universal84 is unchanged.

The [terminal-carry/power composition](Papers/research-wip/native-stream-queue/matrix193_terminal_power_composition.md)
combines the24-gate, four-witness terminal-carry reduction with34 saved power
and repunit operations. Its complete matrix sources are:

| Controller chart | M | A | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|---:|---:|
| None |732|778|1,510|141|35,587|
| Flow |731|776|1,507|140|53,345|
| Population |731|776|1,507|140|53,347|
| Both |730|774|1,504|139|71,105|

Every entire polynomial equals its immediate terminal-carry parent on the
same supplied coordinates; that parent's witness counts and new exact degrees
therefore transfer. All6,028 rows are live. Full coefficient identities,
actual finalizer traces and fresh normal/optimized replays pass. The earlier
terminal-carry and IDLE comparisons retain only ordinary-input equivalence.
The separate universal84 construction is unchanged; no global minimum is
claimed. All listed savings are already included in these totals.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_terminal_power_composition.md)
reconstructs every edit and deletion, proves52 local identities and the four
entire output identities, and passes separate normal/optimized replays.

The [positive terminal-carry chart](Papers/research-wip/native-stream-queue/matrix193_terminal_carry_chart.md)
removes four dot bounds and eight centering subtractions, saving4M+20A and
four positive witnesses per grouped-power parent. Complete totals are
**1,544 /1,541 /1,541 /1,538**, with141 /140 /140 /139 witnesses and exact
degrees35,587 /53,345 /53,347 /71,105. The middle-coefficient ambiguity moves
into terminal fields; typed terminal bounds and shared fields force paired
carries to agree. Positive completeness uses a common carryQ^193. The reverse
proof preserves ordinary input and may reconstruct height/history/native
coordinates. The [source review](Papers/research-wip/native-stream-queue/review_matrix193_terminal_carry_chart.md)
and separate [mathematical review](Papers/research-wip/native-stream-queue/review_matrix193_terminal_carry_chart_math.md)
pass: all6,164 rows, full polynomial contracts, all16 coefficient words,
interleaved finalizers and new degree leaders are checked. Fresh author and
independent normal/optimized replays pass. This branch omits the
cross-stage34-gate saving, now included in the composition above; universal84
remains unchanged.

The [cross-stage power/repunit reuse](Papers/research-wip/native-stream-queue/matrix193_cross_stage_power_reuse.md)
saves another30M+4A per complete matrix source. Eleven powers and two repunits
reuse retained paid values across stages, with dependencies explicitly
rescheduled. Complete totals are **1,534 /1,531 /1,531 /1,528**, with unchanged
145 /144 /144 /143 witnesses and degrees35,587 /53,347 /53,347 /71,107.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_cross_stage_power_reuse.md) verifies every retained pure-Q
polynomial, the13 changed definitions and34 deletions, and traces all actual
finalizer nodes through interleaved chart listings. Whole-polynomial identities,
all16 coefficient words and fresh normal/optimized replays pass. Immediate-parent
positive zeros agree exactly; the earlier IDLE inverse retains ordinary-input
scope. Universal84 remains unchanged.

The [grouped-population/power composition](Papers/research-wip/native-stream-queue/matrix193_grouped_power_composition.md)
combines25 saved additions and24 saved multiplications in each complete matrix
source. Its alternatives are:

| Computed controller hats | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|
| None | 1,568 | 145 | 35,587 |
| LOAD or SWITCH | 1,565 | 144 | 53,347 |
| LOAD and SWITCH | 1,562 | 143 | 71,107 |

The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_grouped_power_composition.md) reconstructs all6,260 rows
in both composition orders, verifies36 power identities and all16 coefficient
words/2,704 entries, and checks full interfaces, liveness and native/finalizer
boundaries. The complete polynomials and positive zero tuples equal their
immediate grouped parents; exact degrees transfer on identical variables.
Fresh author and independent normal/optimized checks pass. Comparison with
pre-IDLE ancestors retains only ordinary-input equivalence. Universal84 is
unchanged; no matrix minimality claim is made.

The [coefficient power reuse](Papers/research-wip/native-stream-queue/matrix193_coefficient_power_reuse.md)
removes24 multiplications per complete source by reusing earlier paid packing
powers at nine coefficient outputs. Its553=305M+248A component appears in
four full arrays costing1,593 /1,590 /1,590 /1,587, with unchanged witnesses,
exact degrees and positive zero tuples. These arrays branch from the earlier
IDLE/affine source and do not include the separate grouped-population edit.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_coefficient_power_reuse.md) checks the actual exponent identities,
all24 private deletions and the complete source/interface boundary. Full local,
coefficient and output identities plus fresh normal/optimized replays pass.

The [grouped population reuse](Papers/research-wip/native-stream-queue/matrix193_grouped_population_reuse.md)
saves25 additions in each complete matrix array. The total edge population
reuses24 additions already needed for disjoint selector groups; one duplicate
packing sum is also removed. That branch costs **1,592 / 1,589 / 1,589 /
1,586**, with145 /144 /144 /143 positive witnesses and unchanged exact degrees
35,587 /53,347 /53,347 /71,107. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_grouped_population_reuse.md)
reconstructs all6,356 rows, verifies the98-hat identity and all coefficient
words, and checks whole-polynomial identities on identical supplied coordinates.
Fresh author and independent normal/optimized checks pass. The universal84
bound remains unchanged.

The [combined IDLE/affine construction](Papers/research-wip/native-stream-queue/matrix193_idle_affine_reuse.md)
incorporates the577-row coefficient component into all four IDLE-free sources.
Every complete polynomial is identical to its immediate IDLE-free parent,
and its matrix alternatives are:

| Computed controller hats | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|
| None | 1,617 | 145 | 35,587 |
| LOAD or SWITCH | 1,614 | 144 | 53,347 |
| LOAD and SWITCH | 1,611 | 143 | 71,107 |

The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_idle_affine_reuse.md) checks all6,456 rows,
all16 coefficient words/2,704 entries, full identities and degree transfers.
Fresh author and independent normal/optimized checks pass. Positive zero tuples
are identical to each immediate IDLE-free parent; comparison with ancestors
retaining IDLE preserves ordinary input through fresh witnesses. The established
universal84 bound remains unchanged.

The [IDLE-free matrix sources](Papers/research-wip/native-stream-queue/matrix193_idle_free_scout.md) remove one positive
witness and four paid gates from each controller variant. Exact edge-sum and
controller-word cancellations give these complete arrays:

| Computed controller hats | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|
| None | 1,618 | 145 | 35,587 |
| LOAD or SWITCH | 1,615 | 144 | 53,347 |
| LOAD and SWITCH | 1,612 | 143 | 71,107 |

The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_idle_free_scout.md) reconstructs all6,460 rows,
proves the complete IDLE=1 polynomial pullbacks and checks surviving uniform
degree leaders. Reverse ordinary-input completeness uses fresh histories and
native witnesses with no optional IDLE steps; it does not preserve arbitrary
common witness tuples. Fresh author/review normal and optimized receipts pass.
The separate577-row affine coefficient saving is not included in these arrays,
and the established universal84 bound remains unchanged.

The [paid affine reuse](Papers/research-wip/native-stream-queue/matrix193_affine_reuse_scout.md) lowers the complete
matrix polynomial to **1,621=791M+830A**, with146 positive witnesses and
unchanged exact degree35,587. Reusing the already paid sum r181=r144+1
removes one private coefficient producer; the component now has577 gates.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_affine_reuse_scout.md) checks the full literal edit,
all676 coefficient entries and the whole polynomial identity. Fresh normal
and optimized receipts pass. This standalone source retains IDLE and does
not yet compose the positive controller charts; no optimality is claimed.

The [combined entry/controller charts](Papers/research-wip/native-stream-queue/matrix193_entry_controller_charts.md)
incorporate the coefficient and flow savings into three fully emitted sources.
Either single chart uses **1,619=790M+829A** with145 positive witnesses;
the joint chart uses **1,616=789M+827A** with144. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_entry_controller_charts.md) checks all4,854 new rows,
complete polynomial pullbacks, positive integer inverses and exact degree
transfer. Author and review normal/optimized receipts pass. The current
preceding matrix alternatives preserve ordinary input and have these explicit tradeoffs:

| Controller hats computed from retained coordinates | Operations | Positive witnesses | Exact degree |
|---|---:|---:|---:|
| None: paid affine reuse | 1,621 | 146 | 35,587 |
| LOAD or SWITCH | 1,619 | 145 | 53,347 |
| LOAD and SWITCH | 1,616 | 144 | 71,107 |

The joint chart retains the IDLE witness. No new diagnostic or giant native
fixture is claimed; the established universal84 bound remains unchanged.

The [positive controller charts](Papers/research-wip/native-stream-queue/matrix193_positive_controller_charts.md)
remove the uniquely determined LOAD or SWITCH edge hat, or both, from the
composed1679 parent. Full sources use **1,674/1,676/1,671 operations** and
**145/145/144 positive witnesses**. Their exact degrees increase to
**53,347/53,347/71,107**. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_positive_controller_charts.md)
checks all5,914 rows across six full arrays, exact polynomial pullbacks,
positive integer inverses and uniform degree leaders. Fresh normal/optimized
receipts pass. These preserve every common supplied coordinate and ordinary
input; they do not yet include entry sharing, and the universal84 bound stays
unchanged. The improvement in witness count has an explicit degree cost.

The [entry-and-flow composition](Papers/research-wip/native-stream-queue/matrix193_entry_flow_scout.md)
emits the complete **1,622=791M+831A** matrix polynomial, retaining146 positive
witnesses and exact degree35,587. The578-gate coefficient component and the
two-addition controller saving coexist in one fully counted source. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_entry_flow_scout.md) checks the literal full-array edit,
private removed cone, all retained expressions and unchanged native kernel;
fresh normal/optimized receipts and full-source modular checks pass. The
entire polynomial is unchanged on the same supplied coordinates. This remains
an alternative route above the established universal84 bound.

The [entry-shared coefficient evaluator](Papers/research-wip/native-stream-queue/matrix193_entry_shared_coefficient_scout.md)
reduces the complete matrix polynomial to **1,624=791M+833A operations**,
with146 positive witnesses and unchanged exact degree35,587. Pairing adjacent
read symbols and sharing trace-two matrix entries reduces the coefficient
component from633 to578 gates. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_entry_shared_coefficient_scout.md)
reconstructs all676 coefficients, the full source and every retained row;
normal/optimized exact receipts pass. This preserves the entire polynomial
on the same supplied coordinates. The separate flow reduction is not yet
composed into this emitted source; the universal84 frontier is unchanged.

The [controller-flow simplification](Papers/research-wip/native-stream-queue/matrix193_controller_flow_scout.md)
removes two additions from the complete matrix source, giving
**1,677=801M+876A operations**,146 positive witnesses and exact degree35,587.
Using the already paid P=(B-1)J+1 makes the old flow residual exactly
1+(B-1)EL-ES. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_controller_flow_scout.md)
checks every changed and retained row, full liveness and the complete
polynomial identity; normal/optimized replays and64 modular comparisons pass.
All supplied coordinates and the ordinary-input language are unchanged.

The [combined matrix construction](Papers/research-wip/native-stream-queue/matrix193_composed_output_scout.md)
uses **1,679=801M+878A operations**, **146 positive witnesses** and exact
degree **35,587**. It combines direct edge-hat packing, structured coefficient
evaluation and bounded high quotients, saving783 operations and four witnesses
from the balanced parent. Five additional paid powers/repunit values are shared
in the complete emitted source. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_composed_output_scout.md)
reconstructs every row, verifies all thirteen coefficient inputs and five
shares, and proves full polynomial equality to the bounded-high parent.
Normal/optimized replays and48 independent whole-source modular comparisons
pass. Ordinary input and the fixed-program recipe are preserved; this remains
an alternate matrix route above the established universal84 frontier.

The [structured coefficient evaluator](Papers/research-wip/native-stream-queue/matrix193_structured_coefficient_scout.md)
reduces the complete matrix construction to **1,756=795M+961A operations**,
with150 positive witnesses and unchanged exact degree35,587. Factoring the
actual word triples replaces1,344 Horner rows by638 paid live rows. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_structured_coefficient_scout.md)
reconstructs all96 paired matrices,51 triples and four complete coefficient
polynomials, then checks the entire literal source substitution. Author and
independent normal/optimized receipts pass. The full polynomial is unchanged;
this standalone saving does not yet include hat packing or the146-witness
chart, and the universal84 frontier remains unchanged.

The [edge-hat packing rewrite](Papers/research-wip/native-stream-queue/matrix193_hat_packing_scout.md)
reduces the complete matrix source to **2,390=1,134M+1,256A operations**,
with150 positive witnesses and unchanged exact degree35,587. Shared fixed
cardinality polynomials replace97 individual edge shifts. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_hat_packing_scout.md) proves the full
all-ring identity, including every native input and all twenty residuals;
normal/optimized receipts and independent modular comparisons pass. This
saves72 operations on the matrix route and preserves every supplied coordinate.
It does not yet include the separate146-witness chart or change universal84.

The [bounded-high-quotient chart](Papers/research-wip/native-stream-queue/matrix193_bounded_high_output.md)
reduces the balanced matrix construction from150 to **146 positive witnesses**
at the same **2,462 operations** and exact degree35,587. Four signed high
pairs become one positive hat each by subtracting an already paid half-scale.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_bounded_high_output.md) checks the
full positive pullback, reverse tail bound and new degree tie, with64 fresh
whole-source modular pullbacks and normal/optimized replays. The fixed-program
recipe and ordinary input are preserved; the universal84 minimum is unchanged.

The [balanced-output construction](Papers/research-wip/native-stream-queue/matrix193_balanced_output_scout.md)
reduces the matrix route to **2,462=1,124M+1,338A** operations and **150 positive
witnesses**, saving another 700 gates and two witnesses. Signed block
centering removes four selector corrections and two word-sum extractions;
paid balanced remainders recover the signed matrix increments. Exact degree
rises to **35,587**. The [source review](Papers/research-wip/native-stream-queue/review_matrix193_balanced_output_scout.md)
checks both complete arrays and all twenty comparisons; the separate
[mathematical review](Papers/research-wip/native-stream-queue/review_matrix193_balanced_output_math.md) checks the
full low-tail bound, extraction uniqueness and corrected projection onto
common non-extraction ports. Fresh normal/optimized replays pass. The actual
outer example has unchanged packing fields, including negative products and
high quotients; its huge literal outer DAG and native Pell tuple are not
materialized. The overall universal frontier remains 84.

The [packed selected-output construction](Papers/research-wip/native-stream-queue/matrix193_packed_output_scout.md)
lowers the matrix route to **3,162=1,467M+1,695A** operations and **152 positive
witnesses**, saving 993 gates and 308 witnesses. Two whole output blocks,
paid carry-free products and bounded digit extractions retain the fixed
controller and ordinary input. Exact degree rises to **34,817**. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_packed_output_scout.md) checks every
source row, coefficient word, comparison and degree; a separate mathematical
challenge and root normal/optimized replays pass. All new power exponents
are fixed by the table. The actual zero-input example's packed fields and
four products are materialized; its full huge literal outer-DAG evaluation
and native Pell tuple are not claimed. The global universal bound remains 84.

The [atomic matrix-context compiler](Papers/research-wip/native-stream-queue/matrix193_atomic_context_packing.md)
reduces the matrix route from 176,586 to **4,155=1,529M+2,626A** operations,
with 460 positive witnesses and exact degree 34,045. Its 99-edge controller
uses whole matrix actions; 72 shared left-action classes reduce the physical
selection block to 340 lanes, with only four range lanes. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_atomic_context_packing.md)
checks the full source, grouping, ordinary-input bridge and exact degree.
Normal/optimized receipts pass. The actual 83-tile zero-input example's
84-cell outer packing is materialized, including its 22,203,446-bit q,
joined AND and six comparisons; its native Pell extension remains proved.
This improves the matrix construction while the universal frontier stays 84.
The 227-operation diagnostic is an all-input example, not a universal one.

The [uniform matrix-context compiler](Papers/research-wip/native-stream-queue/matrix193_uniform_context_packing.md)
now emits the complete fixed-controller source: **176,586=58,770M+117,816A**,
19,644 positive witnesses and exact degree2,360,653. Eight fixed coefficient
ports absorb program contexts; a paid matrix SWITCH keeps the controller
independent of the program while preserving ordinary input. The
[independent source review](Papers/research-wip/native-stream-queue/review_matrix193_uniform_context_packing.md)
checks every row, selector, residual and the exact degree. Normal/optimized
receipts,32 full modular checks and ten diagnostic outer histories pass.
This is a uniform construction upper bound above84; arbitrary coefficient
assignments and the274-gate all-input diagnostic are not universal recipes.
The enormous actual packed/native witness is supplied by the proof, not
claimed as a materialized fixture.

The [literal matrix shear controllers](Papers/research-wip/native-stream-queue/matrix193_unit_shear_controller.md)
expand both actual96-pair tables and the LOAD action into complete private
paths. The contextual fixture has32,821 edges and m=65,536; the original
context-independent table has **19,613 edges and m=32,768**. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_unit_shear_controller.md) reconstructs
both numeric arrays and checks386 matrix factors and52,430 unit shears.
Normal/optimized receipts pass. The uniform compiler above supplies the
initial row and pays for the matrix switch left open by this packet.
The 295,647 contextual figure remains a construction bound.
The best established universal count is 84.

The [marked-loader matrix packing](Papers/research-wip/native-stream-queue/matrix193_marked_loader_packing.md)
gives a fixed-arity route for arbitrary-duration synchronized row histories.
A private LOAD edge and one positive quotient enforce the ordinary input;
the typed phase-switch state prevents count wraparound. The fully emitted
**187=86M+101A** diagnostic has27 positive witnesses and exact degree1789.
The actual matrix193 transfer is an effective finite compiler recipe with
bound **9n+3log2(m)+210** and n+29 positive witnesses, after explicit shear
expansion; that packet does not emit the numerical controller. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_marked_loader_packing.md)
checks the native63-row interface, full source, degree, positive count bridge
and zero-input/empty-TILE boundaries. Normal/optimized receipts pass.
The diagnostic is nonuniversal; the universal bound remains84.

The [positive CRT duration refinement](Papers/research-wip/native-stream-queue/matrix193_positive_crt_duration.md)
lowers the fixed-duration matrix bound further to **140h+7 operations**, with
**31h+1 positive witnesses** and degree at most10. A fixed CRT choice of the
sphere radius forces all eighteen sphere roots to be nonzero; positive signs,
the nonsquare circle and shifted CRT quotients make25 local auxiliaries
positive directly. Only six coordinates per step need paid offset conversion.
The133-operation local grammar, ordinary input and matrix history relation
are preserved with newly compiled constants, independent of input or duration.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_positive_crt_duration.md) checks the
full147/287 sources for h=1,2, uniform positivity proof and coefficient recipe;
frozen normal/optimized receipts pass. Constants are substantially larger.
This remains an integer fixed-duration result. The marked-loader route above
uses a separate packed construction; the universal bound remains84.

The [centered CRT matrix selector](Papers/research-wip/native-stream-queue/matrix193_centered_crt_selector.md)
lowers the complete integer countdown from154 to **133=64M+69A**, with26
auxiliary integer witnesses and exact degree10. A circle selects exactly96
labels; centered doubled coefficients use three-square sphere certificates.
All row doublings, CRT quotient uses and the full countdown are paid. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_centered_crt_selector.md) checks the
complete107/133 sources and the lower-degree125/151 alternatives. For fixed h,
the positive representation costs **165h+7**, with **31h+1 positive witnesses**
and degree at most10; full h=1,2 arrays are saved. Installed normal/optimized
receipts pass. The smaller arithmetic count uses larger fixed numerals;
integer exactness does not extend to real witnesses. Arbitrary-duration
packing of this CRT grammar remains unpaid; the universal bound stays84.

The [integer CRT matrix selector](Papers/research-wip/native-stream-queue/matrix193_crt_selector.md)
lowers the full countdown from1179 to **154=73M+81A**, with35 auxiliary
integer witnesses and exact degree10. Fixed CRT tables, seven interval
certificates and computed remainders replace all six interpolants; a
**172-operation, degree6** alternative is also saved. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_crt_selector.md)
reconstructs all600 local rows,34,881 coefficients and both positive-history
sources. The integer restriction is essential and explicit rational false
transitions are saved. For fixed h, the fully paid positive representation
costs **195h+7**, with **40h+1 positive witnesses** and degree at most10.
The inherited Gamma1 invariant supports the same local upper bound for
arbitrary fixed contexts. Installed normal/optimized receipts pass.
Unbounded fixed-arity packing remains unpaid; the universal bound stays84.

The [six-column matrix selector](Papers/research-wip/native-stream-queue/matrix193_unimodular_selector.md) lowers
the complete countdown polynomial to **1179=591M+588A**, saving374 gates
from the irregular-selector parent. The synchronized count is1153;
exact degrees remain194/192 over both reals and integers. Determinant1
and nonzero pivots on all192 actual matrices let two lookup columns be
removed while retaining the full paired action. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_unimodular_selector.md)
reconstructs all576 coefficients and checks all2332 rows and the complete
residual identities; installed normal/optimized author and audit replays
pass. Fixed h costs**1180h+7**, with6h signed witnesses. Unbounded packing
and positive conversion remain unpaid; the universal bound stays84.

The [irregular matrix selector](Papers/research-wip/native-stream-queue/matrix193_irregular_selector.md) lowers the
complete countdown predicate to **1553=778M+775A** over both reals and
signed integers, at exact degree194. Its synchronized source costs1527
at exact degree192. One affine lookup column saves188 gates against the
previous real source; the full squared selector and26-gate wrapper remain.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_irregular_selector.md) reconstructs
all768 coefficients by a separate closed formula and checks all3080 rows;
fresh normal/optimized author and review receipts pass. Fixed h gives
**1554h+7 gates and6h signed witnesses**. The211075-bit common scale uses
the established arbitrary fixed-numeral convention. Unbounded packing and
positive-witness conversion remain unpaid; the universal bound stays84.

The [paid matrix selector](Papers/research-wip/native-stream-queue/matrix193_newton_selector.md) lowers the
complete countdown predicate to **1740=871M+869A** over signed integers,
or1741 over reals, with exact degree194 and one extra selector per step.
The synchronized counts are1714/1715 at exact degree192. Integer-scaled
Newton lookup preserves the matched tile pair; the cheaper version uses
nonnegativity of the consecutive-node product only on integers.
The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_newton_selector.md) checks the
full arrays and domain distinction; fresh normal/optimized replays pass.
Fixed h gives1741h+7 operations and6h signed witnesses in the integer
version. Unbounded packing and positive-witness conversion remain unpaid.

The [lookup schedule scout](Papers/research-wip/native-stream-queue/matrix193_lookup_schedule_scout.md) verifies
78 repeated-prefix permutations and a rank-nine affine-independence
certificate. Its [review](Papers/research-wip/native-stream-queue/review_matrix193_lookup_schedule_scout.md) confirms
the24-gate cleanup-prefix saving. Irregular nodes make one column affine
but require a211075-bit scale and a squared selector; the later complete
irregular-selector packet above now pays and verifies that construction.

The [grouped matrix choices](Papers/research-wip/native-stream-queue/matrix193_grouped_row_choices.md) save
**24 additions** in each complete local source: **2015=1103M+912A** for
four synchronized coordinates and **2041=1115M+926A** with the countdown.
Grouping identical upper actions preserves the exact real/integer zero
relation and the full `LOAD^x TILE*` semantics; off-zero polynomial values
change. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_grouped_row_choices.md)
checks both full arrays, exact degrees192/194 and all counter guards;
fresh normal/optimized replays pass. Fixed-duration counting gives
2042h+7 gates and5h signed witnesses. Unbounded fixed-arity packing
remains unpaid, so the established universal bound remains84.

The [five-register countdown compiler](Papers/research-wip/native-stream-queue/matrix193_countdown_rows.md)
combines four synchronized row coordinates with one signed counter starting
at ordinary x. Its 97 choices force exactly x loader steps before the tile
history, with no phase register or external Pell-index condition. The
complete fixture local source costs **2065 = 1115M + 950A**, degree 194;
initialization costs zero gates and the endpoint costs seven. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_countdown_rows.md) checks the full source,
all-length proof and generic-versus-fixture costs; normal/optimized replays
pass. Unbounded fixed-arity packing remains unpaid, so the universal bound
stays 84.

The [counted-suffix lift](Papers/research-wip/native-stream-queue/matrix195_counted_suffix.md)
gives an exact ordinary-input target for **195 integer matrices in dimension 7**.
A three-coordinate control block forces exactly x suffix letters, eliminating
the separate external Pell-index relation. The target copies x directly and
costs **zero assembly gates**. The [independent review](Papers/research-wip/native-stream-queue/review_matrix195_counted_suffix.md)
checks all 9,555 entries, four actual accepting computations and both proof
directions; fresh normal/optimized replays pass. The singular alphabet is
program-specific, accepting words gain x+1 factors, and the unbounded
product certificate remains unpaid. The universal polynomial bound stays 84.

The [synchronized-row reduction](Papers/research-wip/native-stream-queue/matrix193_synchronized_rows.md)
replaces the actual 193-generator product relation by 96 common tile
choices on four signed coordinates, with an unrestricted equivalence proof.
Its complete local polynomial costs **2039 = 1103M + 936A**, degree 192;
the [independent review](Papers/research-wip/native-stream-queue/review_matrix193_synchronized_rows.md) checks its
source and proof, and normal/optimized replays pass. A fixed-duration
certificate follows by summing nonnegative local factors. Unbounded
packing and the ordinary-input index remain unpaid in this interface.

The [fixed-context transfer](Papers/research-wip/native-stream-queue/matrix193_context_absorption.md)
absorbs both program contexts into the existing 193 generator phases,
reducing conditional target assembly from six to **3=2M+1A operations**.
It preserves ordinary input and exact membership, with a program-specific
fixed generator array. The complete fixture grows from 30 to 72 maximum
coefficient bits. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_context_absorption.md)
checks the unrestricted transfer, all entries and the accepted product;
normal/optimized replays pass. Correct Pell indexing and an unbounded
product certificate remain unpaid; the universal polynomial bound stays **84**.

The [integral-basis target floor](Papers/research-wip/native-stream-queue/matrix193_integral_target_floor.md)
proves that no change of integral unimodular basis lowers those three
generic target gates while retaining first-row injectivity on the entire
inherited group. Every one- or two-gate frame has a lower-unipotent
collision. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_integral_target_floor.md)
checks the unrestricted residue/Pell classification and gate argument.
This leaves projections justified only on smaller product sets open and
is not a universal Diophantine lower bound.

The [rational-basis extension](Papers/research-wip/native-stream-queue/matrix193_rational_target_floor.md)
classifies every rational lattice invariant under the inherited group:
up to scaling there are exactly two. Both yield the same attained
three-gate floor when the entire group remains integral and its first-row
projection remains injective. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_rational_target_floor.md)
checks both unrestricted classifications; fresh normal/optimized replays
pass. Smaller product sets and other projections remain open, and the
exact Pell index and unbounded membership certificate remain unpaid.

The [Gamma1(5) recoding](Papers/research-wip/native-stream-queue/matrix193_gamma1_recode.md)
preserves all 193 generators and twenty letters with **Pell parameter 391**.
Two explicit graphs prove faithfulness and first-row injectivity, giving
the same **6=4M+2A** conditional target assembly as the kernel recoding.
Its largest coefficient uses 30 magnitude bits, versus 29 for the kernel
alternative; total coefficient bits also increase. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_gamma1_recode.md)
checks the graph argument, complete array and accepted product, and fresh
normal/optimized receipts pass. The exact Pell index and unbounded product
certificate remain unpaid; the universal polynomial bound stays **84**.

The [kernel first-row recoding](Papers/research-wip/native-stream-queue/matrix193_kernel_row_projection.md)
keeps all 193 generators while reducing the varying target to two integers.
A kernel subgroup makes each block uniquely determined by its first row;
the complete generic assembly costs **6=4M+2A** from correctly indexed Pell
coordinates. Its Pell parameter is **4417**, and the largest matrix entry
falls to **29 magnitude bits**. The [independent review](Papers/research-wip/native-stream-queue/review_matrix193_kernel_row_projection.md)
checks the full array and projected target. The exact index relation and
unbounded product certificate remain unpaid; the universal bound stays **84**.

The [complete Schreier recoding](Papers/research-wip/native-stream-queue/matrix193_schreier_recode.md) preserves
all193 generators and the same finite-input membership language through
a faithful twenty-letter basis from an explicit19-sheet cover. The
universal block has trace-46 and its square has **Pell parameter1057**, down
from39979681. The [independent full-array review](Papers/research-wip/native-stream-queue/review_matrix193_schreier_recode.md)
reconstructs all3088 new entries, every lower block and the full167-generator
accepting product; author/review normal and optimized replays pass.
Some coefficients grow (maximum31→33 bits). The conditional12-operation
target assembly still leaves its exact index and unbounded membership
relations unpaid, so the universal polynomial bound remains84.

The [positive-monoid obstruction](Papers/research-wip/native-stream-queue/u15_positive_monoid_parabolic_obstruction.md)
extends the parabolic-block exclusion to **every faithful positive-word
encoding into GL2(Z)**. It handles all determinant signs and closes the
weaker-faithfulness route for W=(ab)^3 b². The [integral-case challenge](Papers/research-wip/native-stream-queue/review_u15_positive_monoid_parabolic_obstruction.md)
and [geometric integration review](Papers/research-wip/native-stream-queue/review_u15_positive_monoid_geometric_scope.md)
check the complete trace classification and the published semigroup premise,
including its proper-interval convention. Ten formal identities and seven
nonfaithful fixtures pass normal/optimized replay. This excludes the stated
affine-loader shortcut; the universal polynomial bound remains **84**.

The [faithful parabolic obstruction](Papers/research-wip/native-stream-queue/u15_faithful_parabolic_obstruction.md)
shows that the universal U15 block W=(01)^3 11 stays hyperbolic under
**every faithful SL2(Z) representation**, with a stated GL2(Z) extension.
The proof combines a nonabelian quotient, primitive homology and the
rank-two surface classification; it is not a finite matrix search.
The [independent review](Papers/research-wip/native-stream-queue/review_u15_faithful_parabolic_obstruction.md)
checks the primary surface premise and word argument, and normal/optimized
receipts pass. Thus changing faithful two-by-two matrix constants cannot
make this block an affine input loader. Other physical encodings, higher
dimensions and certificates with additional witnesses remain outside.

The [U15 repeated-block interface](Papers/research-wip/native-stream-queue/u15_unary_block_interface.md) gives an
effective universal family `U_S W^x V_S` in the actual193-generator source,
with the fixed eight-bit input block W=01010111. Its matrix has trace -8942;
every nonempty concatenation of ordinary-symbol codes in this published
encoding is hyperbolic. The even block has an exact Pell-power formula
and a **12=8M+4A** target assembly from correctly indexed Pell coordinates.
Their exact index relation and the unbounded membership certificate remain
unpaid. The [independent review](Papers/research-wip/native-stream-queue/review_u15_unary_block_interface.md) checks
the primary initialization passages, matrix identities and assembly;
fresh normal/optimized receipts pass. This resolves the repeated-block
input interface, while the separate raw-ones affine slice remains unproved.
The complete universal bound stays **84 operations**.

The [matrix power-block analysis](Papers/research-wip/native-stream-queue/matrix193_power_block_obstruction.md)
provides an exact **8=4M+4A unary target loader**, with zero witnesses, for
one valid input family of the actual 193-generator source. Universality of
that unary family and a complete unbounded membership certificate remain
unproved. Its separate decision theorem rules out replacing all accepted
finite-input histories by a computably bounded number of powered constant
blocks, even with shared exponents and Presburger constraints. For fixed
unary templates the accepted set is ultimately periodic. The
[independent review](Papers/research-wip/native-stream-queue/review_matrix193_power_block_obstruction.md) checks
all 3,088 matrix entries, eight live gates and the ordered-language proof;
fresh installed normal/optimized receipts pass. Nonlinear exponent
constraints and witness-dependent bases remain outside this obstruction.
The established universal bound stays **84 operations**.

The [matrix Report32 publication review](Papers/research-wip/native-stream-queue/review_matrix32_publication_20261003.md)
also passes within its stated scope. It checks the original main-body
transcription, two displayed collisions, literal matrix statistics,
declared evaluator charges and initial fiber counts. The fixed semigroup's
inherited universality, external finite-tape encoder, growing certificate
arity and infinite fibers across lengths remain explicit. The prior
197/193-generator reductions are not universal arithmetic bounds.

The [Report38 fixed-lane Boolean fixture](Papers/research-wip/native-stream-queue/fixed_lane_boolean_occurrence38.md)
compares three complete quartics for an occurrence query on an externally
certified affine lane. The [independent affine rewrite](Papers/research-wip/native-stream-queue/review_fixed_lane_boolean_occurrence38_affine.md)
shares its affine producers and saves five additions in every form, giving
complete counts116,125 and **109=42M+67A**. The best has23 natural witnesses
and exact degree four. Each rewritten polynomial is identical to its own
parent on every tuple; the different Boolean forms instead have canonical
natural zero-set bijections. The check reconstructs all715 old/new gates
and413 complete coefficients. Author and review pass installed normal and
optimized replay, and a [separate mathematical cross-read](Papers/research-wip/native-stream-queue/review_fixed_lane_boolean_occurrence38_affine_math.md)
passes. Lane realization and first-hit minimality remain external, so this
is an occurrence component and leaves the universal bound84 unchanged.

The [complete Report30 first-hit fixture](Papers/research-wip/native-stream-queue/original_frame_first_hit30_fixture.md)
reduces one explicit original-frame mass-four orbit certificate to
**35=11M+24A operations, three natural witnesses and exact degree four**.
Shared phase clocks and inequalities remove unnecessary lifts; nonnegative
time excludes the sole extra cycle-index boundary before restoring old slacks.
The [independent review](Papers/research-wip/native-stream-queue/review_original_frame_first_hit30_fixture.md) checks
seven full sources, 404 live gates, 87 residuals, five complete polynomial
identities and 616 zero maps from 88 actual configurations. Fresh normal and
optimized receipts pass. The timed dependency is now read in full; the
35-operation result is fixed-input and belongs to a decidable class. It is
not a universal bound; the established universal polynomial remains **84**.

The [sandpile Report 35/36 intake](Papers/research-wip/native-stream-queue/review_sandpile35_36_intake.md) approves the
finite-prism cubic and its real-orthant upgrade within the stated proof scope.
The [shared arithmetic](Papers/research-wip/native-stream-queue/sandpile_shared_arithmetic35_36.md) saves exactly
**(V+4E) multiplications and E additions** between two paid schedules, giving
natural base costs **54→53,143→136,831→763** at exact degree three. The
[independent review](Papers/research-wip/native-stream-queue/review_sandpile_shared_arithmetic35_36.md) checks all
24 complete sources, 8,788 live gates, 38,012 coefficient entries and 24 complete
zeros from three legal stabilizations; fresh normal/optimized receipts pass.
Arity still grows with the external prism. Real quantifier elimination also
shows that fixed-arity ordinary-input real/natural existence equivalence
would permit only finite or cofinite input sets. A universal packing must
therefore leave that real-exact interface. The minimum remains **84 operations**.

The [auxiliary quotient projection](Papers/research-wip/native-stream-queue/complete85_auxiliary_bezout_projection.md)
lowers the complete universal polynomial to **85=48M+37A operations**, with
**18 positive witnesses and uniform exact degree175**. It replaces the
positive auxiliary pair o,j by one positive T and computes
`V=c(Tf−1)−Rf²`, retaining the paid f-square. A norm gap forces V>0;
restored auxiliary congruences and the retained ratio recover the positive
index sign before the parent compiler theorem is invoked. This gives a
bijection of full positive integer zero sets at the same ordinary input
and fixed program numerals. Off zeros the full polynomials obey an explicit
correction, rather than an equality at unchanged tuples.
The [independent source review](Papers/research-wip/native-stream-queue/review_complete85_auxiliary_bezout_source.md)
reconstructs all85 gates and expands the uniform leading form; the
[mathematical review](Papers/research-wip/native-stream-queue/review_complete85_auxiliary_bezout_math.md)
checks the noncircular positivity, rank, sign and inverse-divisibility proof.
Author and both independent reviews pass fresh installed exact replay.
The comparison-system bound remains74. Earlier entries retain their
historical counts; this result supersedes the minimum86 polynomial bound.

The [ordinary-strong auxiliary projection](Papers/research-wip/native-stream-queue/complete86_ordinary_auxiliary_projection.md)
adds a lower-degree alternative: **86=47M+39A operations,18 positive witnesses,
and uniform exact degree131**. It uses the same computed V, with a separate
ordinary Pell-rank argument proving the divisibility and positivity needed
to restore both deleted coordinates. The full positive zero sets are in
bijection with the ordinary87 parent. Its all-value correction is polynomial
with independent j; setting j=(V+R)/c gives a rational pullback away from c=0.
The [independent source review](Papers/research-wip/native-stream-queue/review_complete86_ordinary_auxiliary_source.md)
reconstructs the complete circuit and both finalizers and expands all seven
factors; the [mathematical review](Papers/research-wip/native-stream-queue/review_complete86_ordinary_auxiliary_math.md)
checks ordinary rank, the auxiliary gap and the positive index sign in order.
All three installed receipts pass fresh replay. The raw propagated degree141
is only an upper bound. Thus the current eighteen-witness choices include
**85 operations/degree175 and86/131**; the comparison-system bound remains74.

The [seven-factor grouping family](Papers/research-wip/native-stream-queue/complete_auxiliary_unit_partition_frontier.md)
adds complete universal polynomials at **89 operations/degree110,91/80,
and93/64**, all with18 positive witnesses. A singleton ordinary strong
residual reuses `strong_difference`, removing two additions from its square.
Every grouping has the same full positive zero set as its own85 or86 parent.
All8,280 declared SOS/one-anchor circuits are reconstructed and recounted;
the five canonical sources **85/175,86/131,89/110,91/80,93/64** are saved in full.
The [independent review](Papers/research-wip/native-stream-queue/review_complete_auxiliary_unit_partition_frontier.md)
agrees on every plan and all762,221 paid gates, and expands the actual factor
coefficients and complete finalist leaders. Both fresh installed receipts pass.
This is an exact frontier within two fixed cores and the stated finalizer
rules; it is not a general circuit lower bound. The minimum stays85.

The [linear-input quotient family](Papers/research-wip/native-stream-queue/complete_linear_auxiliary_quotient_family.md)
adds complete universal polynomials at **87 operations/degree 119,
88/109 and 89/103**, all with **18 positive witnesses**. A fourth complete
88/113 source records the other auxiliary-gap choice. Each restores a full
positive zero of its own saved parent; the ordinary rank and signed auxiliary
argument establish integrality and positivity before invoking that theorem.
The [independent review](Papers/research-wip/native-stream-queue/review_linear_auxiliary_quotient_family.md) checks
all 352 paid gates, expands every coefficient of the 28 factor instances,
and verifies all four full leading forms and both finalizers per source.
Author and review exact receipts pass; a separate mathematical challenge
finds no gap. The reviewed 18-witness choices now include **85/175,86/131,
87/119,88/109,89/103,91/80,93/64**. This is a union of saved constructions,
not a new grouping census or global optimum; the minimum remains 85.

The [linear-core grouping family](Papers/research-wip/native-stream-queue/complete_linear_auxiliary_partition_frontier.md)
adds six complete universal choices: **90 operations/degree 98,92/76,93/60,
94/56,95/50 and96/44**, all with **18 positive witnesses**. Every source has
exactly its immediate parent's full positive integer zero set. Two literal
strong-singleton folds save additions without changing the grouped polynomial.
The author emits and checks all 16,560 declared plans, totaling 1,561,928 gates,
and saves ten complete frontier arrays. The
[independent review](Papers/research-wip/native-stream-queue/review_complete_linear_auxiliary_partition_frontier.md)
reconstructs those ten arrays and all 915 gates, expands all 28 factor
polynomials and ten full leaders, and independently enumerates every weighted
objective and multiplicity. It does not rebuild the unsaved author stream.
Fresh author/review receipts and a separate proof read pass. The resulting
reviewed 18-witness choices include **85/175,86/131,87/119,88/109,89/103,90/98,
91/80,92/76,93/60,94/56,95/50,96/44**. This is a finite comparison of the stated
saved families; the minimum remains 85, with no global optimality claim.

The [auxiliary quotient block audit](Papers/research-wip/native-stream-queue/complete_auxiliary_quotient_block_scout.md)
proves that the exact producer `V=c(Tf−1)−Rf²` needs **3M+2A** in its declared
independent-port model. Its complete Horner and flat rewrites tie the current
85/86 costs. Two sound normalized positive-gap charts cost 88/91 operations,
with degree upper bounds only. All eight sources retain 18 positive witnesses
and the ordinary input. The [independent review](Papers/research-wip/native-stream-queue/review_complete_auxiliary_quotient_block_scout.md)
checks the proof's cancellation cases and both restored `f` consumers; fresh
normal and optimized replays cover all 692 gates. This local minimum excludes
other paid core dependencies and zero-equivalent replacements. It is not a
whole-circuit bound, and the universal minimum remains 85 operations.

The [general eight-lane range transfer](Papers/research-wip/native-stream-queue/group_projective_general_separate_range.md)
now covers the canonical nonempty matrix-history graph family. Separating its
physical range mask from its controller width lowers the uniform exact degree
from **130m+749 to72m+1213**, with no added arithmetic operations; the m8
specialization saves one multiplication. Seven complete saved sources cover
m8,16,32,64. The theorem preserves the projection of positive zeros onto all
outer coordinates, using fresh native extensions. It requires a proved or
paid radix margin and independent canonical coordinates.
The [independent review](Papers/research-wip/native-stream-queue/review_group_projective_general_separate_range.md)
rebuilds all seven arrays, recounts2379 live gates, verifies14 exact-degree
certificates and checks8 genuine accepted outer histories. Both installed
receipts pass fresh replay. This generalizes the matrix route's range packing;
it supplies no numerical universal alphabet or new universal bound.

After the manuscript placements retired the incoming ZIPs, the
[archive replay guide](Papers/research-wip/native-stream-queue/reviewed_report_archive_replay.md) preserves access
to all23 original computational packages:60,110,941 authenticated bytes
from one fixed Git revision. It writes an external cache and a checked link
to current proof sources, leaving every frozen review and pin unchanged.
Normal/optimized replay, independent path/no-overwrite checks, and fresh
signed-index/height receipt replays pass through that cache. The guide maps
permanent reading locations and the actual older command interfaces;
archive copying itself adds no scientific review or arithmetic claim.

The [Reports35–38 placement-snapshot replay](Papers/research-wip/native-stream-queue/reviewed_reports35_38_placement_snapshot_replay.md)
preserves four retired sandpile, negative-index and turmite archives:
**3,075,016 exact historical bytes**, with 24 authenticated member records.
Seventeen records match fixed placement-commit blobs, five match current frozen
sources, and two context notes remain archive-only. This supersedes the
[frozen current-file replay](Papers/research-wip/native-stream-queue/reviewed_reports35_38_archive_replay.md) for
working trees with the published turmite README/article edits. Original
historical bytes remain exact; the later editorial files are not authentication
inputs. All frozen research sources and receipts remain unchanged, and the
three affected sandpile/Report37 receipts replay through the external cache.
This preserves reproducibility and adds no arithmetic or universality claim.

The [literal reversible-source review](Papers/research-wip/native-stream-queue/review_literal_universal_reversible_source16.md)
checks all 141,561 primitive rows of the fixed two-counter machine and their
exact natural-number domain/image disjointness. The source and macro proofs
supply clean-input nonblocking, closing the earlier premise needed for
five-particle periodicity to encode universal halting. Separate proof review
and fresh installed replay pass, including the small complete quartic.
Its finite-tape loader still uses exponential preprocessing, and its degree-four
certificate has 141,565 witnesses per externally fixed source step. Neither
construction supplies a paid ordinary-input, fixed-arity unbounded compiler;
the minimum universal polynomial remains 85 operations. Natural return-time
multipliers must also remain distinct from the paid real-orthant theorem.

The [event-budget and clean-clock intake](Papers/research-wip/native-stream-queue/review_event_budget_clean_clock_intake.md)
distinguishes the finite five-particle scheduler from the fixed-arity,
unbounded three-mass clock theorem. The separate
[direct clean-clock construction](Papers/research-wip/native-stream-queue/three_mass_direct_clean_clock.md) then
saves **six operations and one witness** from each of the four folded report
fixtures: complete costs **597/472/470/473**, with **59/57/57/57 positive
witnesses** and exact degrees **2344/1192/1192/1192**. Clean time itself sets
the height margin, and an enlarged fixed radix proves the clock cannot wrap.
The [independent review](Papers/research-wip/native-stream-queue/review_three_mass_direct_clean_clock.md) reconstructs
all 2,012 paid gates, checks the entire packed clock against all 120 physical
tick rows, and verifies every exact degree. Fresh author and review receipts
pass, with a separate proof challenge finding no gap. These are four fixed
nonuniversal raw-input sources; ordinary-input loading and a numerical
universal source remain unpaid. The universal minimum stays 85 operations.

The [cellular-clock domination intake](Papers/research-wip/native-stream-queue/review_cellular_clock_domination18_intake.md)
finds no gap in Report18's clock comparison within its fixed source templates;
166 saved primitive records reproduce the two startup clocks. This physical
speed improvement supplies no paid ordinary-input loader or smaller arithmetic
compiler. The separate [input-free-height obstruction](Papers/research-wip/native-stream-queue/three_mass_input_free_height_obstruction.md)
rejects a tempting one-addition saving in all four direct clean-clock sources.
An exact endpoint/clock symmetry gives infinitely many full positive zeros
at false fixed-time raw inputs. The
[independent review](Papers/research-wip/native-stream-queue/review_three_mass_input_free_height_obstruction.md)
checks all 2,008 candidate gates, full parent-lift identities, arbitrary-iterate
residual invariance and exact degrees; separate mathematical review passes.
Full positive counterfamilies use the sound parent's native existence theorem;
only outer examples are numerically materialized. The sound parent costs and
universal minimum of 85 operations remain unchanged.

The [lazy ordered-evaluator intake](Papers/research-wip/native-stream-queue/review_lazy_ordered_evaluator19_intake.md)
finds no gap in Report19's finite-support skipping proof. Candidate discovery
must be repeated after each changing factor; malformed inputs can cascade.
Sparse evaluation avoids the enormous factor allocation, but a Diophantine
transfer must still account for skipped-factor validity and event order.
This proof read does not recertify the implementation or add a universal bound.

The [parallel-particle report review](Papers/research-wip/native-stream-queue/review_parallel_particle_reports.md)
checks the new two-involution CA, its sparse evaluator, and its fixed-horizon
natural-witness quartics. An independent reconstruction matches the complete
12,595-term sample polynomial to all1,502 residual squares, checks its full
accepted assignment and rejects1,494 individual witness increments. A separate
4,096-word periodic test confirms the prospective-selection mechanism and
its isolation-only counterexample. Both normal and optimized fresh replays
pass, as does an independent read of the helper and three main proof notes.
The quartic family grows with the fixed horizon; it supplies no fixed-arity
universal or unrestricted finite-fold representation.

The [dimension-independent four-mass review](Papers/research-wip/native-stream-queue/review_dimension_independent_four_mass.md)
checks the new reachability decision theorem in every finite spatial dimension,
under conserved positive symbol weights and at most one unit symbol, together
with its other CA hypotheses. Exact support contacts lie on finitely many
arithmetic rays; successful nonparallel switches are confined to a computable
bounded region. Continuing large-gap motion reduces to a guarded one-counter
system, with a separate absolute-drift cutoff and no-unit-symbol case.
Root and an independent reviewer find no gap. New contact/Cramer/counter
checks and fresh normal/optimized receipts pass. This excludes that mass-four
substrate as a universal finite-observation loader; it supplies no general
CA implementation or universal arithmetic-circuit lower bound.

The [original-frame first-hit intake](Papers/research-wip/native-stream-queue/review_original_frame_first_hit30_intake.md)
checks Report30's conditional argument for complete targets: expanding orbits
have unbounded diameter, so exact configurations cannot repeat. The inherited
timed quartic can then make time a witness while preserving singleton fibers.
This mass-four decidable setting supplies no universal reduction. The next
concrete audit is its inherited timed chart compiler and a fully costed emitted
first-hit polynomial; published witness/residual counts are not gate counts.

The [planar four-particle review](Papers/research-wip/native-stream-queue/review_binary_planar_four_particle31.md)
checks the new binary shuttle rule and independently reconstructs its
614-gate local certificate,693 residuals and complete3,403-term quartic.
Its exact radius6 and Boolean degree45 concern a particular local rule;
the quartic certifies one output bit using614 natural auxiliaries.
The all-input conservation and parameterized orbit proofs pass review,
with separate short orbit checks and fresh normal/optimized receipts.
The specified shuttle has explicit timing and spatial-count formulas.
No universal simulation or fixed-arity unbounded Diophantine encoding is
supplied, so neither614 nor degree4 changes the universal arithmetic bound.

The [Report37 exact-obstruction review](Papers/research-wip/native-stream-queue/review_exact_negative_obstruction37.md)
confirms a full negative-zero criterion for the raw29/positive21 projections,
with only `q,w` left unbounded. It does not establish existence or exclusion;
the inverse problems remain open. Five archived/current source pairs match,
and fresh bounded arithmetic checks pass. Its necessary `F>=q` is incompatible
with the normalized universal source's retained `F+Z<q` bootstrap.
The [Report38 turmite intake](Papers/research-wip/native-stream-queue/review_turmite_first_revisit38_intake.md) checks
polynomial first-revisit detection and exact finite observations, with possible
exponential Boolean expansion. Its shared Boolean-DAG certificate is a proposed
component; first-hit minimality and an ordinary-input universal loader remain
unpaid. Neither report changes the universal operation bound.

The [new negative-index/fiber report review](Papers/research-wip/native-stream-queue/review_incoming_negative_index_fibers.md)
**refutes the exact symmetric signed19 nonlinear-index candidate**: its
complete positive existential projection contains every positive ordinary
input, with infinitely many zeros restoring R<0. The proof incorporates all
transport, packing, input and positive auxiliary obligations, using a free
CRT progression and Pell-ratio density. Four archived sources match the
current files byte for byte; a new checker verifies all eight residuals,
fourteen definitions and the complete finalizer. Raw29/positive21 remain open;
the new family has negative computed W. The sound74 parent and normalized85
construction retain different constraints and are unaffected. The ordinary
native-fiber classification is also consistent, but its auxiliary progression
must not be copied unchanged to the normalized strong equation.

The [canonical height and discrepancy review](Papers/research-wip/native-stream-queue/review_incoming_counterexample_heights.md)
confirms Report34's fixed-family height expansion and its exact rotation
counting term. Unbounded discrepancy rules out the proposed smooth two-term
count with a bounded error; all-orders height expansions do not remove that
obstruction. A separate literal check of all eight signed20 orientation
sources transfers the negative-index family to their corresponding
**eight signed19 children**, using only the forward scale map and retained
strong/linear protections. It does not affect the positive-index parents.
Independent analytic review and fresh normal/optimized receipts pass;
48 formal logarithm coefficients and the complete normal-form factorization
are checked without constructing enormous compiler zeros. No arithmetic
bound or whole-fiber counting theorem is added.

The [matrix and Grill report intake](Papers/research-wip/native-stream-queue/review_incoming_matrix_grill.md)
reconstructs all229 literal directed-semigroup generators and derives a
**197-generator universal subset**, with the same finite-tape target encoder.
This is a generator reduction; its fixed-length quartic companion still has
130r witnesses. The Grill report supplies a complete numerical ordinary-input
universal polynomial at **3,600,546 operations and797,135 positive witnesses**.
Its two releases contain the identical full DAG; the revision proves exact
degree69,339,973. Independent intake checks every paid row, every live input,
all260 finalizer gates and the177 unchanged scientific files. These reports
supply concrete substrate data but do not improve85 operations or instantiate
the inverse-closed Higman alphabet needed by the separate group route.

The [193-generator directed successor](Papers/research-wip/native-stream-queue/group_directed_semigroup193.md)
further reduces that matrix alphabet by keeping `[J1]` as its terminal word.
It retains 91 rewrite rules, four context-copy tiles and one separator, with
the same finite-U15-input target map. All193 matrices are explicit. The saved
accepting derivation uses12 rewrites,83 tiles and167 matrix generators; its
full product equals the unchanged target. Root and an independent reviewer
check the proof, literal arrays and fresh receipt. The largest coefficient
grows from26 to31 magnitude bits, while total entry magnitude bits decrease.
This establishes a smaller universal directed semigroup, with no new
Diophantine gate bound or inverse-closed group claim.

The
[factored first-root construction](Papers/research-wip/native-stream-queue/complete86_factored_first_root.md)
costs **48M+38A**, with **19 positive witnesses and exact degree179**.
Its ordinary-strong alternative costs **87=47M+40A**, with exact degree135;
the [reviewed grouping transfer](Papers/research-wip/native-stream-queue/complete86_first_root_partitions.md)
adds improved operation/degree points88/123,91/102,92/80 and95/54 across
thirteen complete asymmetric bases. Its independent census and fresh replays
pass. Replacing
the supplied first gap by its positive Pell root saves one addition through
`T²−L(L+k)`. A proved bijection preserves the complete positive integer zero
set, ordinary input, both ratio slacks and the full strong equation.
The [source audit](Papers/research-wip/native-stream-queue/review_complete86_first_root_source.md)
and [positive-zero challenge](Papers/research-wip/native-stream-queue/review_complete86_first_root_math.md)
independently verify the result. The source and both review receipts pass
fresh replay. This is a mathematical proof with executable checks, not a
Lean formalization or an unrestricted optimality claim.

The [transport quotient shear](Papers/research-wip/native-stream-queue/complete86_transport_quotient_shear.md)
now lowers those exact degrees to **178 at86 operations** and **134 at87**.
Supplying `t=zplus-w*C` makes the transport factor quadratic. Its unit
condition proves both directions of the positive-zero correspondence before
any native decoding is used. All19 witnesses, other seven factors and full
finalizer remain paid. The [independent full review](Papers/research-wip/native-stream-queue/review_complete86_transport_quotient_shear.md)
and both installed fresh receipts pass. The degree proof is uniform on
valid fixed-program numeral slices; no universal operation saving is claimed.

The [saved-source transfer](Papers/research-wip/native-stream-queue/transport_shear_frontier_probe.md)
and [independent review](Papers/research-wip/native-stream-queue/review_transport_shear_frontier_probe.md)
add **88 operations/degree 122,89/112 and90/108**. These actual complete
circuits are universal upper-bound witnesses with19 positive auxiliaries
under their inherited program recipes. All39 saved circuit transfers and
full finalizers are checked, with uniform exact-degree proofs and both
fresh installed replays passing. No new exhaustive partition search or
maintained public compiler is claimed.

The [complete finite grouping census](Papers/research-wip/native-stream-queue/transport_shear_partition_census.md)
checks298,672 SOS/anchor choices across26 sheared bases, finding no additional
operation/degree pair. It emits all202 per-cost winning complete circuits.
An [independent weighted census and subset calculation](Papers/research-wip/native-stream-queue/transport_shear_weighted_census_independent.md)
agree on every minimum. The separate [full source review](Papers/research-wip/native-stream-queue/review_transport_shear_partition_census.md)
independently reconstructs all202 complete sources and expands their entire
polynomials with exact integer coefficients. All three installed receipts
pass fresh replay. This rules out further gains only within that specified
grouping family.

The [literal asymmetric74 transfer](Papers/research-wip/native-stream-queue/complete74_asymmetric_scale_transfer.md)
changes only X=wq³ to X=wq in the actual raw30, positive22 and signed20
sources, keeping Y=sq³. Their comparison costs remain74 and full SOS costs
130/106/100, while exact degrees fall to **44/68/68**. The inverse
w_old=w_new/q² is proved integral and positive at every positive zero
using the native equations before invoking the selected symmetric theorem;
the signed20 argument does not assume omitted input positivity early.
The [mathematical review](Papers/research-wip/native-stream-queue/review_complete74_asymmetric_scale_math.md) and
[independent source/API review](Papers/research-wip/native-stream-queue/review_complete74_asymmetric_scale_source.md)
pass, as do all three installed fresh receipts. This is a complete
positive-zero transfer on valid compiler slices, with no operation saving.

The [complete74 equation-orientation family](Papers/research-wip/native-stream-queue/complete74_equation_orientation_census.md)
saves56 complete same-zero comparison/SOS sources. Reversing available
retained definitions and substituting protected auxiliary values gives
exact degrees **20/48/64** at unchanged SOS costs **130/106/100**, with
30/22/20 positive witnesses and74=40M+34A comparison operations.
Symmetric/asymmetric minima are20/20,56/48,84/64. Every defining and
protecting comparison remains paid; this is zero-set equivalence, not
an unconditional identity between the changed polynomials. The
[independent source review](Papers/research-wip/native-stream-queue/review_complete74_equation_orientation_source.md)
and [independent symbolic-degree review](Papers/research-wip/native-stream-queue/review_complete74_equation_orientation_census.md)
pass: all56 circuits,6,656 paid gates,856 residuals and96 unchanged protecting
residuals are checked. The degree review retains all six fixed numerals
symbolically and certifies a nonvanishing maximal leader for every source.
All three installed receipts pass fresh replay; the74/86 bounds are unchanged.

The [asymmetric cross-cone scout](Papers/research-wip/native-stream-queue/complete74_asymmetric_cross_cone_scout.md)
checks18 complete reassociations of the scale and packing cones, finding
no operation saving. Five multiplications are necessary only in its stated
four-output monomial model; the broader74-operation optimum is not proved.
All full sources and finalizers are saved, and fresh receipt replay passes.

The [retained-index and quotient shift census](Papers/research-wip/native-stream-queue/complete74_index_transport_affine_scout.md)
and [independent review](Papers/research-wip/native-stream-queue/review_complete74_index_transport_affine_scout.md)
check243 complete schedules across the raw30, positive22 and signed20 sources.
Shifts in {-1,0,1} on r,j,h,zquot, with all consumers and finalizers paid,
leave the minimum at **74=40M+34A**; SOS minima remain130/106/100 with exact
degrees52/84/84. The twelve minimum schedules have positive-zero bijections:
pretyping packing excludes a restored zero index, and the main and strong
norms exclude a restored zero auxiliary quotient. The other231 schedules
claim only all-value affine pullbacks. Both installed receipts pass fresh
replay. This is a finite grammar result, not a general affine lower bound.

The [nonlinear first-index scout](Papers/research-wip/native-stream-queue/complete74_nonlinear_index_projection_scout.md)
emits three full graph projections using `r=actual_k-h*UM-1`, paying both
remaining r consumers. Certificate cost stays74; removing one comparison
and coordinate gives full SOS counts127/103/97, exact degrees52/84/84 and
29/21/19 retained positive-coordinate interfaces. The raw29/positive21
variants remain provisional. The exact symmetric signed19 variant is now
refuted by the incoming full counterexample reviewed above: every positive
ordinary input has positive witnesses with negative restored r. The packing
remainder excludes zero but does not by itself exclude a negative index.
The [independent source-only review](Papers/research-wip/native-stream-queue/review_complete74_nonlinear_index_projection.md)
confirms all three complete graphs, costs and exact degrees while leaving
the positive inverse unproved. Both installed receipts pass fresh replay.
No established universal bound or witness record changes.

The [signed first-index bootstrap](Papers/research-wip/native-stream-queue/review_complete74_nonlinear_index_bootstrap.md)
recovers p≥13, the ordinary auxiliary rank and r≡±p modulo c for all three
nonlinear projections without assuming r>0. Raw30/positive22 further force
q even and r=±p; a negative branch has2n+p−1=vE with1≤v≤3q+2. A parametric
positive auxiliary construction realizes r=−p at arbitrarily large rank
indices, so auxiliary signs alone cannot remove that branch. This is not
a full negative compiler zero. The subsequent incoming proof now supplies
such full zeros for signed19; the raw29/positive21 inverse remains unresolved.
Root checked this historical bootstrap and its installed exact receipt;
no established universal bound changes.

The [negative-index refinement](Papers/research-wip/native-stream-queue/complete74_negative_index_refinement.md)
further proves, for raw30/positive22, that the input Pell index is e=u or
uA. On r=−p, the odd defect d=2n−p satisfies **4^d>X≥q³**, hence d≥7;
for fixed q,X,Y and bounded representative v there is at most one main
index p satisfying the ratio. The proof uses exact recurrence bounds and
residue windows without assuming p<a or invoking positive-r soundness.
Root checked the full proof and source; fresh installed replay passes.
The even input-index alternative and high defects remain unresolved.
Signed20 lacks the needed positive gap/bounds; no universal bound changes.

The [shared macro automaton](Papers/research-wip/native-stream-queue/group_macro_automaton_sharing.md) lowers the
complete fixed-table matrix polynomial from **443=179M+264A** to
**414=169M+245A**, with83→75 positive witnesses and47 comparisons.
Sharing one common continuation reduces the padded edge table16→8;
a general chronological flow adapter handles the resulting branching graph.
The ordinary input24x+12, all matrix endpoints and the paid radix margin16
remain. The [independent review](Papers/research-wip/native-stream-queue/review_group_macro_automaton_sharing.md)
checks exact unbounded language equivalence, all five complete schedules,
235 residual identities and2,227 paid live gates, and proves exact degrees
304/208. Author and review pass fresh installed replay. Cross-graph
correspondence is existential input-language equivalence with fresh native
extensions, not a full polynomial identity or witness bijection. This fixture
is not a universal alphabet; the74/86 universal bounds and later projective
compiler are unchanged.

The [two native coefficient factorizations](Papers/research-wip/native-stream-queue/group_macro_factored_coefficients.md)
then save two more multiplications in each complete source. The shared form
costs **412=167M+245A**, with comparison source272=120M+152A, the same47
equations and75 positive witnesses: **443→412** overall. The supplied k
and both triangular roots remain literal; this step preserves the entire
polynomial at every supplied tuple within each graph. The
[independent review](Papers/research-wip/native-stream-queue/review_group_macro_factored_coefficients.md) reconstructs
all five sources,235 residuals and finalizers, and2,217 paid polynomial gates.
Author and review pass fresh installed replay. Their degree fields remain
upper bounds304/208; the separate parent exact-degree proof and polynomial
identity also establish unchanged exact degrees. No universal bound changes.

The [shared projective macro compiler](Papers/research-wip/native-stream-queue/group_projective_shared_macro_automaton.md)
transfers continuation sharing to the complete one-kernel product-scale/tail
architecture. The explicitly emitted private/shared sources cost
**236=99M+137A →230=98M+132A**, with34→33 positive witnesses, six comparisons
and exact degree1789. Both graphs already use eight lanes; the saving is
six operations and one edge witness, with the ordinary input and positive
height constructor retained. These are bounded schedule results, not
packing optima. **This fixture's positive-input language is empty**: its
fourth coordinate never changes to the required endpoint. It is an
arithmetic compiler benchmark, not a new universal bound or an accepting
computation example. The general branching-flow/native-interface proof
preserves the existential input language; different graphs and lane maps
do not have the same polynomial. The [independent review](Papers/research-wip/native-stream-queue/review_group_projective_shared_macro_automaton.md)
checks both saved winners:466 paid live gates,18 full graph coefficients,
366 retained-register identities, both complete outputs, and two independent
full coefficient expansions proving degree1789. The other28 schedules
receive metadata checks only. Author and review pass fresh installed exact
replay; the established74/86 universal bounds are unchanged.

The [inverse-graph folding theorem](Papers/research-wip/native-stream-queue/group_inverse_stallings_controller.md)
now permits changing physical word spellings while preserving the evaluated
matrix subgroup. An identity-connector proof covers every fold, including
folds at the base vertex; fresh histories and height recover the same
existential projective input predicate. Its explicit inverse-closed table
has a canonical **28-edge,13-state,32-lane** core. Four construction routes,
54 folds,378 individual path lifts and independent spanning-tree bases
verify the saved graph. Root checked the full proof/source and fresh
installed receipt replay passes. This packet has no complete arithmetic
ledger; fewer graph vertices alone do not establish an operation saving.
The universal alphabet remains uninstantiated and the74/86 bounds unchanged.

The [nonempty inverse-macro compiler](Papers/research-wip/native-stream-queue/group_projective_inverse_macro_sharing.md)
now emits four complete sources for one proper, nonempty ordinary-input
predicate. Original private paths cost492; exact word-language sharing
costs432; equivalent Nielsen generators give **371=150M+221A**,54 positive
witnesses, six comparisons and exact degree4909. The folded28-edge graph
costs376 under general weighted flow, illustrating why fewer states do
not imply fewer operations. Input2 has a genuine124-step accepting outer
history; a modulo5 obstruction excludes input1. Positive native extensions
are proved, not materialized. All height/input conditions remain. The
numerical alphabet is not asserted universal; the74/86 bounds are unchanged.
The [independent review](Papers/research-wip/native-stream-queue/review_group_projective_inverse_macro_sharing.md)
checks all four complete arrays:1,671 paid live gates,144 outer/native
polynomial identities,740 retained registers,24 complete comparisons and
eight exact-degree certificates. Eight genuine accepting outer fixtures
pass. The60-schedule census is checked as metadata; the other56 arrays
are not independently reconstructed. Author and review pass fresh installed
exact replay, including the direct pretyping margin B≥608>m.

The [unit top mask](Papers/research-wip/native-stream-queue/group_projective_unit_top_mask.md) separately saves
one multiplication in the complete product-scale/tail compiler: the retained
power T2 replaces the paid product2*T2. Strict native-field positivity still
holds before radix typing, and both masks give the same lower AND condition.
The three saved full sources improve244→**243=102M+141A**,236→235 and230→229,
with unchanged witnesses, comparisons and exact degrees2829/1789/1789.
This preserves the full positive-zero projection to outer coordinates with
fresh native witnesses, not the whole polynomial or the native tuple.
These saved tables are arithmetic benchmarks with empty endpoint predicates;
the general fixed-table theorem gives no new numerical universal bound.
The [independent review](Papers/research-wip/native-stream-queue/review_group_projective_unit_top_mask.md) checks
all707 paid gates and complete changed interfaces, all old/new finalizers,
and three independent dense degree expansions. It proves the exact full
polynomial correction and its strictly lower degree. Author and review
pass fresh installed exact replay; all predecessor bytes are unchanged.

The [nonempty mask tradeoff](Papers/research-wip/native-stream-queue/group_projective_nonempty_mask_frontier.md)
composes the unit top mask with the actual Nielsen compiler, giving
**370=149M+221A at exact degree4909**. A second complete source pays one
multiplication for J*R8(P), keeps J*R32(P) for the controller, and shortens
the range-body scale P72→P48: **371=150M+221A at exact degree3517**.
Both retain54 positive witnesses, six comparisons, all17 finalizer gates
and every height/input obligation. Pretyping block bounds and the typed
low-eight mask identity preserve the full outer-coordinate projection
with fresh native extensions. Inputs2 and7 have genuine accepting outer
histories; no complete native Pell zero is materialized. These are two
saved sources, not a global frontier or a numerical universal improvement.
The [independent review](Papers/research-wip/native-stream-queue/review_group_projective_nonempty_mask_frontier.md)
reconstructs both complete arrays and all741 live gates, proves24 graph/scale
and31 joined scalar polynomials, checks740 retained registers and both
full finalizers, and independently expands both whole polynomials for exact
degree. Four new accepting outer fixtures use doubled height choices.
Author and review pass fresh installed exact replay; all predecessor bytes
remain unchanged.

The [direct-height obstruction](Papers/research-wip/native-stream-queue/group_projective_height_projection_obstruction.md)
rejects deleting D=u+height_slack from the projective compiler. An actual
32-letter macro table has no accepted positive ordinary input, but the
complete projected source admits x=511 and infinitely many more inputs.
Changing only initial unselected history digits absorbs the input carry;
all outer equations, range typing and the full prescribed AND still hold.
The saved464/463-operation parent/candidate are fully paid examples, not
optima or the separate244/243 ten-letter case. The
[independent review](Papers/research-wip/native-stream-queue/review_group_projective_height_projection.md) checks
927 paid gates,29 outer polynomials,463 full register identities and the
positive component-native extension. Both installed receipts pass fresh
replay; finite outer fixtures explicitly use native placeholders, while
full false-zero existence is proved parametrically. Valid parents and the
74/86 universal bounds remain unchanged.



The [affine-port scout](Papers/research-wip/native-stream-queue/complete86_affine_port_scout.md)
and [independent census](Papers/research-wip/native-stream-queue/review_complete86_affine_port_scout.md)
also check874 complete circuits from six joint-root schedules and one local
rewrite. Their minimum remains86, with127 ties, preserving the entire
polynomial and degree179. Both fresh receipts pass. This finite negative
result is not a global lower bound. Its separate85-operation coordinate
lead is rejected by the [complement-port obstruction](Papers/research-wip/native-stream-queue/review_complete86_complement_port_math.md)
and [independent challenge](Papers/research-wip/native-stream-queue/review_complete86_complement_port_independent.md):
the modified source has complete positive zeros for every positive input,
including a negative restored parent witness. The parametric proof keeps
program constants fixed; finite checks verify the source and supporting
components without materializing the full auxiliary Pell tower. Both
fresh receipts pass. The valid86 source and universal bounds are unchanged.

The [two-move extension](Papers/research-wip/native-stream-queue/complete86_two_move_scout.md)
and [independent census](Papers/research-wip/native-stream-queue/review_complete86_two_move_scout.md)
check **66,673 complete circuits** after the same six starting schedules.
The minimum remains **86**, with2,661 ties; no multiplication/addition
tradeoff improves on48M+38A. Exact local identities preserve the entire
polynomial and its original coordinates. Both fresh receipt replays pass.
The result covers at most two specified local moves, with no cost pruning,
and is not an unrestricted lower bound.

The [marked-word obstruction](Papers/research-wip/native-stream-queue/complete86_marked_word_obstruction.md)
rejects a separate83-operation shortcut. Supplying the packed word directly
drops a width bound, allowing an accepting certificate atx to acceptx+N
with the same program numerals and all19 witnesses positive. A singleton
language gives a false ordinary input. The
[independent review](Papers/research-wip/native-stream-queue/review_complete86_marked_word_obstruction.md)
and both fresh replays pass. This rules out these specific83/84 sources;
it is not a general lower bound.

The [complete six-unit census](Papers/research-wip/native-stream-queue/complete_six_unit_partition_frontier106.md)
now gives **106 operations at exact degree42**, **108 at degree28**, and
**110 at degree24**, each with24 positive witnesses. A paid bound-unit
subtraction and regrouping preserve the full positive integer zero set.
All151 complete sources are emitted;77 also have a stronger unrestricted
integer-zero theorem. The additional74 use a first-norm sign proof requiring
positive coordinates. The [independent review](Papers/research-wip/native-stream-queue/review_complete_six_unit_partition_frontier106.md)
reconstructs every circuit, correction and exact leading form from the
separately authored scout. Author, scout and review receipts pass fresh
replay. These replace the reviewed five-unit points107/42,109/28,111/24
and extend the86/178 through98/44 catalogue, whose earlier points use19
witnesses. Ordinary input and unbounded duration remain paid. The minimum
operation bounds stay74/86; no global optimality claim is made.

The [eager Tree occurrence-flow reduction](Papers/research-wip/native-stream-queue/eager_tree_occurrence_flow.md)
saves **N−1 additions** in the complete N-row quartic certificate, giving
27N²+124N+9 operations with unchanged natural witness count. Incoming flow
excludes reachable cycles, and replacing unreachable rows restores a parent
certificate for the same input/output triple at the sameN. The
[independent full review](Papers/research-wip/native-stream-queue/review_eager_tree_occurrence_flow_full.md)
and fresh replays pass. N remains external, so this is a finite-certificate
improvement without a new universal operation bound or uniqueness theorem.

The [Tree root projection](Papers/research-wip/native-stream-queue/eager_tree_root_projection.md)
then eliminates3N+1 natural witnesses and, with static cleanup, gives
**27N²+93N+9 operations forN>=2** (141 forN=1), still at exact degree4.
Graph normalization preserves represented triples at the sameN; the direct
coordinate correspondence holds only on the normalized parent slice. Its
[independent review](Papers/research-wip/native-stream-queue/review_eager_tree_root_projection.md)
and both fresh receipts pass. The universal operation bound is unchanged.

The [triangular Tree compiler](Papers/research-wip/native-stream-queue/eager_tree_triangular_projection.md)
further removes all rank coordinates by ordering each premise after its
caller. The complete quartic costs **(21N²+221N+40)/2 operations** with
static cleanup and(3N²+33N)/2 natural witnesses. AtN=8, the original
2,736-operation/344-witness certificate becomes1,576 operations/228 witnesses.
Its [independent review](Papers/research-wip/native-stream-queue/review_eager_tree_triangular_projection.md)
and fresh replays pass. Equality of represented triples holds at each
externalN; no fixed-arity universal bound or unique certificate is claimed.

The [Tree constructor projection](Papers/research-wip/native-stream-queue/eager_tree_constructor_projection.md)
saves another **15N operations and5N witnesses**, at the cost of raising
the exact degree to10. With static cleanup its full count is
**(21N²+191N+40)/2**, with(3N²+23N)/2 natural witnesses. AtN=8 this is
1,456 operations and188 witnesses. Polynomial restoration gives a bijection
with all natural zeros of the triangular parent at the sameN. The
[independent review](Papers/research-wip/native-stream-queue/review_eager_tree_constructor_projection.md)
and both fresh receipts pass. This finite cost/degree tradeoff leaves the
universal operation bounds unchanged.

The [coded Tree lookup reduction](Papers/research-wip/native-stream-queue/eager_tree_coded_lookup_scout.md)
then combines each triple of field comparisons using a zero-preserving
injective natural code. AtN=8 it lowers the complete count from1,456 to
**1,172 operations at degree10**, or **1,156 at degree12** in a separate
chart. Both retain188 natural witnesses and exactly the same natural zero
tuples. The [independent review](Papers/research-wip/native-stream-queue/review_eager_tree_coded_lookup_scout.md)
checks all416 schedules and their full polynomial corrections; author and
review receipts pass fresh replay. The prototype coversN=1..8, with general
externalN count formulas and proof. No fixed-arity universal bound changes.

The [Tree pointer-product projection](Papers/research-wip/native-stream-queue/eager_tree_pointer_product_scout.md)
then removes the pointer witnesses by expressing membership in the later
row codes as a vanishing product. AtN=8 it costs **1,001 operations with102
natural witnesses**, at exact degree72. Its theorem preserves existential
solutions over the retained row fields; parent lifts can be nonunique.
The [independent full review](Papers/research-wip/native-stream-queue/review_eager_tree_pointer_product_scout.md)
and fresh replays pass. The degree10/12 alternatives remain useful, and
externalN still prevents claiming a new fixed-arity universal bound.

The [Tree terminal-row projection](Papers/research-wip/native-stream-queue/eager_tree_terminal_projection.md)
then removes three terminal coordinates, saving31 operations in every form.
AtN=8 the complete polynomial now costs **970 operations with99 natural
witnesses**, at degree72; atN=1 it costs46 at degree6. The
[independent review](Papers/research-wip/native-stream-queue/review_eager_tree_terminal_projection.md)
and both fresh replays pass. This preserves existential solutions over all
retained coordinates; the full parent has nonunique terminal-field fibers.
ExternalN and the universal74/86 bounds remain unchanged.

The [Tree leaf-tag projection](Papers/research-wip/native-stream-queue/eager_tree_leaf_tag_projection.md)
then removes one witness per row with the natural-integer guard s(s−1).
It saves another2N−1 additions, reaching **955 operations and91 witnesses
atN=8**, with exact degree72. The complete natural zero sets are in bijection
with the terminal parent's, but this requires the stated integer domain.
The finalizer mixes unsquared nonnegative guards with residual squares.
The [mathematical challenge](Papers/research-wip/native-stream-queue/review_eager_tree_leaf_tag_math.md)
and [full source review](Papers/research-wip/native-stream-queue/review_eager_tree_leaf_tag_projection.md)
pass, as do all three fresh replays. ExternalN and the universal74/86 bounds
are unchanged.

The [Tree direct-root projection](Papers/research-wip/native-stream-queue/eager_tree_direct_root_projection.md)
then uses the ordinary input/output ports directly as the root fields,
saving **9=3M+6A operations and3 witnesses** in all16 complete forms.
With static cleanup it reaches **946=394M+552A operations,88 natural
witnesses and exact degree72 atN=8**; atN=1 it costs **36 operations with4
witnesses and exact degree6**. The full polynomial is identical to the
leaf-tag parent's after restoring those three aliases. Restoration is
unconditionally natural and gives a full natural-zero bijection with that
immediate parent. The finalizer has7N−3 squares andN unsquared integer guards.
The [independent review](Papers/research-wip/native-stream-queue/review_eager_tree_direct_root_projection.md)
and author receipts pass fresh root replay. ExternalN and the universal74/86 bounds remain
unchanged.

The [coded suffix-membership interface](Papers/research-wip/native-stream-queue/eager_tree_beta_membership_interface.md)
costs **16 operations**, or17 with a guard, and uses four natural witnesses.
It supplies a local component for compressing Tree certificates, plus an
explicit bounded-universal formula for the whole row table. A checked false
acceptance shows why code entries must be tied to actual rows. Compiling
that complete consistency condition into a counted polynomial remains open.
The [independent review](Papers/research-wip/native-stream-queue/review_eager_tree_beta_membership_interface.md)
and both fresh replays pass. The16/17 counts are component costs and do not
improve the universal bound.

The [three-query successor](Papers/research-wip/native-stream-queue/eager_tree_beta_three_query_sharing.md)
shares index arithmetic and guards to reduce the complete local batch from53
to **50 operations**, or51 with the shared tag computed internally. It
preserves the whole polynomial, twelve witnesses and exact degree7. Target
arithmetic and complete table verification remain outside this local count.
The [independent review](Papers/research-wip/native-stream-queue/review_eager_tree_beta_three_query_sharing.md)
and both fresh replays pass.

The [Waterfall range-lane audit](Papers/research-wip/native-stream-queue/waterfall_packed_range_obstruction.md)
proves that the aggregate packed bound alone still permits false tape
histories. The [independent review](Papers/research-wip/native-stream-queue/review_waterfall_packed_range_obstruction.md)
verifies a general dyadic-base family against both actual raw compiler
forms. The retained range lane correctly rejects it. This concerns the raw
history interface and establishes no false ordinary-input or full Pell zero.

The [corrected Grill halt bridge](Papers/research-wip/native-stream-queue/grill_tag_halt_bridge.md)
and its [independent review](Papers/research-wip/native-stream-queue/review_grill_tag_halt_bridge.md)
prove halting equivalence at the exact encoded width, including cleanup.
The [paid exact-width loader](Papers/research-wip/native-stream-queue/grill_tag_exact_width_loader.md)
now supplies canonical binary(x+1) input and fixes the queue width. Its
complete1,568-phase parent illustration costs16,291 operations and has an
[independent source/proof audit](Papers/research-wip/native-stream-queue/review_grill_tag_exact_width_loader.md).
Both fresh receipts pass. A numerical universal recognizer and its
ordinary-input language theorem remain open.

The [two-cone recoder transfer](Papers/research-wip/native-stream-queue/native_binary_recoder_factored128.md)
reduces that exact-width example to**16,289** operations and the complete
inline binary recoder to**128** (229 for its degree40 SOS polynomial).
All complete polynomials and coordinates are unchanged; independent review
and fresh receipts pass. These remain component and fixed-program results.

The [three-mass raw-history bridge](Papers/research-wip/native-stream-queue/three_mass_unbounded_interface.md)
now represents unbounded fixed-source reachability with an exact physical
clock. Its [independent review](Papers/research-wip/native-stream-queue/review_three_mass_unbounded_interface.md)
checks all four complete examples and the proof excluding clock wrap.
A numerical universal source and its full circuit remain unexpanded; no
universal bound is inferred from these raw examples. The
[native first-coefficient transfer](Papers/research-wip/native-stream-queue/native_pell_factored_first_coefficient.md)
gives the historical predecessor totals597/472/470/473 and a63-operation
prescribed binary AND certificate. All six complete polynomials are unchanged; the
[independent audit](Papers/research-wip/native-stream-queue/review_native_pell_factored_first_coefficient.md)
and both fresh receipts pass.

The [unbounded endpoint successor](Papers/research-wip/native-stream-queue/three_mass_unbounded_endpoint_projection.md)
now emits four full sources at **594/469/467/470 operations**, each saving
**3=1M+2A operations and one positive witness**, with 19 comparisons.
The exact signed pullback `F=y, eta_old=eta+K` gives a natural-zero bijection
only onto the parent's `eta_old>K` slice. The retained global bound forces
a nonempty history; chronological digit cancellation excludes zero output
before restoring the positive endpoint. Fresh larger-height completeness
preserves the same fixed-program raw natural `(x,y,T)` relation and exact
clock. The [independent review](Papers/research-wip/native-stream-queue/review_three_mass_unbounded_endpoint_projection.md)
checks all four full graph identities and the domain proof; both installed
receipts pass fresh root replay. This does not supply a new ordinary universal input loader
or improve the 74/86 bounds. The input-bridge counts below retain their
frozen predecessor sources.

The [target-free height](Papers/research-wip/native-stream-queue/three_mass_target_free_height.md)
then saves another **two additions**, reaching **592/467/465/468** with all
19 comparisons retained. Direct soundness works with `h=n_initial+T+eta>=2`;
fresh-height completeness preserves the same raw input/output/clock triples.
The signed parent substitution can make its slack negative, so no positive
witness bijection is claimed. Author,
[math/probe review](Papers/research-wip/native-stream-queue/review_three_mass_target_free_height_math.md)
and [full maintained-source review](Papers/research-wip/native-stream-queue/review_three_mass_target_free_height.md)
pass fresh installed replay. All four complete polynomial identities and
seven maintained APIs are independently checked. Universal bounds stay74/86.

A [reviewed clock-deletion obstruction](Papers/research-wip/native-stream-queue/review_three_mass_time_free_height_obstruction.md)
shows why the same height cannot simply omit time for a multistep program.
The complete incdec proposal accepts time137438954087 instead of616 with
unchanged native witnesses. The proof applies to any accepted path of at
least two positive-tick steps in this clock scheme. One-step programs are
separate exceptions. Both installed source and review receipts pass.

The [one-step exception](Papers/research-wip/native-stream-queue/three_mass_one_step_height.md)
and [bounded independent review](Papers/research-wip/native-stream-queue/review_three_mass_one_step_height.md)
verify the separate466/464/467 examples. Their actual tables force one
step, making the retained positive clock quotient exact without a time
bound in the height. Both installed replays pass. These simple fixed-program
relations provide no improvement for unbounded universal computation.

The [paid three-mass input bridge](Papers/research-wip/native-stream-queue/three_mass_exponential_input_bridge.md)
adds54 operations to load payload2^(96x) for positive ordinary x, giving
complete fixed-source totals651/526/524/527. Its sum-of-squares finalizer
preserves the existing degree upper bounds; independent composition review
and fresh receipts pass. This proves the input relation for four specified
machines. The double-layer construction below supplies a universal input
protocol; its numerical universal table remains to be expanded.

The [prime-power source theorem](Papers/research-wip/native-stream-queue/three_mass_prime_power_input_theorem.md)
now gives that explicit ordinary-input protocol using Morita's original
tuple-preserving and prime-product simulations. The
[double-exponential arithmetic bridge](Papers/research-wip/native-stream-queue/three_mass_double_exponential_input.md)
pays for its two exponent layers: four complete fixed-source examples cost
705/580/578/581 operations. Independent source and circuit reviews pass.
These costs exclude the unexpanded universal simulation and division tables;
the source theorem does not establish a numerical universal operation bound.

The [geometry component](Papers/research-wip/native-stream-queue/group_linked_binary_geometry46.md)
now costs46 operations with a shared scale, or48 with its scale computed.
Its full SOS costs84/86 and has exact degree28; independent complete
polynomial expansions pass. The shared form retains its external scale
hypothesis, and neither form includes a complete computation.

The progress entries below preserve their historical counts and contemporary
benchmark statements; the current complete numerical bounds are74/86.
The preceding complete
[fixed-table matrix compiler](Papers/research-wip/native-stream-queue/group_projective_label_aligned_lanes.md)
has an illustrative **228-operation certificate / 245-operation polynomial
(104M+141A)**, six equations, 36 positive witnesses and degree3504.
Its numerical universal alphabet is not instantiated. Mortality now has
[a 4D quadratic loader costing3](Papers/research-wip/native-stream-queue/group_weighted_reset_mortality4.md)
and [a 5D affine loader costing2](Papers/research-wip/native-stream-queue/group_affine_bipartite_mortality5.md);
the separate independent-gamma87 candidate
remains unresolved under the [compiler/order filters](Papers/research-wip/native-stream-queue/complete75_gamma87_compiler_order_filters.md).
The [completed nine-report review](Papers/research-wip/native-stream-queue/incoming_substrate_review_2a8a39599.md)
validates the recent spectral, clock, polynomial-history, boundary, sandpile,
conservative-signal and membrane constructions within their stated domains.
Original replays and checked repairs are preserved with exact receipts.
The sandpile source loses three witnesses/rows per vertex; a forced membrane
prefix removes2,811 witnesses at external bounded horizon. These are finite
certificate reductions, with no change to the universal87-operation bound.

The [complete direct U15 partition frontier](Papers/research-wip/native-stream-queue/u15_unit_partition_frontier.md)
gives **511/4881,513/3120,515/2116,517/1936** (operations/exact degree),
all with211 multiplications and87 positive witnesses. In particular,517
retains degree1936 using six fewer operations than the ungrouped523 source.
The search emits all877 partitions and4,140 SOS/single-anchor schedules;
its optimum is confined to that finite family. The
[independent source review](Papers/research-wip/native-stream-queue/review_u15_unit_partition_frontier.md)
and [separate mathematical census](Papers/research-wip/native-stream-queue/review_u15_partition_math.md)
confirm the frontier. The [composed compiler](Papers/research-wip/native-stream-queue/u15_packed_composed_units511.md)
also retains raw323/degree3464. Ordinary input and unbounded duration remain
paid. The overall87-operation universal benchmark is unchanged.

The preceding [combined direct U15 compiler](Papers/research-wip/native-stream-queue/u15_packed_joint_affine536.md)
costs **536=219M+317A operations**, with87 positive witnesses and31
comparisons including ordinary input; the raw interface costs338. Fifteen
positive loader definitions, reused powers, normalized tape residuals and
joint affine sharing save75 operations from611. The full positive-zero
bijection and immediate-parent polynomial identity have separate source
certificates and an [independent review](Papers/research-wip/native-stream-queue/review_u15_joint536.md).
Exact degree1936 is retained. The overall87-operation universal bound is unchanged.

The [centered-state U15 compiler](Papers/research-wip/native-stream-queue/u15_packed_centered_states611.md)
further reduces this direct tape route to **611=239M+372A operations**,102
positive witnesses and46 comparisons, including ordinary input; raw368.
Symmetric state-code differences and the computed identity P=(B-1)J+1 save
another10 operations while preserving every residual and the full polynomial
on all tuples. The [independent review](Papers/research-wip/native-stream-queue/review_u15_centered611.md) checks
actual emitted identities and complete costs. Exact degree1936 transfers;
the overall87-operation universal bound remains unchanged.

The [grouped U15 compiler](Papers/research-wip/native-stream-queue/u15_packed_grouped_projections621.md)
reduces this direct tape route to **621=252M+369A operations**, with102 positive
witnesses and46 comparisons, including ordinary input. Its raw interface costs378.
Fourteen paid source-state sums save25 later additions. Exact affine expansion
and downstream expression identities prove the complete polynomial is unchanged
on every supplied tuple; exact degree1936 and all witness conventions transfer.
The [independent review](Papers/research-wip/native-stream-queue/review_u15_grouped621.md) verifies the full source,
costs and public interfaces. The overall87-operation universal bound is unchanged.

The [composed packed U15 compiler](Papers/research-wip/native-stream-queue/u15_packed_composed_truth646.md)
costs **646=252M+394A operations**,102 positive witnesses and46 comparisons,
including ordinary input. Its raw interface costs403 operations and51 witnesses.
Three paid disjoint-tag gates allow three native truth witnesses and their
comparisons to be eliminated. Positivity follows from the retained head and
aggregate bounds before any AND typing. Exact signed graph restoration is to
the newly tagged parent; the original outer relation is preserved with fresh
history-native witnesses. All input, range, controller and unbounded-duration
costs remain paid. The state relabeling saves a further multiplication.
The [separate degree certificate](Papers/research-wip/native-stream-queue/u15_packed_exact_degree1936.md)
proves exact degree1936 on every fixed program slice for all12 emitted forms
of the baseline, relabel, tagged and composed sources. The frozen compiler
metadata remains upper-bound-only. The global87 bound is unchanged.

The [state-relabeled packed U15 tape compiler](Papers/research-wip/native-stream-queue/u15_packed_state_relabel652.md)
gives **652=254M+398A operations**, 105 positive witnesses and formal degree
at most1936, including the ordinary-integer input conversion. Its raw natural
half-tape interface costs409 operations and54 witnesses. One joined AND pays
for the29-rule controller, tape ranges and selected fields; the product scale
recovers an unbounded common run length with fixed arity. The four positive
program numerals have an effective valid-slice recipe. Independent reviews
check every emitted residual, the full source composition and the positive
soundness/converse proof. This is a direct tape alternative to the GPCP history
route; the global87-operation universal bound remains unchanged.

The [complete Waterfall review](Papers/research-wip/native-stream-queue/waterfall_report_review_24a743255.md)
validates the fixed 46-clock universal-machine frontend and all eight original
replays. A checked patch repairs exact integer input contracts and mutable
exports. Its [complete forced-boundary compiler](Papers/research-wip/native-stream-queue/waterfall_forced_boundary_projection.md)
reduces the seven-step quadratic from **245 witnesses / 1558 operations** to
**107 witnesses / 720=203M+517A**, with a natural-zero bijection and independent
full polynomial/gate identities. A [literal matrix counterexample](Papers/research-wip/native-stream-queue/waterfall_endpoint_alias.md)
rejects replacing ordered history by canonical endpoints and timing counts.
The horizon remains external; the universal **87-operation** bound is unchanged.

The [preceding seven-report review](Papers/research-wip/native-stream-queue/incoming_substrate_review_808b53ed8.md) covers the signal,
maximal-parallel, exact-order, exact-convergence, irreversible-semantics and
affine-matrix reports delivered at 808b53ed8 and 48ee077c7. All eleven original
verifier/CLI entry points pass. Checked patches repair input binding, nested
input ownership and exact scalar contracts without changing valid exports.
Verified finite-certificate reductions include **6→4 signal rows (5→4 witnesses)**,
**8 or 10 fewer finalizer multiplications** in the exact-order quartic, and
**20→17 matrix dimensions (6→5 added coordinates)** in the affine worked example.
Their domain qualifications and complete witness correspondences are recorded
in the review. The universal **87-operation** bound is unchanged.

The [preceding six-report review](Papers/research-wip/native-stream-queue/incoming_substrate_review_1977e6ea6.md)
covers exact wiring, interaction-net topology, cyclic wires, stochastic erasure,
thermal arithmetic and sandpiles delivered at1977e6ea6. All18 original
verifier/CLI entry points replay. Checked patches repair three sandpile
constructor bypasses and invalid low-level thermal DAG descriptors while
preserving valid exported examples. The original archives remain unchanged.
Source-derived natural-domain reductions give **169→147 orbit residuals**,
**23→15 local topology rows (17→15 helpers)** and **144→134 memory rows**.
Their complete rewritten production interfaces and operation ledgers remain
next work. The reports preserve finite-horizon/spatial and static-representation
scope; neither their counts nor the repairs change the87-operation bound.

The [preceding archive review](Papers/research-wip/native-stream-queue/incoming_substrate_review_6914ccca6.md)
checks the van Kampen, three-Heisenberg-phase and infinite-quantum-run reports
delivered at6914ccca6. It reproduces two van Kampen input-validation defects
and a mutable Heisenberg-constructor defect; tested repairs are applied to
the maintained imported code. Its [selector-sphere compiler](Papers/research-wip/native-stream-queue/van_kampen_selector_sphere_projection.md)
reduces the one-cell van Kampen example from11 integer witnesses/13 residuals
to6/6, with a full integer-zero bijection. Its
[three-equation inverse compiler](Papers/research-wip/native-stream-queue/quantum_three_equation_inverse.md)
reduces the D=4 core from5790 natural witnesses/4730 residuals to4382/3562
while retaining uniqueness. Both emit complete quartics and pass independent
review. These are component allocation savings; neither changes the87-operation
universal bound.

The [earlier 2 October computational-substrate review](Papers/research-wip/native-stream-queue/imported_substrate_review_20261002.md)
covers three imported report collections and 25 fresh test entry points,
with two corrected README claims. Its [bounded FRACTRAN transfer](Papers/research-wip/native-stream-queue/fractran_divisibility_residual_projection.md)
saves nine operations per fraction-step in a declared literal evaluator
(515 to 407 in the endpoint example). Its [priority-reaction transfer](Papers/research-wip/native-stream-queue/reaction_priority_residual_projection.md)
reduces residuals from `616T+62` to `247T+62`. Both preserve every complete
natural witness tuple and passed independent review. Their arity depends
on the external horizon; the fixed universal bound remains 87 operations.

The [GPCP program-frame rewrite](Papers/research-wip/native-stream-queue/gpcp_program_frame741.md)
reduces that complete U15 route to **741=347M+394A operations**, eight
comparisons,122 positive witnesses and exact formal degree11237. Three new
positive fixed program numerals replace the old seven-gate frame by four
gates, using the retained input-repunit equation. Corresponding positive
program triples have exactly the same auxiliary positive zeros; arbitrary
new triples have no asserted program interpretation. All eight complete
source variants, explicit off-zero corrections and exact degree certificates
replay. The overall87-operation universal bound is unchanged.

The preceding [computed-history-field compiler](Papers/research-wip/native-stream-queue/gpcp_history_computed_fields744.md)
gives **721 certificate /744=349M+395A operations**, eight comparisons,
122 positive witnesses and exact formal degree187625. It computes three
private history AND fields from the retained ports, saving3M+7A and three
witnesses. Their positivity follows from the actual global bound and reserved
top regions before any AND/history typing. Restoration bijects the new
positive zeros with the754 parent's history-checksum-positive slice;
normalizing the other history sign gives exactly two parent preimages per
new zero. Recoder fields remain supplied. All eight complete sources,
positive-domain proofs, signed graph identities, exact degrees and guarded
APIs passed independent review. Supplied initial data costs747 operations,
123 witnesses and degree8481. The separate universal bound remains87.

The preceding [coupled-index compiler](Papers/research-wip/native-stream-queue/gpcp_coupled_index_units754.md)
gives **728 certificate /754=352M+402A operations**, nine comparisons,
125 positive witnesses and exact formal degree205777. Reusing each first
index removes three additions. An explicit positive projection to757 has
exactly four preimages over each parent positive zero, with an identity
section; it changes only two AND fields and their two bound slacks. The
geometry index sign is forced positive from the actual recoder scale and repunit
equation before history typing. Supplied initial data costs757 operations,
126 witnesses and degree8892. All eight bound/interface configurations
are checked. This preserves the full outer relation for every positive
program parameter; it does not assert identical supplied witness tuples.
The separate universal polynomial bound remains87 operations.

The preceding [fixed-target index/linear compiler](Papers/research-wip/native-stream-queue/gpcp_index_linear_units757.md)
gives **731 certificate /757=352M+405A operations**, nine comparisons,
125 positive witnesses and exact formal degree214883. All six new signs
are forced positive locally before checksum or history recovery. The full
supplied positive zero set equals the selected763 parent for every positive
program parameter. The supplied-initial form costs760 operations with126
witnesses and degree9223. All48 combinations of parent stage, interface,
bound pairs and index/linear conversions are checked. The older grouping
frontiers retain their stated scope; these new factors are not yet included.

The [interaction-combinator wiring obstruction](Papers/research-wip/native-stream-queue/interaction_combinator_wiring_obstruction.md)
gives two four-agent nets with identical labelled underlying graph, port-type counts
and initially active pair, but different agent-free reachability. Exact
port gluing preserves cyclic wires. The result rejects only that summary
abstraction; a fixed-size compiler for the full universal rule set remains open.
It changes neither the universal87 bound nor the counted sparse-TM route.

The [quadratic topology certificate](Papers/research-wip/native-stream-queue/interaction_combinator_quadratic_topology.md)
retains the complete port matching and cyclic-wire count for an externally
selected delta annihilation. Shared routing witnesses give a complete quartic
at **472=151M+321A operations**,49 residuals,67 supplied source coordinates
and36 successor/helper coordinates; the fixed two-step history costs484.
Natural matching row sums replace Boolean constraints, and the helpers are
unique. A signed counterexample records why this shortcut requires natural
coordinates. Exhaustive local replay and independent larger-net checks pass.
The delta-only fragment terminates; all six rules, scheduling, variable-time
compression and the ordinary-input loader remain unpaid.

The preceding [first-padding sparse-TM compiler](Papers/research-wip/native-stream-queue/gpcp_first_padding_units763.md)
gives **719 certificate /763=352M+411A operations**,15 comparisons,
125 positive witnesses and exact formal degree232964. Both first-padding
signs and both checksum signs are forced positive by a local population
contradiction before history typing. It has the same full supplied positive
zero set as its765 parent for every positive program parameter. The
supplied-initial form costs766 operations with126 witnesses and degree9624.

The intervening [typed upper-transport compiler765](Papers/research-wip/native-stream-queue/gpcp_upper_transport_unit765.md)
saves two additions from767. Its typed low history digit forces the new
transport factor positive without forcing inherited global/native-bound
signs. It also preserves all supplied positive zeros, with exact degrees
228407 computed or9487 supplied. The older partition study below retains
its stated64-base scope; these newer factors have not been added to it.

The preceding [signed positive-bound sparse-TM compiler](Papers/research-wip/native-stream-queue/gpcp_positive_bound_units767.md)
gives **714 certificate /767=352M+415A operations**,18 comparisons,
125 positive witnesses and exact degree228339, with the same three positive
program parameters and ordinary input. Both AND bounds and both geometry
bounds become signed units. Their signs may remain negative: an explicit
positive projection onto771 and a paired-negative positive section prove
full surjectivity, with no bijection claim. Supplied-initial770 has126
witnesses and exact degree9484; single-pair769 forms retain useful degree
tradeoffs. These save four additions while increasing degree.

The [complete signed-bound factor family](Papers/research-wip/native-stream-queue/gpcp_bound_factor_partitions.md)
checks64 bases and960 optimal literal ledgers. With125 witnesses its
operation/exact-degree frontier is **767/228339,768/154765,769/153683,
770/119410,772/110164,774/101326**. With126 witnesses it is **770/9484,
771/7280,772/6198,773/6156,774/5074,775/4106,776/3384,777/3304,782/3046**.
The geometry index unit must share its group with another enabled bound
unit or the global unit to give the proved positive section at index gap1.
The floors101326 and3046 are exact for this64-base admissible family.
At fixed strong treatment the slack map is a full positive surjection;
changing strong treatment preserves only the outer projection with fresh
private auxiliaries. No unrestricted-factor or all-circuit optimum is claimed.

The preceding [checksum/global-unit sparse-TM compiler](Papers/research-wip/native-stream-queue/gpcp_checksum_global_units771.md)
gives **706 certificate /771=352M+419A operations**,22 comparisons,
125 positive witnesses, three positive program parameters, ordinary input
and exact degree209782. The checksum-only stage is772/209715; supplied
initial-value forms cost774/8672 and775/8670 respectively, with126 witnesses.
Both native checksum signs are forced independently by their reserved-bit
population obstruction before any global-bound sign is used. The checksum
merge preserves full supplied positive zeros; the global step has a
positive bijection adding1 to its bound witness. These save three additions
from774 while increasing degree; they are not off-zero polynomial identities.

The preceding [shared-selector sparse-TM/GPCP compiler](Papers/research-wip/native-stream-queue/gpcp_shared_selectors774.md)
gives **703 certificate /774=352M+422A polynomial operations**,
24 comparisons,125 positive witnesses, three positive program parameters,
ordinary positive input and exact degree205092. Supplying the initial
history value gives777=353M+424A,25 comparisons,126 witnesses and exact
degree8532. A disjoint cover by25 already-paid scalar registers saves31
additions from the [normalized805/808 parent](Papers/research-wip/native-stream-queue/gpcp_normalized_strong_compiler.md).
Both complete polynomials, domains and program numerals remain identical
to their respective parents. The actual57-tile U15,2 compiler and input
bridge are retained. These are separate universal bounds above75/87;
no arithmetic-circuit optimum is claimed.

The [asymmetric squared-scale refutation](Papers/research-wip/native-stream-queue/complete75_asymmetric_squared_scale_refutation.md)
shows why deleting the remaining cube does not yield a new86-operation
bound. Both resulting normalized86 and ordinary87 sources accept every
positive input on every actual modified compiler slice, including a
fixed empty-language program. The construction uses the actual masks,
aligns the half-binomial index R, and supplies all nineteen positive
coordinates, including the shared-gamma split. These particular shortcuts
are refuted; the sound75/87 results above are unchanged.

The [asymmetric linear-input and positive-gap search](Papers/research-wip/native-stream-queue/complete75_asymmetric_linear_gap_tradeoffs.md)
extends X=wq to ten more factor/comparison bases and eleven frozen direct
schedules. Its union with the [three-base grouping family](Papers/research-wip/native-stream-queue/complete75_asymmetric_factor_partitions.md)
has the exact operation/degree frontier **87/169,88/125,89/113,90/109,
91/104,92/92,93/72,94/62,95/60,96/50,97/48,98/44**, with19 positive
witnesses. The proof establishes computed auxiliary positivity before
using its Pell index and restores w_old=w_new/q² as a positive integer.
Each direct scale transfer is a full positive-zero bijection with its
own frozen parent; every grouping preserves its fixed base's positive
zeros. The ten-base search exhausts20,474 partitions and102,902
SOS/anchor choices. These are exact finite-family degrees and optima,
not unrestricted arithmetic or universal-degree lower bounds.

The [smaller native quotient shift](Papers/research-wip/native-stream-queue/group_projective_tail_quotient_shift.md)
keeps the illustrative group compiler at **227 certificate /244=103M+141A**,
6 comparisons and36 positive witnesses, with **exact degree2829**. It replaces
X=q(w+S) by X=q(w+(q-1)F3), using an already-paid tail product. The positive-zero
bijection proves E=XY>2r+3 before rank recovery, then restores the old positive
quotient after recovering X=2^(2r+1). It preserves the unbounded fixed-table
input relation. The [independent mathematical challenge](Papers/research-wip/native-stream-queue/review_group_projective_tail_quotient_math.md)
checks both index signs and inverse positivity. The separate
[complete source/API audit](Papers/research-wip/native-stream-queue/review_group_projective_tail_quotient_source.md)
proves all244 register identities and independently expands the full polynomial
at two moduli, attaining degree2829. Author and both independent receipts pass
fresh installed replay. The earlier3396 is a parent
upper bound; no numerical universal alphabet is instantiated, and the universal
74/86 operation bounds are unchanged.

The preceding [product-scale group compiler](Papers/research-wip/native-stream-queue/group_projective_product_radix_scale.md)
saves one multiplication by using q=32BP^a to type both history radices,
then simplifying the top AND mask to2. The illustrative ten-letter table
has **227 certificate /244=103M+141A operations**,6 comparisons,36 witnesses
and degree at most3396. It preserves the complete fixed-table accepted
relation with fresh native witnesses. The numerical universal subgroup
alphabet remains uninstantiated, so244 is not a numerical universal bound.

The [smaller U9 native quotient shift](Papers/research-wip/native-stream-queue/neary_woods_universal_tail_quotient253.md)
keeps **253=132M+121A operations**, one comparison and43 positive witnesses,
and has **exact total degree982** with all supplied program parameters counted as
variables. Only the eleven fixed compiler numeral ports have degree zero.
The source emits both the default four-program-parameter form and the
separate fifth duration-bound form. The existing tail product replaces the
larger quotient offset, with a full positive-zero bijection to each immediate
parent on valid program slices. The proof first obtains E>2r+3 and handles
the normalized strong equation before recovering the native exponent and
restoring the positive old quotient. The [independent mathematical review](Papers/research-wip/native-stream-queue/review_neary_woods_tail_quotient_math.md)
checks both native strong variants in all16 saved parent layouts. The separate
[source/degree/API review](Papers/research-wip/native-stream-queue/review_neary_woods_tail_quotient_source.md)
proves exact982 from sixteen nonzero leading forms for the actual fixed
compiler coefficients, supported by four complete coefficient expansions.
This does not assert exact982 after specializing the program parameters.
The two-source author packet retains its upper-only metadata. All three installed
receipts pass fresh replay; the parent1147 remains a historical upper bound.
The independent74/86 universal operation bounds are unchanged.

The [all-sixteen U9 source transfer](Papers/research-wip/native-stream-queue/neary_woods_tail_quotient_all16.md) now
extends that shift to every saved eligible layout: eight native bases at two
duration interfaces. All sixteen complete source arrays, ordinary strong
comparisons, fixed numeral recipes and finalizers remain paid. Each degree
upper bound falls by165; the eight distinct new bounds are795,802,837,848,
957,964,975,982. The author packet proves4,102 register pullbacks and checks
192 full values, including32 rational cases; fresh installed replay passes.
The [independent full source review](Papers/research-wip/native-stream-queue/review_neary_woods_tail_quotient_all16.md)
reconstructs all sixteen sources,4,102 paid gates,240 factor ports and24 ordinary
residuals, including their complete finalizers and fixed numeral recipes. Both
installed receipts pass fresh replay. These are upper bounds and a saved-source
transfer, with no new grouping census or change to the74/86 records.

The [fresh U9 tail grouping census](Papers/research-wip/native-stream-queue/neary_woods_universal_tail_partitions.md)
now improves the43-witness catalogue to **253/982,255/848,256/802,257/604,
258/558,259/404,260/398,261/312**, with degree upper bounds. It optimizes
all120 group-count choices across eight eligible bases, compiles240 complete
minimizers at both duration interfaces and saves30 full frontier sources.
All64,918 paid registers have complete grouped signed pullbacks; every ordinary
comparison and finalizer remains included. The43-witness degree floor is312
in this grouping grammar; the unchanged44-witness266/212 endpoint remains.
The [independent bin-packing review](Papers/research-wip/native-stream-queue/review_u9_tail_weighted_minima.md)
proves all120 minima using a different search and analytical anchor bounds.
The [independent full source review](Papers/research-wip/native-stream-queue/review_neary_woods_universal_tail_partitions.md)
reconstructs every one of the240 schedules and30 saved arrays, proves all
64,918 grouped register identities and240 complete finalizers, and verifies
all paid degree ledgers. Author and both installed review receipts pass fresh
replay. These finite-family degree improvements do not lower the established
74/86 operation records.

The preceding [product-scale U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_product_scale253.md)
gives **252 certificate /253=132M+121A operations**, one comparison,
43 positive witnesses, four fixed program parameters and degree at most1147.
Its paid product b*P^9 types both history radices; fixed top tags2,1 let a
private multiplication disappear. The same valid ordinary-input relation
is proved with fresh private native witnesses, without a same-tuple claim.
The [exact sixteen-base partition search](Papers/research-wip/native-stream-queue/neary_woods_universal_product_scale_partitions.md)
gives the frontier253/1147,255/1013,256/967,257/710,258/664,259/488,
261/372,263/302,264/272,265/228,266/212. The first seven use43 witnesses;
the rest44. The finite propagated-objective floors are372 with43 witnesses
and212 overall, attained at261 and266 operations. Fixed45 ends269/212.
These optimize the stated finite objective, not exact degree or all circuits.
That census uses the preceding source coordinates; no repartitioning after the
smaller quotient shift is claimed.

The preceding [paid native bound](Papers/research-wip/native-stream-queue/neary_woods_universal_native_bound254.md)
gives254/1203 by reusing r=(q-1)S in X=q(S+beta)>r. Its triangular
coordinate map is a positive-zero bijection on valid slices. The preceding
[complete native-bound repartitioning](Papers/research-wip/native-stream-queue/neary_woods_universal_native_bound_partitions.md)
reaches258/742 and fixed43-witness259/696, ending262/392 with43 witnesses
or266/212 with44. Those sources and their original scope remain unchanged.

The preceding explicit [language-bound U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_initial_bound254.md)
gives **253 certificate /254=133M+121A polynomial operations**,
one comparison,43 positive witnesses, four positive program parameters
and degree **at most1379**. The supplied height is used directly. Native
typing first recovers the initial residue; the bounded zero runs of the
actual valid input word then exclude radix wraparound. The inverse parent
height gap is at least2 at valid zeros, giving a positive-zero bijection
on those slices. The paid ordinary-input loader and duration floor remain
unchanged. The [new exact finite partition search](Papers/research-wip/native-stream-queue/neary_woods_universal_initial_bound_partitions.md)
checks every factor partition and allowed anchor in all sixteen inherited
bases. Six operation counts gain smaller degree bounds, including
**258/854**, **262/408** and **265/228**. Endpoints remain **266/212 with44
witnesses**, or **262/456 with43**. The degree212 floor applies only to
this propagated-bound objective; it is not a global circuit lower bound.

The preceding explicit [terminal-bound U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_terminal_bound255.md)
gives **254 certificate /255=133M+122A polynomial operations**,
one comparison,43 positive witnesses, four positive program parameters
and degree **at most1384**. Only the initial word remains in the paid
height. Native typing first bounds every update digit; the transport
then bounds each terminal digit below the radix. Direct soundness and
a positive forward height map preserve accepted inputs on valid shifted
program slices, without assuming a positive inverse. The inherited finite
partition family shifts down one operation: **267/212 with44 witnesses**,
or **263/456 with43**. These are propagated-bound objectives for that
family, not exact-degree or all-circuit optima. The E'=E−1 recipe and
paid ordinary-input interface remain unchanged.

The preceding explicit [dominated-endpoint U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_height256.md)
gives **255 certificate /256=133M+123A polynomial operations**,
one comparison,43 positive witnesses, four positive program parameters
and degree **at most1384**. The computed terminal endpoint already exceeds
the upper endpoint, so one height addition is redundant. Direct soundness
and a positive forward map preserve accepted inputs on valid shifted
program slices; the inverse affine slack map need not remain positive.
The entire preceding finite partition family shifts down by one operation,
reaching **268 operations, degree at most212, with44 witnesses**, or264/456 with43.
This preserves the inherited propagated-bound scope, not an all-circuit
optimum. The E'=E−1 recipe and paid ordinary-input interface are unchanged.

The preceding explicit [positive-history-scale U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_history_scale257.md)
gives **256 certificate /257=133M+124A polynomial operations**,
one comparison,43 positive witnesses, four positive program parameters
and degree **at most1384**. It computes the history scale from the positive
global sum and retains its repunit relation as an integer unit. Native
scales are typed before a reserved AND lane excludes the negative sign.
The slack map beta_new=beta_parent+1 is a positive-zero bijection on valid
program/input slices; it is not an arbitrary-point polynomial identity.
The offset parameter retains the E'=E−1 recipe and ordinary input is unchanged.

The preceding [all-factor history-scale search](Papers/research-wip/native-stream-queue/neary_woods_universal_history_scale_partitions.md)
optimizes all partitions and either finalizer across sixteen native bases.
Its operation/degree-bound frontier is257/1384,259/1242,260/1196,261/858,
262/606,263/560,264/458,265/412,266/306,267/276,268/230 and269/212.
The first four use43 witnesses and the rest44; fixed43 witnesses also
reach265/456. The endpoint is **269=133M+136A**. These are exact optima
for the finite propagated-bound objective, not exact-degree or all-circuit
lower bounds. Within a fixed valid-program base, regrouping preserves
positive zeros; across native bases the inherited projections remain.
The separate75/87 frontier is unchanged.

The preceding explicit [offset-shifted U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_offset258.md)
gives **257 certificate /258=133M+125A polynomial operations**,
one comparison,43 positive witnesses, four positive program parameters
and degree **at most3861**. Its fixed offset parameter represents E−1;
the same ordinary inputs are accepted on the corresponding valid program
slices. The affine parent map is not an all-tuple positive bijection.
The [259 lower-unit predecessor](Papers/research-wip/native-stream-queue/neary_woods_universal_lower_unit259.md)
retains the old program recipes and the same positive coordinates on
valid slices, excluding a negative transport unit by the encoded input's
forbidden suffix. Mapped258 schedules give269/608 with44 witnesses and
266/1344 with43; these selected schedules are not an exhaustive search.

The [preceding shifted-offset partition search](Papers/research-wip/native-stream-queue/neary_woods_universal_offset_partitions.md)
uses the same E' program recipe but the older history-scale definition.
Its exact sixteen-base frontier includes265/1112,266/1066,267/742 and
268/712 with44 witnesses, ending at269/608. These historical bounds
belong to a separate family from the257 history-scale search.

The separate [all-factor history-unit search](Papers/research-wip/native-stream-queue/neary_woods_universal_history_unit_partitions.md)
keeps the older E parameter meaning and searches32 bases: all sixteen
strong/scale choices, with lower transport retained or absorbed. Its
finite propagated-degree frontier includes259/3861 with43 witnesses,
266/1106,267/1060,268/738 and270/608 with44. Regrouping preserves positive
zeros within each fixed valid-program base. The claimed optima concern
this finite family and propagated bounds, not exact degree or all circuits.

The preceding explicit [history-unit U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_history_units260.md)
gives **255 certificate /260=134M+126A polynomial operations**,
2 comparisons,43 positive witnesses, four positive program parameters
and degree **at most3866**. Absorbing the upper history transport and
its global bound as units saves three polynomial additions from263.
The sign proof first restores native typing using the paid loader, then
the upper low digit and the global product. The private bound slack has
the positive bijection beta_parent=beta_new+1; complete positive zero sets
correspond, with explicit off-zero correction identities. Mapped schedules
reach270/608 with44 witnesses; the fixed43-witness family reaches267/1344.
Only the new factors' placement in selected inherited partitions is
optimized, not all partitions of the enlarged factor set. The actual U9
program/input contract and exact initialization counter remain paid.

The [already-paid input-modulus obstruction](Papers/research-wip/native-stream-queue/complete75_input_modulus_register_obstruction.md)
rejects a different degree shortcut: substituting H=4a+3 for Delta in
the input-index bridge keeps87=48M+39A and19 witnesses, with formal degree187,
but makes every valid compiler slice **EMPTY**. Eight other named paid
moduli force 2dx+b to be1 or7 modulo8; for the standard odd d,b recipe,
two input classes modulo4 are excluded. The latter is a scoped necessary
condition, not a blanket theorem for other even-width input bridges.
The established75/87 constructions and distinct86 statuses remain unchanged.

The [positive-complement86 all-input collapse](Papers/research-wip/native-stream-queue/complete75_positive_complement86_all_input_collapse.md)
refutes that candidate on actual modified helical compiler slices: it accepts
**every positive input**, including input1 for the exact rejecting compiler.
A coprime prime progression, CRT, irrational rotation and the complete
normalized auxiliary lift specify all19 positive coordinates, with all eight
factors1, R>q^4,C=0 and negative reconstructed F. This is an existence
proof with finite algebra/congruence checks, not a materialized giant zero.
The earlier [scalar obstruction](Papers/research-wip/native-stream-queue/complete75_positive_complement86_obstruction.md)
and its exact ratio certificate remain unchanged. Candidate86=48M+38A,
degree203 is not a universal bound; the established75/87 results are intact.

A different [multiplicative-gamma86 shortcut](Papers/research-wip/native-stream-queue/complete75_multiplicative_gamma86_obstruction.md)
replaces gamma=rho+sigma by rho*sigma and costs86=48M+38A with19 witnesses.
Its valid compiler slices are **EMPTY**, including accepted inputs: a
Pell projection-polynomial divisibility obstruction rules out every
positive zero. This rejects this specific shortcut, separately from the
weakened-bound86 all-input collapse and the unresolved independent-gamma87
route; the established75/87 constructions are unchanged.

The [fixed-modulus count obstruction](Papers/research-wip/native-stream-queue/complete75_fixed_modulus_count_obstruction.md)
also rules out a guarded input-bridge replacement: if x is read only
through alpha+a*x and m*(t−1)+c*x with fixed positive a,m,c, acceptance is
closed under downward shifts by m/gcd(m,c) while the input stays positive. Each slice is
ultimately periodic, so it cannot represent the powers of two. This
assumes the stated port guard and fixed modulus; it does not apply to the
sparse compiler's paid variable radix and strict prefix-growth bounds.

The specific [weakened-bound86 proposal](Papers/research-wip/native-stream-queue/complete75_weakened_bound86_candidate.md)
is now **REFUTED**. The [all-input collapse theorem](Papers/research-wip/native-stream-queue/complete75_weakened86_all_input_collapse.md)
constructs infinitely many complete positive19-coordinate zeros for every
positive x when B=2^d, d,b are odd,3 does not divide d and MC is even.
Every actual modified compiler slice satisfies these hypotheses. The
[actual rejecting-program recipe](Papers/research-wip/native-stream-queue/complete75_weakened86_rejecting_compiler.md)
has empty language but the same weakened polynomial accepts x=1 and
every positive input. Dirichlet's theorem, irrational rotation and a
positive Pell lift prove existence; giant constants and full witnesses
are specified effectively, not materialized. This refutes this particular
86-operation relaxation, not all possible86-operation constructions.
The established75 certificate and87 polynomial remain unchanged.

The preceding explicit [positive-mask-unit U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_mask_unit263.md)
gives **252 certificate /263=134M+129A polynomial operations**,
4 comparisons,43 positive witnesses, four positive program parameters
and degree **at most3857**. Absorbing the recoder's second repunit
comparison into a unit group saves two polynomial additions. The native
equations first make its scale factors dyadic; a Mersenne residue then
excludes the negative mask unit. Complete positive zero sets are unchanged
on the same supplied coordinates, while off-zero values obey explicit
correction identities. Mapped schedules reach273/608 with44 witnesses;
the fixed43-witness family reaches270/1344. These optimize the new
factor's placement within selected inherited partitions, not all partitions
of the enlarged factor set. The established75/87 frontier is unchanged.

The preceding explicit [shared-history U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_shared_history265.md)
gives **251 certificate /265=134M+131A polynomial operations**,
5 comparisons,43 positive witnesses, four positive program parameters
and degree **at most3853**. Reusing paid powers, a selector prefix and
the radix decrement removes2M+2A from269. The complete polynomial is
identical on every integer assignment; supplied coordinates and the
positive domain are unchanged. The same four-gate saving shifts the
inherited finite frontier to271/1094,272/1048,273/734,274/706 and275/608
with44 witnesses; the fixed43-witness family reaches272/1344. These
remain optima only for the stated finite propagated-degree objective.
The established75/87 frontier is unchanged.

The latest [repunit-factored U21 compiler](Papers/research-wip/native-stream-queue/korec_packed_repunit376.md)
gives **375 certificate /376=143M+233A operations**, one comparison,
50 positive witnesses, one fixed program parameter and degree at most21549.
Factoring the eight-register repunit saves two operations (+2M,−4A)
from the [selector-pair378 source](Papers/research-wip/native-stream-queue/korec_packed_selector_sharing378.md),
with exactly the same integer polynomial and supplied coordinates.
The separate two-program interface gives **375=144M+231A**, degree at most40706.
The [complete transported factor frontier](Papers/research-wip/native-stream-queue/korec_packed_repunit_partitions.md)
reaches **384/7704 with50 witnesses** or **387/3896 with51**; corresponding
two-program endpoints are383/14552 and386/7352. Every allowed grouping
and anchor saves two operations with unchanged degree dictionaries.
These are exact finite propagated minima, not exact degrees or unrestricted
lower bounds. Across strong/scale bases, the accepted outer relation is
preserved by explicit scale maps and canonical private strong extensions.

The [all-unit query C2 compiler](Papers/research-wip/native-stream-queue/tseytin_query_unit378.md)
gives **377 certificate /378=175M+203A operations**, one comparison,
62 positive witnesses, one fixed positive program parameter and ordinary
input, with degree at most4713. Exact residues exclude both query-unit
signs at the wrong power, then force+1 at the correct power before history
typing. The last ordinary comparison disappears, so the complete default
polynomial is its unit product minus1. The full supplied positive zero
set equals its380 parent on valid program slices; its SOS form costs379.

The [complete32-base transport/query family](Papers/research-wip/native-stream-queue/tseytin_transport_query_factor_partitions.md)
exhausts432 group-count optima with62 positive witnesses. Its operation/
propagated-degree frontier is **378/4713,380/4147,381/4140,382/2900,
384/2210,386/1664**. The381 winner retains its query comparison. The
floor1664 is restricted to this finite source/grouping architecture.
Within a base the full supplied positive zeros agree on valid program
slices; lower/global choices shift their respective coordinates, while
strong choices preserve outer projections with fresh private auxiliaries.
The378 empty-residual anchor is emitted as the product minus1 directly.

The intervening [lower-transport compiler380](Papers/research-wip/native-stream-queue/tseytin_lower_transport_unit380.md)
shifts the private initial coordinate by1 and uses delimiter conservation
to exclude a negative lower sign after chronology is recovered. Its full
valid-slice bijection with381 is I_parent=I_new+1; the378 step keeps that
shifted coordinate unchanged. This distinction prevents applying the
initial shift twice when composing the two proofs.

The preceding [typed upper-transport C2 compiler](Papers/research-wip/native-stream-queue/tseytin_upper_transport_unit381.md)
gives **373 certificate /381=176M+205A operations**, three comparisons,
62 positive witnesses, one fixed positive program parameter and ordinary
input, with degree at most4717. The recovered history digit range excludes
the upper transport unit's negative sign before either boundary is used.
It preserves the full supplied positive zero set on valid recompiled
program slices, with every coordinate unchanged. It saves two additions
from383; its complete polynomial changes off zero. The equality-bound
variant costs382 with degree at most4715.

The preceding [opposite-coordinate offset identity](Papers/research-wip/native-stream-queue/tseytin_cross_offsets383.md)
gives **372 certificate /383=176M+207A operations**, four comparisons,
62 positive witnesses, one fixed positive program parameter and ordinary
positive input, with degree at most4714. Two already-paid slope-class sums
replace two multiplications after shifting their common offset coefficients.
Both coordinate updates, every full integer polynomial and all supplied
coordinates remain identical to the selected385 parent. The same rewrite
of the equality386 parent gives384/4712. No new semantic or sign theorem
is needed for this arithmetic identity.

The [transported four-base factor family](Papers/research-wip/native-stream-queue/tseytin_cross_offset_factor_partitions.md)
has frontier **383/4714,384/4134,385/4132,386/2900,388/2210,390/1664**,
with62 witnesses. Every source in the preceding four-base family loses
exactly two multiplications and keeps its complete polynomial and degree
bound. The385/4132 point retains the global equality; changing strong or
global treatments still has the distinct coordinate-map scopes proved
by the parents. The1664 floor belongs to the specified propagated
objective, not exact expanded degrees or unrestricted circuit complexity.

The preceding [global-bound unit Tseytin compiler](Papers/research-wip/native-stream-queue/tseytin_global_bound_unit385.md)
gives **374 certificate /385=178M+207A operations**, four comparisons,
62 positive witnesses, one fixed positive program parameter and ordinary
positive input, with degree at most4714. The preceding
[shared-offset identity](Papers/research-wip/native-stream-queue/tseytin_shared_offsets386.md) first reduces387
to386 by reusing a paid selector prefix, with identical complete polynomials.
The385 step then turns the global bound comparison into a unit factor.
Before its sign is known, the ten positive ports still fit the scalar
lanes. Reserved binary digits exclude the negative native index, which
forces the global unit to+1. Adding1 to the global-bound witness is a
full positive-zero bijection with386 on valid program slices; the inverse
is strictly positive. This step changes the polynomial off zero.

The preceding [four-base global/equality factor family](Papers/research-wip/native-stream-queue/tseytin_global_unit_factor_partitions.md)
gives the operation/degree-bound frontier **385/4714,386/4134,387/4132,
388/2900,390/2210,392/1664**, with62 witnesses throughout. It retains
both normalized/ordinary strong treatments and both global-bound forms.
The387/4132 point keeps the old equality. Each fixed base has the same
full supplied positive zero set across groupings; global forms use the
proved one-unit slack shift, while strong treatments may require fresh
five-coordinate extensions. The finite propagated objectives are exact
within these bases; the bounds are not exact expanded degrees or global
circuit lower bounds.

The preceding [permuted-digit Tseytin construction](Papers/research-wip/native-stream-queue/tseytin_permuted_digits387.md) gives
**373 certificate /387=179M+208A operations**, five comparisons,
62 positive witnesses, one fixed positive program parameter, ordinary
positive input, and degree at most4712. It uses the actual fixed C2
semigroup with five generators and nine relations. Assign a,b,c,d,e,#
the digits0,3,1,2,4,5 and sort copy tiles by descending digit. The
[zero-a388 step](Papers/research-wip/native-stream-queue/tseytin_zero_a388.md) makes the shared aaa offset
vanish and computes copy offsets with four paid-prefix additions.
The final permutation makes one common offset1 and pairs commuting-rule
corrections, saving one further multiplication after its full correction
cost. The query and program numeral are recompiled; binary zero runs
have length at most10, within the16-bit margin, and both wrong-power
residues stay nonzero. Native pretyping precedes height recovery and
chronological word extraction. Recoded histories and fresh native witnesses
preserve accepted inputs; no same-tuple identity across encodings is claimed.

The [387 factor-partition family](Papers/research-wip/native-stream-queue/tseytin_permuted_factor_partitions.md)
gives the operation/degree-bound frontier **387/4712,388/4132,390/2900,
392/2210,394/1664**, with62 witnesses throughout. Both strong bases are
rebuilt from the complete source. The ordinary proof uses pretyping
implicit fields and X>r, then restores only five private coordinates.
Every factor is+1 on valid recompiled program slices, so all groupings
preserve the full positive zero set within each base. Across strong bases,
keep existential equivalence with fresh private extensions. These are
exact finite optima of propagated bounds, not exact expanded universal
degrees or unrestricted lower bounds.

The [120-permutation search](Papers/research-wip/native-stream-queue/tseytin_zero_a_permutation_search.md)
keeps a=0, permutes the other five digits and sorts copy tiles by digit.
It emits every complete circuit within one explicit shared-offset and
correction-group architecture. Its exact minimum is387, attained by16
permutations. The proof and literal source counts agree for all120;
loader residues and the zero-run bound are checked for every encoding.
This is a finite architecture optimum, not an unrestricted circuit bound.

The preceding [388 partition family](Papers/research-wip/native-stream-queue/tseytin_zero_a_factor_partitions.md)
runs388/4712 through395/1664; the [399 family](Papers/research-wip/native-stream-queue/tseytin_computed_factor_partitions.md)
runs399/4712 through406/1664 on its earlier encoding. The
[paid-prefix395 step](Papers/research-wip/native-stream-queue/tseytin_copy_prefix395.md) saves four
multiplications by a whole-polynomial identity; the
[zero-delimiter394 alternative](Papers/research-wip/native-stream-queue/tseytin_zero_delimiter394.md)
recodes only # and saves one further addition. The387 separate-power
form costs389 with degree bound4752; its merged and separate SOS forms
have bounds9396 and9288 at their respective operation counts.
The [425 baseline](Papers/research-wip/native-stream-queue/tseytin_universal425.md) pays the52-operation
exponent relation and ten-gate query loader. Intermediate savings include
[shared repunits](Papers/research-wip/native-stream-queue/tseytin_repunit_sharing418.md),
[recovered endpoint bounds](Papers/research-wip/native-stream-queue/tseytin_free_height415.md), the
[product scale](Papers/research-wip/native-stream-queue/tseytin_product_scale412.md),
[computed fields and the factored index](Papers/research-wip/native-stream-queue/tseytin_computed_fields401.md),
and [adjacent update coefficients](Papers/research-wip/native-stream-queue/tseytin_adjacent_coefficients399.md).
The older [425 partition family](Papers/research-wip/native-stream-queue/tseytin_universal_factor_partitions.md)
remains frozen at425/5868 through432/2012, with65 witnesses.

Effective group embedding and the primary Tseytin reduction compile
every c.e. positive set into one program numeral, with no alphabet-size
bound. The external embedding algorithm and full giant Pell witnesses
are not numerically materialized. The
[group-completion obstruction](Papers/research-wip/native-stream-queue/tseytin_group_completion_obstruction.md)
remains valid: direct invertible-matrix interpretations collapse this
semigroup. The construction retains its noninvertible rewrite history
and pays its ordinary-input loader. The overall75/87 operation bounds
are unchanged.

The [independent gamma-period audit](Papers/research-wip/native-stream-queue/complete75_independent_gamma87_local_filters.md)
reimplements the already established Lucas filter with three comparison
states and checks coarse prime-power caps. The earlier compiler/order
packet has stronger parity/mod3 bounds. The audit's additional main-kernel
fixture R=753407,q=32 certifies a=6 modulo7 and a=31 modulo127. On any actual
history with these residues,7 divides the period gcd and five-power-width
aliases must respect x=x0 modulo7.
This is not an actual compiled history or a full false-input zero; the
independent-gamma87 candidate remains unresolved and the75/87 bounds hold.

The preceding [combined-range U21 compiler](Papers/research-wip/native-stream-queue/korec_packed_zero_range397.md)
gives **396 certificate /397=141M+256A operations**, one comparison,
50 positive witnesses, one fixed program parameter and degree at most21549.
The two-program radix interface gives **396=142M+254A**, degree at most40706.
A selected zero branch clears one register from the counter range mask;
the global scalar bound uses that same narrower mask before native typing.
One submask then enforces both range and zero tests. Specialized port
factoring and the paid scale B*P^35 save eight gates from the
[minimal-radix405/404 parent](Papers/research-wip/native-stream-queue/korec_packed_minimal_radix405.md).
The [factored406/405 predecessor](Papers/research-wip/native-stream-queue/korec_packed_factored_ports406.md)
saves four additions by an identical-polynomial rewrite; the later radix
and mask changes preserve accepted ordinary inputs with fresh private
witnesses. The one- and two-program interfaces remain distinct.

The preceding [positive-program U21 compiler](Papers/research-wip/native-stream-queue/korec_packed_positive_program410.md)
gives **409 certificate /410=147M+263A polynomial operations**, one
comparison,50 witnesses, one fixed program parameter and degree at most42589.
Exact symbolic loops show that programs0 and2 both diverge on every input;
the effective replacement0→2 permits a positive program coordinate and
removes its private subtraction. The direct proof includes height slack1.
A [fixed program-radix tradeoff](Papers/research-wip/native-stream-queue/korec_packed_program_radix409.md)
uses **two fixed program parameters** E,C and gives **408 certificate
/409=148M+261A operations**, the same50 witnesses and uniform degree at
most80458. Fix dyadic C>=4 with C>E, then use h=x+eta,D=Ch. One C serves
all ordinary inputs; the proof includes h=2. Fixed-C algebraic maps may
leave the positive domain and do not assert identical supplied zeros.

The preceding [U21 counter-unit compiler](Papers/research-wip/native-stream-queue/korec_packed_counter_units.md)
gives **410 certificate /411=147M+264A polynomial operations**, one
comparison,50 positive witnesses and degree **at most42589**. Its literal
strongly universal table uses one positive program parameter and ordinary
positive input directly. Shared register-based control codes, computed
truth fields and three sign-proved chronological units preserve the full
positive halting converse. The final polynomial is a nine-factor product
minus1; an SOS alternative costs412. This is a complete independent
universal route, above257 and the established75/87 bounds.

The preceding independent [packed-register compiler](Papers/research-wip/native-stream-queue/korec_packed_counter_compiler.md)
instantiates the actual strongly universal U22 machine at
**436 certificate /453=138M+315A polynomial operations**,6 comparisons,
54 positive witnesses and degree **at most43897**. It has one positive
program parameter and the unchanged ordinary positive input x. A single
chronological word packs all eight registers; two joined-AND counter
lanes and one counter-transport equation pay increment, decrement and
zero tests, with instruction/control chronology also paid. The raw
484-operation/61-witness option has degree at most7024. This is another
complete universal route, above260 and the separate75/87 bounds.

The [U21 paid target fusion](Papers/research-wip/native-stream-queue/residue_affine_sparse_target_fusion.md) and [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_target_fusion.md) reduce the complete one-program source to **465=170M+295A** and two-program source to **464=170M+294A**, retaining67 positive witnesses and degree bounds5091/5160. The existing paid relation `J=J7+E29` rewrites `6E29+7A+J` as `7(A+E29)+J7`, saving one multiplication at unchanged state codes. Both whole polynomials equal their own immediate parents over every commutative ring. All929 rows are live; the retained389/388-row bases,72 native rows and20 comparison/finalizer rows remain literal. Fresh author and independent checks reconstruct the full sources, all36-hat coefficient vectors, ten intermediate discrepancies and the output identities; normal/optimized replays pass. This improves the U21 route without changing the general84-operation frontier or asserting a minimum.

The [U21 prime-selector recentering](Papers/research-wip/native-stream-queue/residue_affine_sparse_prime_recenter.md)
reduces the complete one-program source to **466=171M+295A** and the
two-program source to **465=171M+294A**, with67 positive witnesses each.
The paid identity G17=A3+D9 replaces17G17+D9+D14 by18G17+D14-A3,
removing one addition while retaining every state code and the entire
polynomial. Certificate costs are446/445; degree bounds remain5091/5160.
The [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_prime_recenter.md)
reconstructs all931 rows, verifies the actual selector supports, every full
control word and complete output identity, and checks both original interfaces.
Fresh normal/optimized checks pass. Each source preserves its own parent's
supplied positive zeros; the separate universal84 bound is unchanged.

The [joint U21 control recoding](Papers/research-wip/native-stream-queue/residue_affine_sparse_joint_recoding.md)
reduces the complete one-program source to **467=171M+296A** operations and
the two-program source to **466=171M+295A**, each with67 positive witnesses.
Their certificates cost447/446 operations; degree bounds remain5091/5160.
New injective codes have maximum40 and retain halt code14. Sharing the paid
29-times-state-selector term across the current and target words removes one
addition from each full source. The [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_joint_recoding.md)
checks both actual arrays, all36 edges and supplied-hat coefficients, the
complete finalizer correction, degree bounds and native typing before code
comparison. Each source preserves its own parent's supplied positive zeros;
the one-program and two-program interfaces remain distinct. Fresh normal and
optimized checks pass. The separate universal84 construction is unchanged.

The [recoded one-program U21 source](Papers/research-wip/native-stream-queue/residue_affine_sparse_recoded468.md)
reaches **448 certificate /468=171M+297A polynomial operations**, retaining
67 positive witnesses, seven comparisons and degree at most5091.
New injective state codes have maximum41 and halt code14. Their paid
expressions reuse the unchanged389-row base and save4M at the cost of1A
relative to471. The [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_recoded468.md)
checks the actual36-edge table, all control coefficients, five paid basis
vectors and complete finalizer correction. Native typing precedes the code
comparison, proving identical supplied positive zeros on the same one-program
interface E=3^e, ordinary x and B=64(E+x+eta). The full polynomials differ
off zero. Fresh author/review normal/optimized checks pass; universal84 is unchanged.

The [U21 control-pair successor](Papers/research-wip/native-stream-queue/residue_affine_sparse_shared471.md)
reaches **451 certificate / 471=175M+296A polynomial operations**, with
seven comparisons, 67 positive witnesses, one fixed program parameter and
degree **at most 5091**. Five already paid control pairs replace additions
in prime-selector prefixes; the paid G3+G5 population prefix replaces the
separate 2*G5 scalar product. Together they save 1M+5A from the actual477
source, with no new register or changed supplied coordinate. The complete
polynomial and all 471 retained values agree identically with that parent.
The [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_shared471.md) checks the
simultaneous schedule, actual selector bindings, native rows, finalizer,
height h=E+x+eta and radix B=64h. Fresh normal/optimized checks pass; the
ordinary-input recipe E=3^e and the separate universal84 bound are unchanged.

The preceding [one-program shared U21 compiler](Papers/research-wip/native-stream-queue/residue_affine_sparse_shared477.md)
reaches **457 certificate / 477=176M+301A polynomial operations**, with
seven comparisons, 67 positive witnesses and degree **at most 5091**.
Its complete polynomial equals the actual 505 source on the same supplied
coordinates. Reusing paid selector groups, sharing the range repunit and
cancelling the population in the joint payload save 1M+27A. The original
height h=E+x+eta and radix B=64h remain literally paid, retaining the sole
fixed program parameter E=3^e and ordinary positive input x. The
[independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_shared477.md) checks every
row, binds the exact local identities to actual upstream expressions, and
recovers the inherited degree bound using the main-norm cancellation.
Fresh normal and optimized checks pass. This improves the independent U21
route; the separate 84-operation universal frontier remains unchanged.

The preceding single-program-parameter [coded sparse compiler](Papers/research-wip/native-stream-queue/residue_affine_sparse_control_codes.md)
gives **485 certificate /505=177M+328A polynomial operations**,
seven comparisons,67 positive witnesses and degree **at most5091**.
Injective state codes reuse paid prime/action selector sums and two partial
sums in the target expression, saving32 gates across the complete control
transport. After unchanged native typing, coded digit equality is exactly
the original state chronology. The complete supplied positive zero set
agrees with537, including arbitrary positive program/input parameters;
the fixed recipe E=3^e retains universality on ordinary positive x.

The [direct two-program U21 recoding](Papers/research-wip/native-stream-queue/residue_affine_sparse_recoded467.md)
reaches **447 certificate /467=171M+296A polynomial operations**, with
67 positive witnesses, seven comparisons and uniform degree at most5160.
It retains h=x+eta and B=C*h on fixed slices E=3^e,C dyadic>=64,C>E.
The same maximum code41 fits B>=128 even at h=2. Its actual388-row base,
native source and five non-control residuals stay literal. The
[independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_recoded467.md) checks the
complete467 source and the pre-control native proof; bounded injectivity
then gives identical supplied positive zeros with470. Full outputs obey
the explicit residual-square correction. Fresh author/review normal/optimized
checks pass. This is a direct two-program result, with no positive-coordinate
map to the one-program source or change to universal84.

The [two-program U21 control-pair source](Papers/research-wip/native-stream-queue/residue_affine_sparse_shared470.md)
reaches **450 certificate / 470=175M+295A polynomial operations**, with
seven comparisons, 67 positive witnesses and uniform degree **at most 5160**.
The six paid-pair/population-prefix identities are checked directly against
the actual476 source, saving 1M+5A without new registers. All 470 retained
values and the full polynomial agree on identical supplied coordinates.
The fixed recipe remains E=3^e with dyadic C>=64, C>E, and literal height
h=x+eta and radix B=Ch for ordinary positive input x. The
[independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_shared470.md) reconstructs
the complete source and automatically normalizes its actual-hat affine
expressions, checking the native rows, finalizer and main-norm degree
cancellation. Fresh normal/optimized checks pass. This is a direct476
successor; no positive-coordinate map to the one-program471 source is claimed.

The preceding [shared U21 residue-affine source](Papers/research-wip/native-stream-queue/residue_affine_sparse_shared476.md)
reaches **456 certificate / 476=176M+300A polynomial operations**, with
seven comparisons, 67 positive witnesses and uniform degree **at most 5160**.
It saves 25 additions by reusing a disjoint paid selector partition, two
operations by sharing a range repunit, and one addition through a joint
payload identity. The entire polynomial equals the default 504 parent on
identical supplied coordinates. Two fixed program parameters E,C retain
E=3^e and dyadic C>=64, C>E, independent of ordinary positive input x.
The [independent review](Papers/research-wip/native-stream-queue/review_residue_affine_sparse_shared476.md) reconstructs
all 476 rows from untouched parent bytes, proves the complete output identity,
and checks all 67 witnesses, 72 native rows and 20 finalizer rows. A parent-row
aliasing error in the first author checker was corrected before publication;
the revised source and independent normal/optimized replays pass. The emitted
circuit and arithmetic saving were unaffected. Only the default coupled/shared
product successor is emitted; no exact-degree or below84 claim is made.

A separate [program-radix tradeoff](Papers/research-wip/native-stream-queue/residue_affine_sparse_program_radix504.md)
uses **two fixed program parameters** E,C and gives **484 certificate
/504=177M+327A polynomial operations**, seven comparisons,67 witnesses
and uniform degree **at most5160**. Fix dyadic C>=64 with C>E=3^e;
then h=x+eta and B=Ch remove one addition. The same C works for every
ordinary input of that program. Direct soundness and completeness include
h=2 and a positive packed slack; the supplied positive zero sets are not
claimed identical. The505 option above retains its one-parameter interface.

The preceding [terminal-bound sparse compiler](Papers/research-wip/native-stream-queue/residue_affine_sparse_terminal537.md)
gives **517 certificate /537=193M+344A polynomial operations**,
seven comparisons,67 positive witnesses and degree **at most5091**.
It removes the final payload F from the height: h=E+x+eta. Native typing
bounds the current and following payload words; exact transport then
forces F below the radix and gives complete chronology. The positive map
eta_new=eta_old+F preserves parent zeros. Its affine inverse can be
nonpositive, so soundness is proved directly and no positive-zero
bijection is claimed. The fixed U21, one program parameter E=3^e and
ordinary positive x retain the same universal represented sets.

The preceding [positive computed-scale sparse compiler](Papers/research-wip/native-stream-queue/residue_affine_sparse_scale538.md)
gives **518 certificate /538=193M+345A polynomial operations**,
seven comparisons,67 positive witnesses and degree **at most5091**.
The scale P is the positive bound sum; its repunit relation becomes a
unit. Local native rank and exponent recovery type the scale before a
Mersenne residue excludes the negative sign, so no AND lane split is
assumed prematurely. The complete positive zero set agrees with its
540 parent on the same supplied coordinates. The actual U21 table,
one fixed program parameter E=3^e, ordinary positive x and fully paid
prefix/control/payload chronology remain unchanged.

The [dominated sparse-bound predecessor](Papers/research-wip/native-stream-queue/residue_affine_sparse_bound540.md)
gives **517 certificate /540=193M+347A**,8 comparisons,67 witnesses and
degree at most10052. Nonnegative coefficient domination and the retained
remainder equation remove eleven bound additions before native typing.
A slack translation is an exact integer polynomial identity and a full
positive-zero bijection with the corresponding551 form; its inverse may
leave the positive domain off zero. These sparse refinements remain independent
universal routes above255, Korec411 and the established75/87 frontier.

The [factored prime/action predecessor](Papers/research-wip/native-stream-queue/residue_affine_sparse_factored.md)
reduces the sparse prime-payload construction to **528 certificate /
551=193M+358A polynomial operations**,8 comparisons,67 positive witnesses
and degree **at most10052**. Seven prime selections and two action
selections replace23 coefficient-pair selections; a shared remainder
correction removes both weighted offset forms. The one fixed program
parameter E=3^e, raw positive x, actual U21 table and paid growth/count
prefix are retained. Positive converse and fresh native extensions are
proved; this is not an arbitrary-point identity with674. It saves123
operations and14 witnesses in that route, while remaining above256,
Korec411 and the established75/87 frontier.

The preceding independent [sparse prime-payload compiler](Papers/research-wip/native-stream-queue/residue_affine_sparse_universal.md)
gives **651 certificate /674=249M+425A polynomial operations**,
eight comparisons,81 positive witnesses and degree **at most10416**.
One fixed positive program parameter E=3^e and ordinary positive x supply
the actual U21 universal input. A counted branching prefix doubles the
payload exactly x times; its count equation costs three gates and one
comparison within the fully paid chronology. The deterministic body is
a total residue-affine map. The sparse compiler uses34 body branches and
two prefix edges, avoiding expansion of the body's223092870-row residue
table. Its target is a halting control class with positive existential
payload. This historical complete route is above257,411 and the
established75/87 bounds.

The [packed residue-affine history compiler](Papers/research-wip/native-stream-queue/residue_affine_packed_history.md)
pays a fixed-arity, unbounded-duration orbit relation for each fixed
positive residue-affine map. Its shortcut-Collatz example costs
**134=64M+70A**,21 positive witnesses, five comparisons and degree
**at most748**; allowing a zero-step orbit costs two more operations.
This does not assert Collatz universality or convergence. That orbit packet
leaves prime-power ordinary-input loading separate; the sparse universal
successor above pays it inside a branching prefix.

The [paid queue sentinel fold](Papers/research-wip/native-stream-queue/queue_causality_sentinel_fold.md)
gives fixed-horizon cyclic-tag certificates with at most14T-2 operations
for T>=2, T+1 positive witnesses and degree at most2T. It retains the
first-failure guard and exact-execution uniqueness. The guard-free
10T+1-operation/T-witness family represents eventual halting only after
an existential choice of horizon. Input words and T are fixed compiler
data; this is not a fixed-arity universal bound. A two-schedule planner
retains the cheaper forward form when sentinel folding loses.

The [periodic-routing outcome compiler](Papers/research-wip/native-stream-queue/routing_balance_outcome_compiler.md)
uses **67=21M+46A** operations,11 positive witnesses,8 residuals and
degree at most4 on its two-router example, versus166 for the canonical
odometer certificate. For fixed topology its size is independent of firing
duration: balance alone forces termination and the exact sink vector,
although candidate odometers may contain artificial circulations. Positive
block lengths, initial-load hats and queried-output hats are free parameters.
The explicit periodic family is decidable; this is a fixed-arity outcome
compiler, not a universal bound. Algorithmic universal stack ranks would
still need a paid arithmetic interface.

The preceding explicit [factored-port U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_factored_ports269.md)
gives **255 certificate /269=136M+133A polynomial operations**,
5 comparisons,43 positive witnesses and four positive program parameters,
with degree **at most3853**. Factoring the native packed index and folding
existing affine expressions saves six additions from275. The complete
polynomial is identical on every integer assignment, with unchanged
supplied coordinates and positive domain. The separate75/87 frontier is unchanged.

The [earlier grouped degree tradeoffs](Papers/research-wip/native-stream-queue/neary_woods_universal_computed_ports_partitions.md)
optimize all factor partitions and permitted anchors over16 inherited
strong-treatment/positive-scale bases after checksum specialization.
They give275/degree-at-most1094,276/1048,277/734,278/706 and279/608,
all with44 witnesses; the fixed43-witness family reaches276/1344.
These are exact optima of the stated finite propagated-degree objective.
The minimum bound608 is not a lower bound on exact degree or all circuits.
Regrouping preserves positive zeros within each fixed base; different
bases retain the same accepted relation on valid program slices.

The preceding [computed-port U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_computed_ports275.md)
gives **261 certificate /275=136M+139A polynomial operations**,
5 comparisons,43 positive witnesses and four positive program parameters,
with degree **at most3853**. Retained mask and history bounds make three
computed native fields positive at zeros. The one- and two-field modes are positive
zero-set graph bijections; eliminating the checksum preserves the accepted
outer relation through the parent's private sign normalization.
The mapped lower-degree option gives **285 operations / degree at most608**
with44 witnesses; the fixed43-witness alternative is282/1344. These are
specializations of twelve selected parent schedules, not a new partition
search or a global optimum. The separate75/87 frontier is unchanged.

The [duration-floor282 predecessor](Papers/research-wip/native-stream-queue/neary_woods_universal_duration_floor282.md)
gives282=139M+143A,262 certificate gates,7 comparisons,46 witnesses and
degree at most3980. Its input scale includes the duration, so one bound
is automatic; completeness retains valid-program synchronized padding.
The mask285 and loader288 parents remain reproducible.

The preceding [positive-mask-gap U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_mask_gap285.md)
gives **262 certificate /285=140M+145A polynomial operations**,
8 comparisons,47 positive witnesses and four positive program parameters,
with degree **at most3980**. Defining the mask above the quotient witness
removes one comparison and witness from the288 parent. The retained
mask-scale equation makes the restored bound slack positive at zeros;
the typed recoder proves the inverse mask gap positive. This is a positive
zero-set bijection with that parent, preserving its valid-program scope.
The low-degree option gives **295=140M+155A / degree at most608**,
257 certificate operations,13 comparisons and48 witnesses; keeping47
witnesses gives292/1344. The separate75/87 frontier is unchanged.

The preceding [loader-scale U9 polynomial](Papers/research-wip/native-stream-queue/neary_woods_universal_loader_scale288.md)
gives **262 certificate /288=141M+147A polynomial operations**,
9 comparisons,48 positive witnesses and four positive program parameters,
with degree **at most3980**. Defining the recoder scale from the paid
loader repunit removes one comparison and witness. Every positive new
tuple has a positive parent lift; completeness uses sufficiently long
leading-zero padding on valid U9 program slices. It is not an all-parent-zero
bijection or a completeness claim for arbitrary invalid program parameters.
The same rewrite gives **298=141M+157A / degree at most608**,257 certificate,
14 comparisons and49 witnesses; keeping48 witnesses gives295/1344.
The separate75/87 frontier is unchanged.

The [positive-scale291 parent](Papers/research-wip/native-stream-queue/neary_woods_universal_positive_scale291.md)
gives **262 certificate /291=142M+149A polynomial operations**,
10 comparisons,49 positive witnesses and four positive program parameters,
with degree **at most3980**. Two positive scale parametrizations absorb
native bound comparisons. The explicit inverse remains positive on the
shifted joint-index branch, giving a positive zero-set bijection with the
297 parent after the stated coordinate change. The separate75/87 frontier
is unchanged.

The earlier [positive-scale grouping frontier](Papers/research-wip/native-stream-queue/neary_woods_universal_positive_scale_partitions.md)
adds **301=142M+159A / degree at most608**, with257 certificate operations,
15 comparisons and50 witnesses. Other50-witness choices include297/1142
and299/766. Keeping49 witnesses gives a separate frontier ending at
298/degree-at-most1344. The exact finite search optimizes operation count
and conservative degree bounds over sixteen bases; witness counts vary,
so this is not a three-objective optimum. All schedules preserve accepted
outer instances, not every supplied coupled-parent zero.

The [coupled297 parent](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and_coupled.md)
gives **262 certificate /297=144M+153A polynomial operations**,
12 comparisons,51 positive witnesses and four positive program parameters.
Its total degree is **at most2311**, including every program coordinate.
The negative geometry-index branch is excluded by a joint population
contradiction. A remaining negative joint branch restores the parent by
two private positive-coordinate changes. This preserves the accepted
outer relation; no bijection of all supplied positive zeros is claimed.

The earlier [coupled factor-partition frontier](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and_coupled_partitions.md)
also gives **301=142M+159A / degree at most1092**,
**302=143M+159A / degree at most756**, and
**304=143M+161A / degree at most608**, all with51 witnesses.
The304 option has257 certificate operations and16 comparisons. An exact
subset search optimizes the stated degree bounds over four strong
treatments and grouped finalizers; it makes no global optimality claim.

The [two-index301 parent](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and_arithmetic.md)
remains available with260 certificate operations,14 comparisons and
degree at most2475. Its own sign theorem preserves the same positive
zero set as the [303-operation parent](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and_units.md).

The earlier [grouped unit finalizers](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and_partitions.md)
give lower-degree alternatives at the same51-witness interface, including
**303=143M+160A / degree at most1522**,
**305=143M+162A / degree at most1144**, and
**308=142M+166A / degree at most1076**. Their certificate/comparison
counts are256/16,255/17 and252/19 respectively. The full family has
operation/degree-upper-bound pairs301/2475,302/1707,303/1522,304/1296,
305/1144,307/1110 and308/1076. The finite search optimizes only these
propagated bounds within its specified factor-partition family.

The earlier303=144M+159A source remains reproducible with256 certificate
operations,16 comparisons,51 witnesses and degree at most2285. The
[raw joint-AND form](Papers/research-wip/native-stream-queue/neary_woods_universal_joint_and.md) retains the lower-degree
alternative246 certificate / **356=155M+201A**,37 comparisons,64 witnesses
and degree at most580. No exact degree is claimed for these U9 sources.

One joint AND replaces the separate recoder and selected-history AND
cores, retaining the independent population geometry. A paid bound on
the lower output makes the binary split unique; fresh positive native
extensions prove both directions. This preserves the complete outer
relation, not every old native witness tuple. The two remaining cores
have only one checksum, so the earlier history-checksum sign lemma is
not needed by the new unit finalizer.

A [population-fusion obstruction](Papers/research-wip/native-stream-queue/native_population_and_fusion_obstruction.md)
rejects simply concatenating the remaining geometry index with the four
AND truth fields. For every width D>=3 and arbitrarily large dyadic n,
positive recoder tuples with x=1,z=2 and Q=2^(D(n+1)) satisfy the proposed
combined population relation and have full positive native extensions.
Their false AND fields contribute exactly the excess D bits. This
refutes that recoder fusion, not the complete fixed-tag polynomial.

The separate [Wang B tape interface](Papers/research-wip/native-stream-queue/wang_b_single_and_tape.md)
uses one native AND to type a one-hot head and read/mark the current tape.
Its complete scalar mark graph costs74 certificate /124 polynomial
operations,17 comparisons,24 positive witnesses and degree at most40;
the head/read-only graph costs72/119 with16 comparisons. A finite-window
lemma initializes a literal Wang input with two gates after a paid initial
head/read predicate. An exact nonhalting lasso rules out substituting
final-tape reads for chronological reads.

The [packed Wang tape successor](Papers/research-wip/native-stream-queue/wang_b_packed_tape.md) pays uniform
chronological reads and optional marks in **139 certificate /192 polynomial
operations**,18 comparisons,31 witnesses and degree at most232. One AND
also types every positive one-hot head, the radix and a positive duration.
In that packet heads remain independently chosen: motion, instruction/control
selection and TM-to-Wang input encoding are not supplied. No universal
Wang-program bound is claimed.

The [Wang tape-and-motion batch](Papers/research-wip/native-stream-queue/wang_b_packed_motion.md) additionally pays
left/right/stay heads: **188 certificate /244=100M+144A polynomial**,
19 comparisons,35 witnesses and degree at most316. Its existential endpoint
projection is exactly non-erasing tape inclusion with dyadic initial/final
heads. That packet does not supply finite program control or TM-input coding.

The [five-report literal-ant review](Papers/research-wip/native-stream-queue/review_periodic_ant40_48_intake.md)
authenticates590 archive members and records the precise proof/source
coverage. Reports40/42/44 supply an all-length positive sentinel recoder,
periodic-board initialization and accepting endpoint for a fixed U15
halting language, with an additional paid Cantor pairing for one input.
The scoped review checks the1055-row recoder's228 residual identities,
source ledgers and primary machine interface; physical templates, the
full native-history theorem and the published simulation remain inherited.
Its complete cost conventions and program-to-tape encoding boundary are
kept explicit. These reports substantially extend the earlier toggle
component but do not improve the established84-operation bound.

The [ant coefficient/fusion intake](Papers/research-wip/native-stream-queue/review_ant47_48_intake.md) reviews the
later complete source grammars separately from their inherited simulation
proofs. The checked [endpoint reuse](Papers/research-wip/native-stream-queue/periodic_ant_endpoint_reuse48.md),
[six-block rotation sharing](Papers/research-wip/native-stream-queue/ant48_rotated_occurrence_sharing.md) and
[zero/CSE cleanup](Papers/research-wip/native-stream-queue/ant48_rotated_occurrence_cleanup.md) save **38,223
operations** together. The [joint source review](Papers/research-wip/native-stream-queue/review_periodic_ant_sharing48.md)
and [cleanup review](Papers/research-wip/native-stream-queue/review_ant48_rotated_occurrence_cleanup.md) prove the
all-value identities and disjoint composition. The33-row endpoint and
7,818-row rotation component pass installed normal/optimized replay.
Derived strict-literal complete counts are **14,620,711 /14,620,721** for
two/one positive inputs, with inherited465/467 witnesses and degree2,304,000.
The full multimillion-row successor stream was not regenerated or rehashed;
its unchanged prefix and simulation theorem remain inherited. The established
universal polynomial count remains84.

The [chronological toggle-tape component](Papers/research-wip/native-stream-queue/langton_ant_packed_toggle_tape.md)
costs **105 certificate /158=66M+92A polynomial**,18 comparisons,28 witnesses
and degree at most124. A mixed native scale types both positive radices;
all free-head endpoint pairs are realizable. Ant turns/motion, its periodic
hardware background, the input perturbation and acceptance remain outside
the component. These paid histories do not establish universal bounds.

The [positive native-scale coordinate](Papers/research-wip/native-stream-queue/native_binary_positive_scale.md)
gives prescribed AND **64 certificate /108 polynomial**,15 comparisons,
21 witnesses and degree at most28. Its positive zero-set bijection gives
[Wang motion241](Papers/research-wip/native-stream-queue/wang_b_packed_motion_positive_scale.md)
with18 comparisons,34 witnesses and degree at most316, and
[toggle155](Papers/research-wip/native-stream-queue/langton_ant_packed_toggle_positive_scale.md)
with17 comparisons,27 witnesses and degree at most124; certificates stay188
and105. Computing [six already-paid native fields](Papers/research-wip/native-stream-queue/native_binary_computed_fields.md)
further gives **AND90/degree44**,9 comparisons,15 witnesses;
**motion223/degree-at-most696**,12 comparisons,28 witnesses; and
**toggle137/degree-at-most256**,11 comparisons,21 witnesses. Computing
four fields instead gives AND96/28, motion229/316 and toggle143/124.
All are complete component polynomials with the same endpoint relations;
no controller, ant geometry or ordinary-input interface is added.

The [normalized native-unit helper](Papers/research-wip/native-stream-queue/native_binary_norm_units.md)
further gives **AND83/degree-at-most124**,5 comparisons,15 witnesses;
**Wang motion216/2112**,8 comparisons,28 witnesses; and
**toggle130/778**,7 comparisons,21 witnesses. Ordinary-strong alternatives
84/86,217/1602 and131/584 preserve the root-coordinate zero-set bijection;
normalization instead rebuilds five native auxiliaries while preserving
all outer histories.

The [native index/coupled-unit successor](Papers/research-wip/native-stream-queue/native_binary_index_coupled_units.md)
gives complete **AND80=43M+37A**,72 certificate operations,3 comparisons,
15 witnesses and degree **at most124**. The same guarded rewrite gives
**motion213/degree-at-most2020**,6 comparisons,28 witnesses, and
**toggle127/748**,5 comparisons,21 witnesses. Index-only82 preserves the
parent positive zero set; coupling restores two private coordinates on
a negative index branch and preserves the outer relation. These are
complete components, with their control and geometry scope unchanged.

The [fixed-program Wang compiler](Papers/research-wip/native-stream-queue/wang_b_packed_program.md) now pays
chronological instruction selection, current-read jumps, both control
endpoints and the common duration. Its six-instruction example costs
**350=150M+200A**,13 comparisons,37 witnesses,degree at most3838 for
window endpoints. A two-gate literal binary-input loader and paid head
typing give **352=151M+201A**,13 comparisons,40 witnesses,degree at most5767.
These are complete fixed-program halting predicates. The example is not
a universal instruction table, and that packet does not instantiate a
TM-to-Wang input morphism; no new universal operation bound follows.

The [computed-action successor](Papers/research-wip/native-stream-queue/wang_b_computed_actions.md)
defines four action hats from the paid edge sums and folds their bound
contribution as2J-E_J+3. The positive graph bijection removes four
comparisons and four witnesses, preserving the same fixed-program relation.
The example now costs **331=146M+185A**,305 certificate operations,
9 comparisons,33 witnesses and degree at most3838 at window endpoints;
literal input gives **333=147M+186A**,307 certificate operations,
9 comparisons,36 witnesses and degree at most5767. No universal table or
TM-input encoding is added;350/352 remain the reproducible parent counts.

Applying the [native coupled-unit rewrite](Papers/research-wip/native-stream-queue/native_binary_index_coupled_units.md)
to that computed-action example gives literal-input **330=147M+183A**,
310 certificate operations,7 comparisons,36 witnesses and degree
**at most5503**. This is still an illustrative fixed Wang program.

The [non-erasing TM-to-Wang compiler](Papers/research-wip/native-stream-queue/wang_b_nonerasing_tm_compiler.md)
now pays the explicit Theorem7 instruction expansion and ordinary binary
input pair map for any fixed total non-erasing binary TM. Its example
with one nonhalting state gives **642=285M+357A**,566 certificate operations,25 comparisons,
83 positive witnesses and degree **at most16124**. The pair loader and
finite blank exterior are part of the complete theorem. This642 example
is not a universal bound; its non-erasing-machine scope remains unchanged.

The [finite erasing-TM record compiler](Papers/research-wip/native-stream-queue/wang_b_erasing_bridge_compiler.md)
now supplies the missing transition compiler for every fixed total binary
TM with a unique halt. It appends successive tape records using only
non-erasing writes and pays the exact framed ordinary-input loader.
The illustrative erasing machine produces1481 nonhalting binary states
and19254 Wang instructions; no fixed universal table/input slice is instantiated.

The [dependency-projection audit](Papers/research-wip/native-stream-queue/native_binary_dependency_projection.md)
materializes that complete illustrative polynomial at **312942=118706M+194236A**,
312866 certificate operations,25 comparisons,23763 positive witnesses and
degree **at most12092924**. Every emitted gate reaches the output.
Tracking only the dependency coordinates queried by two guards preserves
both guards and every returned arithmetic packet; it makes the literal
large build feasible. This actual source count supersedes the earlier
conservative312967 estimate for the example, not the universal75/87 bounds.

The [compact record compiler](Papers/research-wip/native-stream-queue/wang_b_erasing_bridge_compact.md)
now realizes the same illustrative machine at **41286=15648M+25638A**,
41210 certificate operations,25 comparisons,3153 witnesses and degree
**at most1581824**. Four-bit records, an exact control quotient and shorter
paired Wang macros give377 nonhalting binary states and2362 instructions.
The complete framed ordinary-input source is emitted and every gate
reaches its output. This improves the general finite compiler and example;
it does not instantiate a universal table or a new universal bound.

A separate [positive NOR compiler for finite game graphs](Papers/research-wip/native-stream-queue/lattice_game_positive_nor.md)
forces exact Boolean outcomes using one bilinear row per nonterminal.
For a fixed acyclic graph with N vertices,h nonterminals and E edges,
its certificate costs E+3h operations with N+h positive witnesses;
a target-outcome polynomial costs E+3h+3N+2 and has degree4 when h>0.
The graph size is unbounded in the lattice-game universality theorem.
This finite-graph family supplies no fixed-variable universal polynomial
or paid ordinary-input interface.

The [377-operation predecessor](Papers/research-wip/native-stream-queue/neary_woods_universal_population377.md)
remains available with318 certificate operations,20 comparisons,66
witnesses and degree at most2285. Keeping its checksum separate gives
317 certificate /379=183M+196A,21 comparisons,66 witnesses and degree
at most2241.

Three changes compose on the [389-operation parent](Papers/research-wip/native-stream-queue/neary_woods_universal_population_projection389.md):
the [joint scale bound](Papers/research-wip/native-stream-queue/neary_woods_universal_population_joint_bound386.md)
saves three polynomial operations and one witness;
[shared history arithmetic](Papers/research-wip/native-stream-queue/neary_woods_universal_shared_history382.md)
reduces its raw history from161 to154 gates; and the
[padded checksum sign lemma](Papers/research-wip/native-stream-queue/neary_woods_universal_population_checksum387.md)
saves two more operations by merging the history checksum into the unit
product. The first change is a positive zero-set bijection, the second
preserves the entire polynomial, and the last preserves positive zeros
through a separate sign proof. The389 parent, its392-operation
output-only projection and the [395-operation parent](Papers/research-wip/native-stream-queue/neary_woods_universal_population_bound395.md)
remain available at degree bounds2241,2206 and2204 respectively.

A [population-width recoder](Papers/research-wip/native-stream-queue/native_binary_population_width_recoder.md)
replaces the enormous fixed-exponent chain with two paid gates, giving the
[399-operation universal parent](Papers/research-wip/native-stream-queue/neary_woods_universal_population_tag.md).
A redundant geometry bound and two unconditionally positive computed
coordinates then give389. The original U9 table, exact counter128n,
positive program slice and independent selected history are preserved.
The [counter obstruction](Papers/research-wip/native-stream-queue/clockwise_cts_counter_initialization_obstruction.md)
shows why the printed simulator's initialization cannot simply be relaxed.
Huge fixed numerals retain exact finite recipes; every use is charged.
The [519-operation quotient-chain](Papers/research-wip/native-stream-queue/neary_woods_universal_u9_quotient_chain.md),
[524-operation original U9](Papers/research-wip/native-stream-queue/neary_woods_universal_u9_tag_chain.md),
[528-operation U15](Papers/research-wip/native-stream-queue/neary_woods_universal_tag_chain.md) and
[557-operation baseline](Papers/research-wip/native-stream-queue/neary_woods_universal_tag557.md) remain reproducible.
The separate75 certificate /87 polynomial frontier is unchanged.

The [local target CRT theorem](Papers/research-wip/native-stream-queue/complete75_linear_strong87_target_crt.md)
shows that the weakened linear-strength auxiliary system admits arbitrary
positive targets, including R=p+4 within the preliminary first-index
bounds. These are not full polynomial zeros. The87-operation candidate
of degree183 remains unresolved; the historical87/degree203 theorem
retains its full strong equation.

## Layout

- [`Papers/`](Papers/README.md): the corrected editions
  (`<year>/jones<year>_corrected.tex` and `.pdf`), each with its consolidated
  editorial notes (`<year>/jones<year>_editorial_notes.md`: every discrepancy
  between a naive OCR reading of the printed article and the edition, with its
  classification and justification), the dated log of revisions and checks
  `EDITORIAL_NOTES.md`, the satellite article on the operation count of the
  1980 Theorem 5 (`1980/jones1980_theorem5_operations.pdf`) with its proofs
  and explorations, and the verification programs in `verification/`.
- [`Lean/`](Lean/README.md): the Lean 4 / Mathlib formalization, the library
  `Diophantine` of the root Lake workspace, with its status register
  [`STATUS.md`](Lean/STATUS.md), the [MRDP guide](Lean/MRDP.md) and the axiom
  audits in `Lean/checks/`.

## Highlights

- **MRDP in both directions.** `Diophantine.mrdp`: every recursively
  enumerable set of naturals is the projection of the natural zero set of one
  integer polynomial with finitely many witnesses, including input zero;
  `Diophantine.mrdp_iff` proves the converse, and `Diophantine.mrdp_dioph_iff`
  states it through Mathlib's `Dioph`.
- **The universal pair `(58, 4)`** of the 1980 and 1982 articles on positive
  inputs, from the complete (D1)–(D37) system of 1982 §5; the three printed
  1982 systems represent every r.e. set with 12, 14 and 28 positive witnesses.
- **Prime-representing polynomials** of 1976: an integer polynomial on twelve
  natural coordinates whose positive values are exactly the primes, and one of
  exact degree 13697; the 87-operation primality certificate.
- The 1974 exposition (Busy Beaver functions on ProveIt's machine model), the
  1978 Bounded Quantifier Theorem and Divisor Lemma, and the 1984
  register-machine encoding.
- The formalization introduces no axioms and no `sorry`; transitive axiom
  audits are in `Lean/checks/`. Coverage per article and the statements still
  open are in [`Lean/STATUS.md`](Lean/STATUS.md).
- The editorial review found and corrected errors in the printed articles;
  every correction is justified in the per-article notes.
- The smallest established complete universal straight-line certificate
  (satellite work on the 1980 Theorem 5) uses **75 operations (41 multiplications and34 additions/subtractions)**,
  with30 positive witnesses and19 equations; see
  [the complete proof](Papers/1980/FIXED_RAW_UNIVERSAL_75_PROOF.md).
  Three independent integration reviews and focused source/component checks
  pass. The [signed-projection refinement](Papers/research-wip/native-stream-queue/complete75_signed_projection_elimination101.md)
  retains75 operations with **20 positive witnesses and nine equations**.
  Its degree-84 polynomial is evaluable in **101=50M+51A operations**, with
  fixed compiler numerals and ordinary input. Conditional positivity is
  proved on the zero set; every original positive solution is preserved.
  The newer [bounded-projection polynomial](Papers/research-wip/native-stream-queue/complete75_bounded_projection_elimination99.md)
  costs **99=49M+50A**, with **19 positive witnesses** and degree84.
  Its comparison system costs76 with eight equations; a proved canonical
  compiler margin preserves the same accepted ordinary inputs.
  The [positive Pell-root coordinate](Papers/research-wip/native-stream-queue/complete75_positive_root89.md)
  gives **89=47M+42A**, with the same19 positive witnesses and exact
  degree148. It is bijective on positive solutions with the
  [reversed auxiliary degree160 source](Papers/research-wip/native-stream-queue/complete75_reversed_auxiliary89.md).
  Integer unit obstructions, displaced Pell indices and the new root-gap
  positivity proof justify the unsquared product. Its comparison circuit costs88.
  The [positive-root partitions](Papers/research-wip/native-stream-queue/complete75_positive_root_degree_tradeoffs.md)
  give **94 operations at degree84**, **93 at degree118**, and **92 at degree122**.
  In particular the degree84 option improves its preceding96-operation bound.
  The [coupled index/linear product](Papers/research-wip/native-stream-queue/complete75_coupled_index_linear88.md)
  gives **88=47M+41A**, with **19 positive witnesses** and exact degree151.
  Sharing k-hE removes one subtraction; the compiler masks exclude the
  remaining negative sign through a population-count contradiction.
  Its positive zero set equals the89 source's under the full compiler contract.
  Its [grouped variants](Papers/research-wip/native-stream-queue/complete75_coupled88_degree_tradeoffs.md)
  give **91 operations at degree130** and **93 at degree90**, retaining the
  full strong equation and the same positive zero set. The93/90 option
  supersedes93/118. The [linear input modulus](Papers/research-wip/native-stream-queue/complete75_linear_input_modulus89.md)
  gives **89=47M+42A at degree135**, with a proved positive coordinate map
  to the discriminant-modulus construction. Its [degree tradeoffs](Papers/research-wip/native-stream-queue/complete75_linear_input_degree_tradeoffs.md)
  give **90/132,92/114,94/80,95/72,96/62 and97/56**; all retain19 positive
  witnesses. The [positive auxiliary-gap coordinate](Papers/research-wip/native-stream-queue/complete75_auxiliary_gap_degree_tradeoffs.md)
  further gives **90/131,91/128,98/54 and99/52** with the same witness count.
  The [normalized strong witness](Papers/research-wip/native-stream-queue/complete75_normalized_strong87.md)
  lowers the universal polynomial to **87=48M+39A**, with19 positive
  witnesses and exact degree203. A sign-safe Pell norm restores the full
  parent equation through `i_old=Delta*i`; rebuilding five canonical
  auxiliaries proves converse input projection. All packed positivity,
  both ratio slacks and the ordinary-input contract remain unchanged.
  The later [asymmetric scale](Papers/research-wip/native-stream-queue/complete75_asymmetric_scale_tradeoffs.md)
  lowers these87/88 exact degrees to169/125 with the same operation counts
  and a full positive-zero bijection to each historical parent.
  The [factored first root](Papers/research-wip/native-stream-queue/complete86_factored_first_root.md)
  then gives86/179 and87/135, retaining19 positive witnesses through a full
  positive-zero bijection. The75-operation certificate and86-operation
  polynomial bounds remain distinct. The later
  [all-value first-norm refactoring](Papers/research-wip/native-stream-queue/complete74_factored_first_norm.md)
  lowers the comparison bound to74=40M+34A, with20 positive witnesses and
  nine comparisons, retaining the separate86 polynomial. These proved reductions are separate
  from the unsound or unresolved historical86/87 proposals below.
  The [weakened-bound86 candidate](Papers/research-wip/native-stream-queue/complete75_weakened_bound86_candidate.md)
  has exact signed parent identities and positive completeness. Its new
  [positive-index theorem](Papers/research-wip/native-stream-queue/complete75_weakened86_positive_index.md)
  proves soundness whenever computed R>0, without alpha>Z. R=0 is
  impossible; the later all-input theorem supplies false acceptance on actual
  program slices through R<0,mu<0.
  The [index-gap theorem](Papers/research-wip/native-stream-queue/complete75_weakened86_index_gap.md)
  makes p odd globally; R<0,mu>0 at zero wrap requires E<3p. The
  [gap-three exclusion](Papers/research-wip/native-stream-queue/complete75_weakened86_gap_three.md)
  strengthens R<0,mu>0 to n<p<=2n-5 by excluding all237 remaining
  necessary triples for p=2n-3. The
  [gap-five exclusion](Papers/research-wip/native-stream-queue/complete75_weakened86_gap_five.md)
  then gives n<p<=2n-7: the exact main-root residue forces X=2^p and
  all40 necessary triples fail the ratios. The
  [gap-seven exclusion](Papers/research-wip/native-stream-queue/complete75_weakened86_gap_seven.md)
  strengthens this to **n<p<=2n-9**: all96 power-of-two-X triples fail,
  and exact input/main-root residues exclude all three small-X lanes.
  The [gap-nine exclusion](Papers/research-wip/native-stream-queue/complete75_weakened86_gap_nine.md)
  now gives **n<p<=2n-11**:82 low-X lanes have uniform tail cutoffs,
  all215 remaining finite domains have exact ratio certificates, and the
  sole ratio-compatible case fails all four wrap classes. The
  [gap-eleven exclusion](Papers/research-wip/native-stream-queue/complete75_weakened86_gap_eleven.md)
  strengthens the same R<0,mu>0 branch to **n<p<=2n-13**: all1,413 finite
  ratio domains fail. A reusable theorem now reduces every fixed odd gap
  to finitely many necessary(q,p,w,Y), but does not bound the gap itself.
  Positive-mu gaps at least13 remain open; the negative-input results below
  distinguish the power branch from complete low-X scalar-data zeros.
  The [negative-input residue theorem](Papers/research-wip/native-stream-queue/complete75_weakened86_negative_input_residues.md)
  classifies an exact finite subsystem for fixed main/first Pell data:
  the negative input norm/discriminant, positive first-index slack, and
  necessary auxiliary target congruence. Passing classes give subsystem
  extensions, not full86 zeros. All20,160 necessary mask/offset/sign cases
  at q=16,p=21,n=15,X=2^21,Y=8192 are excluded. That packet alone does
  not reconstruct all candidate factors.
  The [auxiliary-sign successor](Papers/research-wip/native-stream-queue/complete75_weakened86_auxiliary_sign_lift.md)
  now proves that the exact allowed target residues are -p for p=1 mod4,
  and +/-p for p=3 mod4, and constructs all five positive auxiliary fields.
  Together with the CRT test, this gives a full negative-mu extension iff
  for each fixed set of validated first/main and outer-transport data.
  That conditional packet alone supplies no passing outer tuple. The
  full scalar-data extension below supplies complete zeros; the later
  all-input collapse and actual rejecting compiler now settle this specific
  proposal negatively. Its literal86/19-witness/degree203 source is unchanged.

  The [negative-input power-branch theorem](Papers/research-wip/native-stream-queue/complete75_weakened86_negative_power_gap.md)
  gives **n<p<=2n-19 only when R<0,mu<0 and X=2^p**. It bounds Y and
  reduces every fixed odd gap to a finite domain;2,475 ratio domains exclude
  all odd gaps through17 after the existing all-mask rejection of the sole
  survivor. It does not bound the negative-input X<2^p branch.

  The [infinite low-X outer family](Papers/research-wip/native-stream-queue/complete75_weakened86_infinite_outer_family.md)
  shows that the first/main norms, both ratios, actual main-root congruence
  and transport alone permit unbounded odd gaps at every fixed width d>=4.
  Its exact large-index certificate is only an outer subsystem; the next
  result pays the missing input, index and auxiliary conditions.

  The [complete negative-input family](Papers/research-wip/native-stream-queue/complete75_weakened86_full_negative_family.md)
  proves infinitely many **full positive19-coordinate zeros at x=1** for
  scalar constants B=16,d=4,b=1,MC=6,MF=12 and arbitrary positive DC,DR.
  They have R<0,mu<0 and unbounded odd gaps. Exact modular certificates and
  directed integer bounds verify a concrete deterministic Pell recipe for
  all19 coordinates without materializing the enormous integers. No actual
  universal program with these constants or false membership of x=1 is
  established by that scalar-data packet. The later all-input collapse
  removes that limitation and refutes this specific proposal on actual
  compiler slices. The established75/87 bounds remain unchanged.

  These results are not yet Lean formalized.
- The [computed-history-field sparse TM compiler](Papers/research-wip/native-stream-queue/gpcp_history_computed_fields744.md)
  gives a second complete universal route at **744 operations**,122 positive
  witnesses and exact degree187625. Its57-tile compiler retains the complete
  ordinary-input interface. The actual top history regions prove three
  computed truth fields positive before typing; restoration bijects the754
  checksum-positive slice and parent normalization has two preimages.
  Signed bound factors need not individually be+1.
- The [normalized four-tile tag predicate](Papers/research-wip/native-stream-queue/pcp_normalized_strong_history_units.md)
  costs **196=93M+103A operations**,28 positive witnesses and degree1015,
  including initially halted input. The preceding197-operation degree667
  alternative remains available. The input is an encoded tag-word sentinel;
  its [fixed-rule TM halt bridge](Papers/research-wip/native-stream-queue/binary_tag_fixed_halt_bridge.md)
  now has a proved unique pending halt activation and fixed block morphism.
  A [shared counter loader](Papers/research-wip/native-stream-queue/binary_tag_shared_counter_loader.md)
  now costs8 operations, with separate
  [dyadic-duration recoding](Papers/research-wip/native-stream-queue/native_binary_dyadic_duration_recoder.md)
  and [fixed input-format normalization](Papers/research-wip/native-stream-queue/clockwise_dyadic_input_normalization.md).
  Their [complete fixed-family composition](Papers/research-wip/native-stream-queue/binary_tag_complete_dyadic_compiler.md)
  gives an illustrative399-operation polynomial with69 positive witnesses.
  The [compressed program interface](Papers/research-wip/native-stream-queue/binary_tag_parameterized_compressed_compiler.md)
  costs397+mu(D), including a positive program-length bound. Its fixed
  numeral definitions remain explicit even when their binary expansions
  are enormous. The [ordinary-to-clockwise table compiler](Papers/research-wip/native-stream-queue/ordinary_tm_clockwise_compiler.md)
  supplies the actual finite simulation table and exact state counts.
- A [group-commutator substrate](Papers/research-wip/native-stream-queue/group_commutator_universal_substrate.md)
  represents every computably enumerable positive set by membership in a
  finitely generated SL(4,Z) subgroup, with a fixed quadratic ordinary-input
  curve costing five scalar operations. One fixed universal subgroup serves
  all programs with a six-operation program/input loader. The group embedding
  theorem is cited explicitly. The [complete matrix compiler](Papers/research-wip/native-stream-queue/group_complete_matrix_compiler.md)
  now pays every history, selection, control and duration predicate. It
  composes canonical history47, prescribed selected-source119, a regular
  macro controller and a47-operation repunit-population geometry kernel.
  For m=2^h fixed controller edges and p selector additions, its certificate
  costs **7m+3h+p+273**, with60 equations and m+87 positive witnesses.
  One polynomial costs **7m+3h+p+452**, of exact degree **max(112,12m+16)**.
  This is complete for a fixed macro table and yields an alternative
  universal construction through the fixed subgroup theorem. The universal
  alphabet has not been numerically instantiated; the75/87 numerical
  frontiers are unchanged.
  Its [computed-port successor](Papers/research-wip/native-stream-queue/group_computed_selector_ports.md)
  combines one shared typing kernel, sparse state flow and common powers,
  then eliminates the eight positive selector coordinates. Its certificate
  costs **C=3m+3h+p+222+f_flow-3min(h,3)**, with39 equations and m+59
  positive witnesses, where f_flow is at most twice the total macro length.
  The polynomial costs **C+116**, of exact degree **12m+112**.
- A [seven-dimensional Gram/mortality interface](Papers/research-wip/native-stream-queue/group_gram_zero_mortality.md)
  represents universal membership by a scalar zero using a12-operation
  positive input column, or by mortality with one nonnegative input matrix
  loaded in **13=5M+8A**. All other generators are fixed. A fixed-word
  polynomial has degree8; a uniform selected-word certificate remains open.
- The [projective endpoint](Papers/research-wip/native-stream-queue/group_projective_zero_mortality6.md)
  replaces matrix equality by an affine vector-action query. Its6D scalar
  and mortality input matrix costs **3=2M+1A**. The
  [range-typed compiler](Papers/research-wip/native-stream-queue/group_range_projective_compiler.md)
  pays the uniform vector histories with one AND kernel, removing the
  separate duration-height kernel. Its certificate costs
  **C=3m+3h+p+185+f_flow-3min(h,3)**. The
  [computed-kernel refinement](Papers/research-wip/native-stream-queue/group_projective_computed_kernel_fields.md)
  gives20 equations,m+34 positive witnesses and a **C+59** polynomial of
  degree24m+444. A degree12m+232 alternative uses22 equations,m+36 witnesses
  andC+65 operations. The fixed universal table is still uninstantiated.
  The [padded-program successor](Papers/research-wip/native-stream-queue/group_projective_padded_program_margin.md)
  combines a reflected boundary, a norm/checksum product and scalar
  projections. With controller-mask reuse and computed P, it gives
  **3m+3h+p+228+f_flow-3min(h,3)** polynomial operations,15 equations and
  m+31 positive witnesses, at degree136m+798. This requires m>=8 and a
  fixed numeral margin supplied by an explicit padded universal enumeration.
  Some lower-degree alternatives retain additional equations. The illustrative
  ten-letter table costs302; it is not a numerical universal alphabet.
  The [joint-bound and first-root composition](Papers/research-wip/native-stream-queue/group_projective_joint_first_norm.md)
  saves five more polynomial operations and one witness, giving
  **3m+3h+p+223+f_flow-3min(h,3)** operations,13 equations and m+30
  positive witnesses, at degree160m+928 for the same options. The
  illustrative table gives **259 certificate operations or297 polynomial
  operations**, with46 witnesses. A wider radix makes the joint bound
  sound; deleting the output bound is separately proved unsound.
  The [coupled index/linear successor](Papers/research-wip/native-stream-queue/group_projective_coupled_linear_unit.md)
  saves another three additions: **3m+3h+p+220+f_flow-3min(h,3)** polynomial
  operations,11 equations,m+30 witnesses and degree164m+920 for those
  same options. The illustrative table reaches **262/294 operations**
  with46 witnesses. Its extra native sign branch restores positive
  witnesses for the same ordinary input; the numerical75/87 bounds remain.
  Computing the [two input fields](Papers/research-wip/native-stream-queue/group_projective_computed_input_fields.md)
  and [checksum field](Papers/research-wip/native-stream-queue/group_projective_computed_checksum_field.md)
  then saves seven polynomial operations and three witnesses. Using the
  [retained strong coefficient](Papers/research-wip/native-stream-queue/group_projective_strong_coefficient.md)
  lowers the six-field degree by eight at unchanged cost. At that stage the bound
  for the same options is **3m+3h+p+213+f_flow-3min(h,3)** polynomial
  operations,9 equations,m+27 witnesses and SOS degree156m+872. The illustrative
  table is **261 certificate / 287 polynomial operations**,43 witnesses,
  SOS degree3368; without mask reuse it is262/288 at SOS degree2760.
  The [unsquared outer product](Papers/research-wip/native-stream-queue/group_projective_unsquared_outer_product.md)
  uses `Punit*(1+SOSouter)-1` with exactly the same positive zeros and
  operation/witness counts. Its degree is **110m+616** when both options are enabled,
  giving **2376** in the example, or **1944** without mask reuse. The
  previous degree3368/2760 polynomials remain SOS alternatives; the
  four-field variant is unchanged.
  The [factored native index](Papers/research-wip/native-stream-queue/group_projective_factored_native_index.md)
  removes four additions without changing the polynomial, taking the example
  to257/283 at degree2376. The
  [shifted native quotient](Papers/research-wip/native-stream-queue/group_projective_shifted_X_quotient.md)
  removes a bound witness and comparison through a positive bijection,
  saving three more polynomial operations. Write
  C=3m+3h+p+185+f_flow-3min(h,3)-epsilon, L=m+18 or2m+10 according to
  mask reuse epsilon, and nu=1+chi for the computed-P option chi. Its
  six-field bounds are **C-1 certificate operations,C+25-3chi polynomial
  operations,9-chi equations and m+27-chi positive witnesses**, at degree
  **nu(44L+9m+135)+44**. The ten-letter example with both options is
  **257/280 operations,8 equations,42 witnesses,degree4298**. Disabling
  mask reuse gives281/degree3594; retaining P gives283/degree2171 with
  mask reuse or284/degree1819 without it. Lower-degree factored-parent
  options remain286/degree 1211 and287/degree995 with44 witnesses, or
  four-field293/degree802 with46 witnesses. The universal numerical
  alphabet is still uninstantiated, so75/87 remain unchanged.
  The [shared history right-hand sides](Papers/research-wip/native-stream-queue/group_projective_shared_history_rhs.md)
  save one multiplication with the full polynomial unchanged, making the
  shifted-X example256/279 at degree4298. The
  [strong-unit successor](Papers/research-wip/native-stream-queue/group_projective_strong_unit_product.md)
  then preserves the integer zero set and polynomial cost while absorbing
  the strong comparison. Its generic certificate costsC+1, with8-chi
  equations,m+27-chi witnesses and aC+24-3chi polynomial of degree
  nu(36L+7m+105)+44; idle-only supplied-P tables have degree two lower.
  The example is **259/279 operations,7 equations,42 witnesses,degree3502**.
  Without mask reuse it is280/degree2926; supplied P gives282/degree1773
  with mask reuse or283/degree1485 without it. Shared lower-degree parent
  choices remain285/degree 1211 and286/degree995 with44 witnesses, or
  four-field292/degree802 with46 witnesses.
  The [port-bias folding](Papers/research-wip/native-stream-queue/group_projective_port_bias_folding.md),
  [joint-bound unit](Papers/research-wip/native-stream-queue/group_projective_joint_bound_unit.md)
  and [shared flow target](Papers/research-wip/native-stream-queue/group_projective_shared_flow_target.md)
  compose to give **259/276 operations, 6 equations, 42 witnesses,
  degree3504**, with polynomial split **117M+159A**, for the illustrative
  ten-letter table. Without mask reuse the polynomial costs277 at
  degree2928; retaining P gives279/degree1774 with mask reuse or
  280/degree1486 without it, both with7 equations and43 witnesses.
  These are complete fixed-table bounds; the75/87 numerical bounds persist.
  The subsequent [frozen idle padding](Papers/research-wip/native-stream-queue/group_projective_frozen_idle_padding.md)
  fixes duplicate idle hats to1 while retaining the full m-lane mask and
  scale. The example saves4M+8A and5 witnesses, reaching **247/264
  operations,6 equations,37 witnesses,degree3504**. The
  [idle-free successor](Papers/research-wip/native-stream-queue/group_projective_idle_free_paths.md)
  also removes edge0: every accepting path has a nonempty macro word after
  erasing idles. Fresh positive histories preserve the ordinary-input
  relation, while literal outputs are exact parent specializations.

  | Mask reuse | Computed P | Certificate / polynomial | Polynomial M / A | Equations / witnesses | Degree |
  |---|---|---:|---:|---:|---:|
  |Yes|Yes|244 / 261|113 / 148|6 / 36|3504|
  |No|Yes|245 / 262|114 / 148|6 / 36|2928|
  |Yes|No|244 / 264|114 / 150|7 / 37|1774|
  |No|No|245 / 265|115 / 150|7 / 37|1486|

  For n>=1 actual macro edges and k=m-n-1 duplicate idle lanes, the
  padding saving Delta is at least2k; removing edge0 saves another
  delta>=1. Both savings apply equally to certificate and polynomial
  costs. There are7-chi equations andn+27-chi witnesses, where chi records
  computed P. Empty tables keep the padding-only parent. Degrees and
  the original m-based geometry are unchanged;75/87 remain separate.

  [Reindexing the actual edge lanes](Papers/research-wip/native-stream-queue/group_projective_reindexed_edge_geometry.md)
  saves1M on the factored branch, giving the intermediate260 polynomial.
  It can also halve the old2n-lane geometry when n>=2 is a power of two;
  reused controller masks require n>=8. Such a halving at n>=8 saves3M+1A and
  lowers degree. Accepted inputs are preserved through fresh native
  witnesses. Separately, [shared selector packing](Papers/research-wip/native-stream-queue/group_projective_shared_selector_pack.md)
  reaches246 by an exact polynomial identity. Their
  [combined source](Papers/research-wip/native-stream-queue/group_projective_reindexed_shared_pack.md)
  gives this ten-letter table, retained by the later lane planner:

  | Mask reuse | Computed P | Certificate / polynomial | Polynomial M / A | Equations / witnesses | Degree |
  |---|---|---:|---:|---:|---:|
  |Yes|Yes|228 / 245|104 / 141|6 / 36|3504|
  |No|Yes|229 / 246|105 / 141|6 / 36|2928|
  |Yes|No|228 / 248|105 / 143|7 / 37|1774|
  |No|No|229 / 249|106 / 143|7 / 37|1486|

  For this ten-letter table, the controller word is the paid physical
  selector word plus a six-gate correction. The combined saving is16
  operations from261. Strong-unit alternatives give246/degree3502,
  247/2926,249/1773 or250/1485; unshifted supplied-P alternatives give
  252/1211 or253/995 with38 witnesses, and the four-field no-mask
  choice gives259/802 with40 witnesses. Generic tables retain audited
  fallbacks; these numerical examples do not instantiate the universal
  alphabet or improve the separate75/87 bounds.

  The preceding [label-aligned lane planner](Papers/research-wip/native-stream-queue/group_projective_label_aligned_lanes.md)
  compares at most six storage injections within the same m, paying all
  packing gates and retaining the preceding source when none is cheaper.
  Physical edge IDs, action order, state flow and scales are unchanged;
  fresh native witnesses prove the ordinary-input equivalence. The default
  ten-letter count remains245/degree3504. A nonaligned eight-letter table
  improves242 to227, with6 equations,34 witnesses and degree2240; an
  unbalanced twelve-letter table improves273 to270, and a reversed
  sixteen-letter table improves294 to281, both at degree3504. These
  comparisons use distinct fixed tables, not a universal numerical alphabet.

- The [complete binary input recoder](Papers/research-wip/native-stream-queue/native_binary_input_dilation130.md)
  represents `z=sum bit_j(x)*16^j` in **130=67M+63A** operations,
  with49 positive witnesses and34 equations. Its polynomial costs
  **231=101M+130A**, with exact degree40. Two inlined shifted inputs
  preserve the complete132 parent's polynomial identically. All typing,
  synchronization and bounds are paid. The separate
  [radix4 recoder](Papers/research-wip/native-stream-queue/native_binary_input_dilation129.md)
  costs129=65M+64A, with the same49 witnesses and34 equations; its
  polynomial costs230=99M+131A at degree40. It uses Q=q^2,B=2Q and
  proves the weaker raw-kernel hypotheses J>=9,J>q directly from paid
  bounds. It changes the represented function to `sum bit_j(x)*4^j`,
  so it does not replace the radix16 relation or share its polynomial.

- The [norm-unit recoder](Papers/research-wip/native-stream-queue/native_binary_input_dilation_unit179.md)
  reduces the complete radix4 polynomial to **179=86M+93A**, with36
  positive witnesses,15 comparisons and degree186; the certificate costs135.
  The radix16 version costs180 at degree240. Integer unit signs and explicit
  positive coordinate bijections preserve the complete represented graphs.
  A radix4 alternative retaining P costs182 at degree132, and the older
  degree40 polynomials remain available. For fixed width k>=4 the new
  recoder costs178+mu(k) polynomial operations, where
  mu(k)=floor(log2 k)+popcount(k)-1; its degree is27k+132.

- The [fixed-program GPCP input bridge](Papers/research-wip/native-stream-queue/gpcp_fixed_program_input_bridge.md)
  pays the framed ordinary-input and terminal boundaries. For a fixed
  k-bit alphabet, k>=4, its certificate costs134+mu(k) and its polynomial
  costs241+mu(k), where mu(k)=floor(log2 k)+popcount(k)-1. It has50
  positive witnesses,36 equations and exact degree2 max(20,k+1); k=4
  gives136/243 operations. Fixed rewrite tiles with nonempty sides, a fresh
  delimiter and the zero-step case establish the program convention.
  That boundary packet alone leaves the selected history open; the
  following affine-pair compiler supplies it. Applying the norm-unit
  recoder gives the same boundary in190+mu(k) polynomial operations,
  with37 witnesses and17 comparisons; k=4 gives192 at degree240.

- The [uniform affine-pair history](Papers/research-wip/native-stream-queue/pcp_uniform_affine_pair_history.md)
  completely certifies a nonempty common word over any fixed s-tile table
  of positive slopes and nonnegative offsets. One paid AND types the
  selectors, both histories, selected products, radix and common duration.
  Its literal table-dependent certificate H has19 comparisons and3s+26
  witnesses; the polynomial costs H+56. The illustrative three-tile
  table gives161/217 operations and degree400, or163/219 and degree328
  with the other paid layout.

  Its [norm-unit successor](Papers/research-wip/native-stream-queue/pcp_uniform_affine_pair_units.md)
  preserves the complete relation in H+3 certificate /H+32 polynomial
  operations, with10 comparisons and3s+20 witnesses. The same example
  gives164/193,90M+103A,29 witnesses and degree956; the alternate layout
  gives166/195 at degree782. The raw history remains a lower-degree option.

  [Factored transports](Papers/research-wip/native-stream-queue/pcp_affine_factored_transports.md)
  share repeated coefficients and common offset forms by exact integer
  polynomial identities. The 34-tile example saves104 operations in its
  history, reducing the preceding complete unit polynomial918 to814 at
  unchanged degree19782. Separately, the
  [slope-class history](Papers/research-wip/native-stream-queue/pcp_affine_slope_class_history.md)
  retains all original tile selectors but supplies products only for
  nonbaseline slope classes. With g exceptional classes across the two
  coordinates, its scale is N=s+g+4. The raw and unit sources have
  s+g+26 and s+g+20 witnesses, with the same19/10 comparisons and
  H+56/H+32 polynomial formulas. Signed slope differences are recovered
  as the true selected affine updates before the carry bound is used.
  The 34-tile table needs five products instead of68; its unfactored
  unit history falls728 to447 operations, with59 witnesses and degree2522.

- The [complete GPCP composition](Papers/research-wip/native-stream-queue/gpcp_complete_fixed_program.md)
  combines the original boundary and raw history with disjoint packing
  parameters. Its default costs H+134+mu(k) certificate and
  H+295+mu(k) polynomial operations, with54 comparisons and3s+78
  positive witnesses. The34-tile odd-integer example gives832/993,
  180 witnesses and degree8416; retaining the initial endpoint gives
  996 at degree3376. These are decidable example counts. A paid
  three-operation program loader supplies one fixed universal interpreter
  interface; that generic packet did not instantiate its universal table.
  The explicit construction below closes that separate numerical gap.

  The [complete norm-unit composition](Papers/research-wip/native-stream-queue/gpcp_complete_fixed_program_units.md)
  saves75 polynomial operations and19 witnesses. Its same illustrative
  machine gives **841 certificate /918=403M+515A polynomial operations**,
  26 comparisons,161 witnesses and degree19782. Keeping the initial
  endpoint supplied gives921,162 witnesses and degree8040; raw993/8416
  remains a degree alternative. The regrouped product contains nine
  sign-safe norms and one checksum; the second checksum stays explicit.

  The [slope-class composition](Papers/research-wip/native-stream-queue/gpcp_slope_class_compiler.md)
  compares every paid baseline pair after transport factoring, retaining
  both per-tile layouts as fallbacks. The table and chronological tile
  word remain fixed, and new packing scales receive fresh positive native
  witnesses. For the same34-tile example, the selected history costs381;
  the full unit compiler gives **526 certificate /603=259M+344A polynomial
  operations**,26 comparisons,98 witnesses and degree6202. Keeping the
  initial endpoint supplied gives606,27 comparisons,99 witnesses and
  degree2608. The raw alternatives cost678 at degree2596 or681 at
  degree1048. With selected raw-history cost H, the default unit formula
  is H+220+mu(k), with s+g+59 witnesses. The ordinary input and optional
  three-operation program loader remain paid; these numerical examples
  do not change the universal75/87 frontier.

  The [state-free-copy successor](Papers/research-wip/native-stream-queue/gpcp_state_free_copies.md)
  keeps the alphabet, symbol codes, all rewrite rules and input boundary,
  but copies only tape symbols and delimiters. Every genuine rule consumes
  the unique state, so its copied contexts contain no state; completeness
  rebuilds the selection from a nonempty accepting derivation. The converse
  is immediate from inclusion in the old tile table. The theorem concerns
  well-formed starts with distinct initial and accepting states, retaining
  the same leading-zero convention. The odd example becomes30 tiles,
  510/587 operations,94 witnesses and degree5642. Its supplied-value
  alternative is590/degree2384; the raw alternatives are662/2356 and665/952.

- The [explicit Neary–Woods U15,2 compiler](Papers/research-wip/native-stream-queue/neary_woods_explicit_universal_tm.md)
  instantiates Table16's29 instructions over two tape symbols. Its21-symbol
  rewriting alphabet uses width5. Removing state copy tiles is complete
  on valid program configurations, leaving **97 fixed tiles: five copies
  and92 rules**. Slope classes give five products, exponentN=106 and
  selected raw-history cost836. Equal32-symbol blocks encode each input
  bit, so the separately paid recoder uses width160, not width5.
  A positive block repunit and the fixed two-block morphism pay the
  ordinary-input conversion, including leading zero blocks.

  The resulting single polynomial has **992 certificate /1072=445M+627A
  polynomial operations**,27 comparisons,162 positive existential
  witnesses and degree485982. Three further positive values are program
  parameters: an encoded prefix, suffix scale and suffix value. Each
  r.e. positive-integer language has an effectively constructed valid
  parameter triple; arbitrary triples are not asserted to encode a machine
  configuration. Keeping the initial history value supplied gives1075,
  28 comparisons,163 witnesses and degree9100. Earlier all-state-copy
  slope and per-tile variants remain1153/178w and2278/399w. This is a
  numerical alternative universal construction, not an improvement to
  the separate75/87 frontier or an instantiation of the matrix alphabet.

  The [prefix-code successor](Papers/research-wip/native-stream-queue/neary_woods_prefix_universal.md)
  preserves those97 physical tiles but replaces fixed-width symbol digits
  by an injective binary prefix code. The two tape symbols have length2,
  states length5, and delimiters/accepting state length7. Consequently the
  same32-symbol input blocks use recoder width64. All boundary constants,
  tile affine maps and packing/native witnesses are rebuilt and paid.
  With six exceptional slope products, N=107 and H=823, its default has
  **977 certificate /1057=429M+628A polynomial operations**,27 comparisons,
  163 witnesses and degree201682. A supplied initial value gives1060,
  28 comparisons,164 witnesses and degree7332. The three positive program
  parameters and valid-slice universality theorem remain; this is a new
  coding of the same universal machine, not a polynomial identity between
  the two numeric encodings. The1072/162-witness source remains an alternative.

  The latest [bracket-anchored history](Papers/research-wip/native-stream-queue/gpcp_bracket_anchored_history.md)
  also removes the separator copy and separator symbols in the endpoints.
  A valid configuration's closing bracket cuts the upper tile word at a
  tile boundary. Its unique state forces exactly one rewrite tile in that
  row; cancellation then recovers the next configuration. This proves
  chronological history recovery without a fresh separator, on the stated
  valid-configuration domain. The universal table becomes96 tiles with
  H=812,g=6,N=106: **966 certificate /1046=423M+623A polynomial operations**,
  27 comparisons,162 witnesses and degree199806. Its supplied-value option
  gives1049,28 comparisons,163 witnesses and degree7276. The odd example
  separately becomes29 tiles and502/579 operations,93 witnesses,degree5502;
  its supplied-value alternative costs582 at degree2328. The same ordinary
  input, positive parameter slices and fresh native-extension requirements
  remain. The state-free587 and prefix1057 packets are retained predecessors.

- A [four-dimensional reset interface](Papers/research-wip/native-stream-queue/group_two_reset_mortality4.md)
  loads its affine input matrix in two operations. Exactly two resets
  represent universal membership, but unrestricted mortality accepts every
  input with at most three resets. The regular word restriction is explicit;
  its uniform Diophantine control remains unpaid.
- A [ten-dimensional unrestricted-mortality interface](Papers/research-wip/native-stream-queue/group_affine_guarded_mortality10.md)
  also loads its single affine input matrix in **2=1M+1A** operations.
  A weighted growth guard prevents invalid loading words from creating
  scalar zeros, and a fixed rank-one reset preserves synchronization under
  arbitrary repetition. All other matrices are fixed. This saves one loader
  operation relative to6D by increasing dimension; uniform word/history
  arithmetic is not included.
- The [nine-dimensional successor](Papers/research-wip/native-stream-queue/group_affine_guarded_mortality9.md)
  retains that loader with a three-coordinate guard. For a fixed selected
  duration n>=2 over s letters, its paid positive certificate costs
  (16n-8)s+9n-11 and its polynomial costs(16n-8)s+24n-20, with6n-3
  witnesses and degree at most2s; n=1 costs8s+5 polynomial operations.
  Under the compatible subgroup and input congruence, its unrestricted
  mortality predicate reduces exactly to the paid uniform four-history
  compiler. The packet imports the257/283 factored-index example, and the
  shifted-quotient theorem gives280 by composition; the later shared-history
  and strong-unit results give279 at degree3502; the subsequent shared-flow
  composition gave276 and the idle-free stage gave261. The reindexed/shared
  successor gives245 at degree3504, retained by the lane planner under
  the same existence equivalence.
  This is an existence reduction, not verification of an arbitrary supplied
  mortality word.
  The [seven-dimensional weighted adapter](Papers/research-wip/native-stream-queue/group_affine_weighted_mortality7.md)
  replaces the physical square scalar by a strictly separated signed sum.
  The [six-dimensional cone adapter](Papers/research-wip/native-stream-queue/group_affine_cone_mortality6.md)
  further replaces its three-coordinate guard by a two-coordinate guard
  with exact zero language `TTF*`. Both retain the **2=1M+1A affine loader**
  and unrestricted mortality. The6D input determinant is t^3 and its
  fixed reset satisfies R^2=-6R. These changes preserve the endpoint
  existence predicate, not the old scalar values or an arbitrary supplied
  mortality word certificate.
  The [4D weighted reset](Papers/research-wip/native-stream-queue/group_weighted_reset_mortality4.md)
  places the correctly loaded vectors into one varying rank-one reset.
  It has a **3=2M+1A quadratic loader** and supports unrestricted mortality;
  whole-space scalar factors prevent independent block erasure. The
  [5D alternating-block adapter](Papers/research-wip/native-stream-queue/group_affine_bipartite_mortality5.md)
  factors that reset into affine off-diagonal blocks, giving a
  **2=1M+1A affine loader** with a rank-two varying matrix. Its arbitrary-word
  parity formula proves unrestricted mortality despite that singularity.
  Both packets retain their named279-operation endpoint imports. The
  preceding245 compiler composes through the same existence theorem; none
  certifies an arbitrary independently supplied mortality word.
  The [exact-series rank obstruction](Papers/research-wip/native-stream-queue/group_guarded_mortality_rank_obstruction.md)
  proves physical rank6 and guarded rank9 for the actual universal fibre
  subgroup. This forbids fewer linear coordinates for those identical
  scalar values, including merging physical and guard states. It does
  not forbid another zero-equivalent construction or lower arithmetic cost.
- The [first-norm ratio audit](Papers/research-wip/native-stream-queue/complete75_first_norm_ratio_obstruction.md)
  rejects an apparent87-operation rewrite: after losing the upper ratio
  slack, an explicit CRT and positive Pell construction supplies zeros for
  every ordinary positive input at every fixed compiled constant tuple.
  The complete numerical bounds remain75/87.
- The [zero-offset modulus audit](Papers/research-wip/native-stream-queue/complete75_zero_offset_input_modulus_obstruction.md)
  rejects an88-operation degree135 candidate: modulus a forces
  2d*x+b=psi_2(v), leaving only O(log N) possible inputs up to N for each
  fixed compiler tuple. The [native divisibility audit](Papers/research-wip/native-stream-queue/native_binary_X_divisibility_obstruction.md)
  rejects a standalone55-operation selector at q=48 after dropping
  q divides X. That scale is excluded by the stronger joined matrix
  interface; neither result is a general arithmetic lower bound.
- The [positive-transport projection obstruction](Papers/research-wip/native-stream-queue/complete75_positive_transport_projection_obstruction.md)
  rejects a different exact87=47M+40A rewrite. Supplying the positive
  transport value C instead of positive F saves one addition but loses
  the condition F>0. A complete parametric construction then gives positive
  zeros at every ordinary input for every fixed actual compiler, retaining
  both ratio constraints, the strong auxiliary square and the input norm.
  This refutes that specific projection; the independent-gamma87 candidate
  below remains unresolved and the normalized-strong87 bound is separate.

- The [independent-quotient87 candidate](Papers/research-wip/native-stream-queue/complete75_independent_gamma87_alias.md)
  remains **unresolved**. Deleting gamma=rho+sigma gives a literal87-operation,
  degree151 relaxation containing all parent zeros, but the input-index bound
  v<R is lost. A conditional alias and positive main component at R=11
  expose the proof gap; R=11 is outside the full compiler range R>=3q+1,
  q>=16. This neither proves nor refutes the full independent-gamma87 candidate and supplies
  no full counterexample. The established numerical bounds remain75/87.
  The [exact period criterion](Papers/research-wip/native-stream-queue/complete75_independent_gamma87_period.md)
  now characterizes both input-Pell parity branches on each fixed genuine
  history. From a parent zero at x0, transfer to x is equivalent to a
  positive shifted width witness and g dividing2d*(x-x0), where
  g=gcd(2Delta,ord_H(2)), Delta=(a+2)^2-1 and H=4a+3.
  A ternary-index class forces6 to divide g.
  This conditional history theorem supplies no full false-input instance
  and leaves independent-gamma87 unresolved; computing the order is not a free circuit step.
  The [compiler and order filters](Papers/research-wip/native-stream-queue/complete75_gamma87_compiler_order_filters.md)
  restrict the ternary class to odd history length, an even window count
  and an even tile alphabet in the actual layout. A Lucas digit algorithm
  certifies lower divisors of g from proper factors of H, while size
  bounds exclude some prime-power contributions. These are necessary
  restrictions; the exact examples are packing fixtures, not full false
  inputs, and independent-gamma87 remains unresolved.
- The [Heisenberg audit](Papers/research-wip/native-stream-queue/heisenberg_two_generator_membership.md)
  gives a uniform four-positive-witness certificate for two fixed generators
  in H^r, at18r+10 graph operations or27r+12 polynomial operations and degree
  at most4. That whole family is decidable. Explicit three-letter targets
  show that pair counts and weighted-triangle bounds do not enforce order.

## Building and checking

From the ProveIt root (one build at a time, as the repository guidance
requires):

```powershell
$env:LAKE_JOBS = '1'; $env:LEAN_NUM_THREADS = '2'
lake build Diophantine
lake env lean Computability/HilbertTenthProblem/Lean/checks/MRDPAxioms.lean
```

Rebuild an edition with its engine, two passes, in `Papers/<year>/`; run a
checker with, for example,

```powershell
$env:PYTHONUTF8 = '1'; py Computability/HilbertTenthProblem/Papers/verification/round4_1984_checks.py
```

## Scope

The editorial notes compare each edition with the journal scan and its raw
Mathpix OCR, which they cite as `original/<year>/jones<year>.pdf` and
`original/<year>/jones<year>.tex`; these inputs are not included. The Lean
library uses ProveIt's `PAListCoding` for finite traces; its module
`PAListCoding.ExactTrace` keeps the Foundation library out of this
library's imports. Dated records in the editorial log and in
`Lean/STATUS.md` cite files by an earlier layout: `lean/` is `Lean/`,
`current/` is `Papers/`, and `vendor/pa-list-coding` is `PAListCoding`.
