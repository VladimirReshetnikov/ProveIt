# Source and scope audit

## Imported premise

- ProveIt web catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web
- AF-E01: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md
- Pinned Anthropic upstream: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean

Use the uniform version of the counting theorem with one machine and one absolute constant for every width. In particular the variable term is O(w^2 v log log(v)/sqrt(log(v))) in the exponent. Repeated clauses are removed and every variable is made to occur via a tautology. The source theorem is assumed, not independently verified.

## Other ProveIt material inspected

The main theorem/package index and web catalog were inspected through the GitHub connector, including the Anthropic and OpenAI theoretical computer science categories, AF-E01, AF-V01–05, OpenAI 378.1, and selected family 379 statements. The OpenAI web snapshot cites commit 3344da59991ed94f9ba711217b29c1d760badfa6. The OpenAI binary circuit lower bound is already stated in 378.1. The repository's existing `ai_theorem_consequences_2026-12-01/enp_circuits` paper uses local Cook–Levin reductions and the nondeterministic time hierarchy; this note extends that argument to a different basis. The `signed_multicover_research`, `weighted_counting_transfer`, `connected_counting_research`, and several other complexity package READMEs were examined to screen for overlap. No exhaustive reading of all the catalog's thousands of statements is asserted.

## Classical dependencies

- Jahanjou, Miles, Viola, Local reductions, ICALP 2015, https://arxiv.org/abs/1311.3171. Use the constant-depth local decoder for r=2 and exponential verifier time to get a binary O(n)-gate clause decoder.
- Nondeterministic time hierarchy (Seiferas–Fischer–Meyer; Zak). Use the strict separation NTIME(2^{3n/4}) from NTIME(2^n).

## Prior work and new contributions

- Wu and Wang, Circuit Lower Bounds for Extended Gate Bases from Subexponential Counting, 2 November 2026, https://arxiv.org/abs/2611.02560. Existing signed reduction/extended gate lower bounds include unbounded AND/OR with binary XOR. Do not claim this ordinary gate result is new.
- Bannach, Demaine, Gomez, Hecher, A Novel Reduction from #SAT to #2SAT Based on Symmetry: Simply Drop the Large Clauses, SOSA 2026, https://doi.org/10.1137/1.9781611978964.19. The long-clause selector identity is an instance of the signed clause deletion method.

The candidate extension is a signed identity for an entire dense CNF predicate with only one gate selector and one sign bit, followed by the joint long-clause and width budget, and a simultaneous all-k, infinitely-often lower bound for a single oracle-computable language. Arbitrarily many short clauses are counted as part of the primitive gate description, not gate cost. Guess length remains subexponential even for adaptive growing k. No priority guarantee is made.

No new result concerning P versus NP, arbitrary threshold gates, an almost-everywhere lower bound, or a polynomial-power lower bound is claimed. All runtime and lower-bound statements that rely on AF-E01 are conditional in this report. The compiler identity itself does not depend on that premise. The finite checks do not prove the asymptotic theorem, implement the imported fast counter, or substitute for its mathematical proof.
