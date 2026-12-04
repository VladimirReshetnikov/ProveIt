# BitAtlas: detailed theory notes and scope audit

These notes distinguish the integrated construction and its implementation from classical results on canonical trees and randomized set algebra. They are not a claim of priority for hash consing, dyadic path copying, treaps, or symmetric-difference-sensitive merge.

## 1. Model and notation

A finite bitvector has its length as part of its value. Let `ell` denote this length, let `w` denote packed word size (`w=64` in the prototype), and put

- `M = ceil(ell/w)`;
- `C = 2^ceil(log2(max(1,M)))`;
- `h = log2(C)`.

The word RAM has words large enough to address all retained objects and represent lengths, indices, identifiers, and cardinalities. A tuple consisting of a constant number of such words has constant size. Exact tuple dictionaries have expected amortized constant-time operations in the abstract cost model. Random treap priorities have a uniformly random relative order, independently of a fixed operation sequence. The operation sequence must not select its inputs after observing private priorities or the tree shapes they induce.

The prototype uses `std::unordered_map`, fixed word mixers, `std::vector`, and reproducibly seeded `std::mt19937_64`. These choices do **not** prove adversarial expected hash-table performance or ideal independent randomness. They implement the abstract algorithms exactly, and their collision behavior is tested separately. Rehashing and vector growth make the stated runtime bounds amortized even under favorable hashing. Expected structural call counts are a separate, per-call random-treap statement.

The key claim is additive cost accounting: once an immutable bitvector is represented by an atom, the set layer compares only word-sized atom IDs and never rehashes or compares payload words.

## 2. Dyadic word representation

### 2.1 Normal form

The prototype numbers logical bits least-significant-bit first within each packed word. Word `j` contains positions `64*j` through `64*j+63`. It clears unused high bits in the final word and treats every capacity word beyond `M` as zero. The canonical block tree is complete at capacity `C`.

A leaf is interned by its exact packed word value. An internal node is interned by the exact tuple `(height,left_id,right_id)`. A zero block `Zero[j]` represents `2^j` zero words; only `h+1` zero nodes are needed for a zero block of capacity `2^h`. An atom is interned by `(ell,root_id)`. Length fixes capacity and height, so there is no ambiguity from multiple padding capacities for the same vector.

The zero-length atom uses the canonical zero-word root at height zero, but its length distinguishes it from nonempty all-zero vectors. Thus the values empty, `0`, `00`, and so on remain distinct.

### 2.2 Canonicality theorem

**Block claim.** At a fixed height, two valid block handles are equal if and only if their expanded word sequences are equal.

**Proof.** At height zero, the exact word is the interning key, so both directions hold. At height `j+1`, equality of handles implies equality of the complete interning tuples and hence both child handles. Conversely, equality of the expanded blocks implies equality of their left halves and their right halves. The induction hypothesis gives equal child handles, hence equal parent tuples and a single interned parent. This proof uses exact tuple equality and does not assume hash values are collision free.

**Atom claim.** Two valid atoms in one arena have equal IDs if and only if they denote the same finite bitvector, including its length.

**Proof.** Equal atoms have equal lengths and equal padded roots, hence equal contents. Equal finite bitvectors have equal length, canonical capacity, normalized final word, and padded contents; the block claim gives equal roots, after which atom interning gives equal IDs.

### 2.3 Raw admission and lookup

Admission inspects `M` packed words and builds/interns their dyadic blocks. The full padded capacity satisfies `C < 2M` for positive `M`, so even a full-tree traversal has `O(M)` nodes. The implementation cuts zero suffixes into already canonical zero blocks. Creating needed zero heights costs `O(log(2+M))`, absorbed by `O(1+M)`. Atom admission therefore uses `O(1+M)` structural operations and expected amortized time.

Read-only raw lookup follows the same exact block dictionary structure, stops at the first absent block, and does not intern an absent key. Its upper bound is `O(1+M)`, followed by the set lookup if the atom exists. An ASCII convenience interface must first inspect each input character, so it has `O(1+ell)` character cost rather than `O(1+M)` packed-word cost.

A worst-case raw-input lower bound is `Omega(M)` word probes: fix a stored vector and query an equal-length raw vector that agrees on every inspected word. If a relevant input word remains unread, an adversary can alter one valid bit there, changing equality and singleton-set membership while preserving the execution so far. The lower bound is worst-case and does not assert that every unsuccessful lookup must read all words. It also does not apply to already trusted canonical handles.

### 2.4 One-bit edit

An edit finds the containing word along a path of height `h`, changes the selected bit, and interns the changed leaf and ancestors. It uses at most `h+1` block-interning requests plus one atom-interning request, hence expected amortized `O(log(2+M))` time and at most that many new blocks. If the word does not change, the unchanged root is returned. If previous edits are undone, exact canonicality returns the earlier root and atom even when the route of edits differs.

The prototype's `flip_bit` first reads the bit and then assigns its opposite. This performs two logarithmic descents but has the same asymptotic bound. Random access to a bit or word is logarithmic; the representation does not additionally retain a flat array promising constant-time access.

### 2.5 Sorted batch of bit assignments

The API takes `r` assignments at strictly increasing bit positions. Let `t` be the number of distinct word positions they touch. Assignments in one word are combined into clear/set masks in `O(r)` work. The tree traversal then visits only nodes on the union of the `t` root-to-word paths, plus a constant number of skipped sibling calls for each visited internal node.

At depth `j`, the number of visited nodes is at most `min(2^j,t)`. Consequently

`sum_{j=0}^h min(2^j,t) = O(t * (1 + log(C/t))) = O(t log(1+M/t))`

for `t>=1`. Total work is therefore

`O(r + t log(1+M/t))`,

and the same bound covers new-node requests. Empty edit batches cost `O(1)`. This is an upper bound in terms of touched words; no-op assignments can reduce actual newly allocated blocks further. A caller with unordered or repeated bit positions must normalize them first; its normalization cost is additional and is not hidden in the theorem.

The bound can be sharper than applying `t` independent edits, which would revisit shared ancestors and use `O(t log(2+M))` work. At `t=M`, the batch traversal is linear in `M` (plus the `r` supplied assignments).

## 3. Canonical set representation

### 3.1 Arena-local order and priorities

Each admitted distinct atom receives one stable registration ID. The set tree orders by that ID. It therefore implements an unordered mathematical set with an internal order; it does not promise lexicographic bitvector order, prefix queries, or string predecessor operations.

Each atom also receives a stable distinct priority. Distinctness is enforced in the prototype by rejecting repeated generated 128-bit priority pairs. Correctness does not depend on random quality. For the expected bounds, ideal uniform sampling without replacement supplies a uniform permutation of priorities; with fewer than half the finite priority space used, rejection has bounded expected cost. Ideal continuous independent priorities are an equivalent conventional model for finite instances. The seeded prototype generator is a practical approximation to that model, not a theorem about adversarially chosen inputs.

### 3.2 Set canonicality

For any finite atom set, the key of maximum priority uniquely determines the root. The IDs less than this root uniquely determine the left subset, and the greater IDs uniquely determine the right subset. Induction on cardinality gives a unique binary-search/max-heap tree shape. Interning every node by the exact tuple `(atom_id,left_id,right_id)` then makes every equal set have one root ID.

This is deterministic once the priorities and IDs have been assigned. Thus equivalent construction histories, including independent insertion orders and Boolean-operation histories within the same arena, converge to the same root. The two-level atom canonicality ensures that independently admitted equal raw vectors converge to the same atoms first.

All old nodes and atom contents remain immutable. Updating any historical version and combining any two versions therefore gives full and confluent persistence at the set interface.

### 3.3 Point operations and relations

Under ideal random priorities, searching or changing an `n`-element treap has expected `O(log(2+n))` structural work. Exact node dictionaries turn this into the corresponding expected amortized runtime. Admitting a raw `M`-word key adds `O(1+M)`; already admitted handles do not incur that term.

Version retention, root equality, atom equality, stored length, and stored cardinality take `Theta(1)` time. Handle enumeration costs `O(n)`. Exporting one atom costs `Theta(1+M)`; exporting ASCII bits costs `Theta(1+ell)`.

The prototype implements subset via difference and disjointness via intersection after elementary empty/equality/cardinality checks. They inherit the Boolean-operation upper bounds, but can intern temporary result nodes. They are semantically read-only with respect to their input versions, not allocation-free operations.

## 4. Adaptive Boolean algebra: an established result

Let

- `N = |A union B|` (using `|A|+|B|` instead only changes constants);
- `m = min(|A|,|B|)`;
- `d = |A symmetric_difference B|`;
- `q = min(m,d)`.

Define `F(N,0)=1` and, for positive `q`,

`F(N,q) = 1 + q log(1+N/q)`.

Canonical treap union, intersection, difference, and symmetric difference use expected `O(F(N,q))` structural work and node-construction requests. With expected amortized constant-time exact tuple dictionaries, this gives expected amortized `O(F(N,q))` time. Payload length does not occur.

This is the existing equality-aware treap result of Olle Liljenzin, *Confluently Persistent Sets and Maps* (2013), https://arxiv.org/abs/1301.3388, especially PDF pages 5--7. That work explicitly defines `k=min(|A symmetric_difference B|,min(|A|,|B|))` and states the adaptive bound for all four operations. The positive `1` and `log(1+...)` above regularize empty/equal sets and equal cardinalities; they are not an asymptotic improvement over that paper. The conventional smaller-operand treap merge bound is due to Blelloch and Reid-Miller, as cited there.

The implementation's `combine` routine matches this scheme: compare root IDs for equality first; stop on emptiness; if root atom IDs match, recurse on corresponding children; otherwise pivot on the higher-priority root and split the other treap; construct or join according to the Boolean truth table.

### 4.1 Explicit skeleton proof for the delta parameter

Let `T` be the canonical treap on `U=A union B`, and mark `D=A symmetric_difference B`. Every recursive call concerns an interval between earlier pivots. Its next pivot is the maximum-priority key in that interval, hence the corresponding root in `T`. Equality pruning stops whenever that interval contains no mark. Thus every expanded recursive pivot belongs to the ancestor closure `H` of the `d` marked keys in `T`.

For a key at rank distance `r` from a marked key on one side, it is that mark's ancestor exactly when it has maximum priority in the connecting interval, an event of probability `1/(r+1)`. To be an ancestor of any mark on that side, it suffices to consider the nearest mark. Sum the resulting harmonic terms over the `d+1` gaps between marks. Concavity of logarithm gives

`E|H| = O(d log(1+N/d))`

for positive `d`. If `d=0`, the two canonical root IDs are equal and the operation terminates in constant time.

### 4.2 Split work and a complete union proof

If the two root atom IDs differ and `x` is the higher-priority one, `x` is absent from the other operand. Otherwise its greater priority would force it to be the other root as well. Therefore all split pivots belong to `D`.

Suppose splitting at such a pivot `x` visits an other-operand node `y`. Let `b` be the number of keys of the other operand between `x` and `y`, including `y`. All these keys remain in the current recursive interval. A necessary event is that `x` has highest priority and `y` second highest among these `b+1` keys: `x` is the chosen top-priority pivot, and `y` is the search-path priority record nearest the split boundary. Under a uniform priority permutation this event has probability `1/[b(b+1)]`. For fixed `x`, there is at most one possible `y` for each value `b` on each side. Thus expected nonempty split visits for this pivot total at most

`2 * sum_{b>=1} 1/[b(b+1)] = 2`.

Each exclusive pivot occurs at most once, so expected split work is `O(d)`, including constant-factor leaf and construction work. Union introduces no output joins. Combined with the ancestor-closure bound, this proves its expected `O(1+d log(1+N/d))` structural bound directly.

Intersection introduces joins only when excluding an exclusive pivot. The analogous highest/second-highest record argument applies to the common output keys around that pivot and bounds these join visits by `O(d)` in expectation.

Difference and xor can also join when excluding a common pivot. The short union proof does not by itself bound all those joins. The full four-operation theorem is cited from the established analysis rather than asserting that this shorter argument silently covers them.

Combining the established delta bound with the conventional smaller-operand bound gives `q=min(m,d)`, since `x log(1+N/x)` is increasing in positive `x`.

## 5. Integrated member-edit theorem

Let a set have `n` members, let `old` be a member of length `ell` and `M` packed words, and let a sorted batch contain `r` assignments touching `t` words. Form the edited atom, delete the old atom, and insert the edited atom. The prototype checks that the old member exists. It preserves mathematical set semantics: if the edited value already occurs as another member, those values coalesce and cardinality drops by one.

For nonempty batches the expected amortized time is

`O(r + t log(1+M/t) + log(2+n))`.

For one bit the bound is

`O(log(2+M) + log(2+n))`.

The bound is additive because atom identity is a word-sized exact certificate. There is no intervening `Theta(M)` copy, full-payload hash, or equality scan. This integrated guarantee is the principal design benefit. It is compatible with classical components; no claim that the individual techniques or their general principle are globally new is established.

## 6. Representation-relative allocation lower bounds

These lower bounds apply only to explicit canonical binary blocks and binary Cartesian set trees with ordinary node records, in a cold instance where the required output records do not already exist. They are not cell-probe or unrestricted persistent-data-structure lower bounds.

### 6.1 One atom edit

Choose a one-bit assignment whose resulting packed word value has never occurred as a canonical leaf in the arena. Its new leaf must be allocated. Every ancestor of that leaf contains a subtree with this new content, so no identical ancestor existed before the edit. The result requires all `h+1` nodes on the path. Hence `Omega(log(2+M))` new block records are necessary for positive `M`, up to the usual constant treatment of one-word vectors.

### 6.2 One member replacement: both layers

Also require that the edited atom is newly admitted. Its registration ID is then larger than every previously admitted atom ID. Replacing an existing member with this fresh atom preserves output cardinality `n`.

In a uniformly random treap on these `n` output keys, the fresh maximum-ID atom has expected depth `H_n-1`: the key at distance `j` from the right end is its ancestor with probability `1/(j+1)`. Including the new atom's own node, its expected root path has `H_n` nodes. Every node on that path contains the previously nonexistent atom, so none could already be in the set interning table before this insertion. Thus expected new set records are `Omega(log(2+n))`.

Together the two layers require expected

`Omega(log(2+M) + log(2+n))`

fresh records in this representation. This matches the one-bit integrated upper bound, subject to expected constant-time interning and the explicit cold-instance assumptions. A witness family can start from all-zero vectors of distinct lengths, so the edited word `1` has not occurred before. Other set members can use distinct lengths larger than the edited vector's length; this avoids requiring all set members to have the same length or coupling their count to that length.

### 6.3 Batch atom editing

For `t` suitably separated changed word leaves in a complete capacity-`C` binary tree, their ancestor closure contains `Theta(t log(1+C/t))` nodes. In a cold non-repetitive instance where affected output blocks are distinct and absent from the interning table, each of those nodes requires a record. This matches the batch bound within the explicit binary-node representation.

Fresh distinct leaf-word witnesses require enough available word values. With a fixed 64-bit implementation and an arbitrary already saturated word arena, this is not an unconditional asymptotic statement about all inputs. More generally, shared or preexisting output blocks can lower actual allocations; the theorem is a worst-case representation-relative witness, not a statement that every batch incurs this many allocations.

## 7. Space and ownership

Let `D`, `K`, and `T` respectively count all word-block nodes, atom records, and set-tree nodes retained by the arena. Total representation space, including constant-size interning keys and priority records, is `O(D+K+T)` words under standard bounded-load table allocation. No full payload copy is attached to every atom: atoms store length and canonical block root.

The prototype owns strong interning tables and retains all entries until arena destruction. Consequently these counts include obsolete versions, temporary split/join nodes, and relation-query outputs that remain in the tables. Merely dropping a root handle does not reclaim them. A live-roots-only space theorem would require garbage collection or weak interning that this prototype does not implement.

The public wrapper tags handles with their owning arena and rejects cross-arena calls. Arena-local identities do not provide semantic equality across different arenas or processes. An arena must outlive its handles, and shared-thread access requires external synchronization.

## 8. What is and is not optimal

Matched bounds are: packed raw admission versus raw-input reading; constant-time canonical equality/version retention; and cold binary-representation allocation bounds for member editing. The adaptive Boolean bound is established prior art and has its usual ordered-comparison interpretation when claiming optimality.

No universal optimum is proved for all word-RAM sets, persistent arrays, lexicographically ordered string dictionaries, arbitrarily preprocessed values, compressed sets, or adversarial dictionary hashing. Higher-fanout blocks, specialized persistent arrays, tries, HAMTs, bitmaps, and decision diagrams make different operation/space tradeoffs. In particular handled lookup remains logarithmic in set cardinality in this implementation, and bit access remains logarithmic in vector word length.
