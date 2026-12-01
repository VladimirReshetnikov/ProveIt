<a id="anthropic-lattices"></a>

# A5. Lattice algorithms and lattice-based cryptography

This project contains four papers. The catalog below includes **all 132 statements that the repository designates as main statements**: 81, 24, 19, and 8 for Papers 1–4 respectively. Some are numbered corollaries, abstract consequences, or explicitly singled-out special cases. The separately classified 190 intermediate or detailed statements and 63 machine-consistency theorems are outside this main-result list.

Each entry supplies the source description and the **complete formal proposition**, including its quantifier order, hypotheses, probability guarantees, and resource bounds. In this project a named `def … : Prop` is the statement to be proved; the separately linked lowercase `theorem` is its proof. The links below point to actual proof-bearing files, not to the intentionally unproved `Challenge/` comparison templates. The formal text retains the source's local namespaces and notation; definitions are supplied by the linked statement file and the glossary links below.

The repository reports proofs without additional mathematical axioms. No fresh Lean build was performed for this catalog. Printed and formal statements are not identical in every implementation convention: the formalization counts machine steps, sometimes introduces polylogarithmic overhead, and specifies finite representations and algorithm inputs. See the linked departures document for the complete comparison.

[Project README](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/README.md) · [Item-by-item paper index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/docs/INDEX.md) · [Formalization departures](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/docs/departures.md)

## Shared notation and conventions

- A lattice is a discrete additive subgroup of a finite-dimensional Euclidean space, whose rank is the dimension of its real span. Algorithmic inputs here are represented by rational bases or integral Gram matrices. The dual lattice is $L^*=\{y:\langle y,x\rangle\in\mathbb Z\text{ for every }x\in L\}$.
- $\lambda_i(L)$ is the least radius containing $i$ linearly independent lattice vectors. $\det L$ is its covolume, and, for positive rank, $\operatorname{nd}(L)=(\det L)^{1/\operatorname{rank}L}$.
- `SVP γ` asks for a nonzero vector of length at most $\gamma\lambda_1(L)$; `SIVP γ` asks for a full independent set whose lengths are at most $\gamma\lambda_n(L)$. `SMP γ` uses the separate bounds $\gamma\lambda_i(L)$. `CVP γ` asks for a lattice point within $\gamma$ times the distance from a given target to the lattice. `SAP γ` asks for an approximately shortest lattice vector outside a specified subspace. `GapSVP γ` distinguishes the promised cases $\lambda_1(L)\le r$ and $\lambda_1(L)>\gamma r$.
- `SIS` is the small integer solution problem: given a matrix modulo $q$, find a nonzero integer kernel vector satisfying the stated norm bound. `LWE` is learning with errors: recover a secret, or distinguish samples from uniform, from noisy linear equations modulo $q$. Each entry's precise dimensions, distributions, norms, and success criteria are those in its linked definition file. Module versions work over the specified polynomial quotient ring.
- $\rho_s(x)=e^{-\pi\|x\|^2/s^2}$; the discrete Gaussian weights lattice points in proportion to this function (with the specified center or covariance). The smoothing parameter $\eta_\varepsilon(L)$ is the infimum of positive scales for which the Gaussian mass of the nonzero dual lattice at reciprocal scale is at most $\varepsilon$.
- `∃` and `∀` mean “there exists” and “for every”; `→` is implication; `∧` is conjunction. `∀ᶠ n in atTop` means “for all sufficiently large $n$”. A filter named `largePowersOfTwo` restricts that phrase to powers of two. `ℕ`, `ℤ`, `ℚ`, and `ℝ` denote natural numbers, integers, rationals, and reals. `Fin n` is an index set of size $n$; a function `Fin n → …` is a length-$n$ vector.
- A `QuantumProgram` is a program of the repository's quantum word RAM. `Solves`, `Returns`, `LasVegasCounted`, and similar predicates record the precise input/output law and resource guarantees. Constants and programs quantified before an input family are uniform over that family. Each displayed statement has its own constants.

[Lattice and cryptographic problem definitions](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Lattices.lean) · [Program and resource predicates](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Programs.lean) · [Circuit conventions](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Circuits.lean) · [Probability conventions](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/Common/Probability.lean) · [Paper 1 notation](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/lattices/PaperDefs/P01/Notions.lean)

## Papers

- [A5.1. Galactic quasi-polynomial quantum algorithms for integral and module lattices](paper-1-galactic-quasi-polynomial-quantum/README.md)
- [A5.2. Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP](paper-2-approximate-search-svp-reduces-to-sis/README.md)
- [A5.3. A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates](paper-3-a-converse-of-the-dual-attack/README.md)
- [A5.4. Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus](paper-4-public-key-encryption-from-gapsvp/README.md)
- [Formal notation reference for the lattice statements](lean-notation.md)
