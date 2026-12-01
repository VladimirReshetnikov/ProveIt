# A3. A subexponential algorithm for k-CNF counting: statements

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A3](README.md)

Lean declarations for these statements: [`lean.md`](lean.md).

## AF-E01. Main Theorem — one uniform counting machine

There exist one deterministic Turing machine $M$, with finitely many stacks and finite stack alphabets, and one absolute constant $C\in\mathbb N$, such that the following holds for **every** $k\ge1$. Let $\varphi$ be a CNF formula on $n\ge4$ Boolean variables, each of which occurs, with $m\ge2$ clauses. Each clause has at most $k$ literals, and no clause is repeated. Given $k$ and $\varphi$ in the explicitly specified binary encoding, $M$ outputs the number of satisfying assignments in at most

$$
\left\lfloor2^{C\min\left\{\frac{km}{\sqrt{\log_2m}},\,
\frac{k^2n\log_2\log_2n}{\sqrt{\log_2n}}\right\}}\right\rfloor
$$

machine steps. Neither $M$ nor $C$ depends on $k,m,n$. The output is the exact count in $n+1$ bits, least significant bit first. In the formal encoding, a clause is a list: literals may repeat within it, contradictory literals and the empty clause are allowed, and clauses with different literal orders are different lists. The no-repetition requirement concerns the list of clauses. The [statement file](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean) specifies the input word in full (`encInput`, `encClauses`, `slot`).

## AF-E02. The Exponential Time Hypothesis is false, in the stated model

Let $s_3$ be the infimum of all $\delta\ge0$ for which some deterministic finite-alphabet machine decides satisfiability of every 3-CNF on $n$ variables, with no repeated clauses, in $O(2^{\delta n})$ time. Then $s_3=0$, equivalently the assertion $s_3>0$ is false. In explicit algorithmic form: for every $\delta>0$, there are a deterministic machine and a constant $c$ which decide all such 3-CNF instances in at most $c2^{\delta n}$ steps. AF-E01 additionally supplies a single counting algorithm with the displayed subexponential bound for the nondegenerate inputs in its statement.

**Coverage of this project:** these are exactly the two results designated as “main results” by the README and `MainResults.lean`. Tensor-contraction and compilation theorems in the paper's appendices are intermediate results; their correspondence is available in the linked paper index.
