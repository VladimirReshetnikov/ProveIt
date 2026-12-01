# A4. Arithmetic circuit lower bounds and VP versus VNP: statements

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A4](README.md)

Lean declarations for these statements: [`lean.md`](lean.md).

## AF-V01. Uniform lower bound over every characteristic

There exists an absolute real $c>0$ such that, for every characteristic $p$ (zero or prime), there is $m_0(p)$ such that for every field $F$ of characteristic $p$ and every $m\ge m_0(p)$, every arithmetic circuit computing $\operatorname{HC}_m$ has more than

$$
m^{c(\log_2m)^{1/3}}
$$

gates. The same statement holds for $\operatorname{Perm}_m$ whenever $p\ne2$. The threshold depends only on the characteristic, not on the particular field.

## AF-V02. The same lower bound for approximating circuits

There exists an absolute real $c>0$ such that, for every characteristic $p$, some $m_0(p)$ works simultaneously for every field $F$ of that characteristic: for $m\ge m_0(p)$, any circuit approximating $\operatorname{HC}_m$, in the precise Laurent-series sense above, needs more than $m^{c(\log_2m)^{1/3}}$ gates. The same is true of $\operatorname{Perm}_m$ for $p\ne2$.

## AF-V03. VP is a proper subset of VNP over every field

For every field $F$, $\mathrm{VP}_F\subsetneq\mathrm{VNP}_F$. Here a polynomial family belongs to VP if its number of variables, total degree, and arithmetic circuit size are all bounded by a polynomial in its index. A family $f_n(x)$ belongs to VNP if, for a polynomially bounded number $r(n)$ of additional variables and a VP family $g_n$,

$$
f_n(x)=\sum_{e\in\{0,1\}^{r(n)}}g_n(x,e)
$$

as a polynomial over $F$.

## AF-V04. VNP is not contained in the approximation closure of VP

For every field $F$, $\mathrm{VNP}_F\not\subseteq\overline{\mathrm{VP}}_F$, where $\overline{\mathrm{VP}}_F$ consists of families whose variable counts and total degrees are polynomially bounded and which admit polynomial-size approximating circuits in the Laurent-series sense defined above.

## AF-V05. Real permanent — separately exposed special case

There are $c>0$ and $m_0\in\mathbb N$ such that, for every $m\ge m_0$, every arithmetic circuit over $\mathbb R$ computing the $m\times m$ permanent has more than $m^{c(\log_2m)^{1/3}}$ gates. This is a special case of AF-V01, recorded because the repository separately identifies it as the theorem in the paper's main text.

**Coverage of this project:** all four general result propositions in `Statement.lean`, plus the separately named real-permanent theorem in `Solution.lean`. This catalog reports the repository's statements and does not infer a Boolean P-versus-NP separation from them.
