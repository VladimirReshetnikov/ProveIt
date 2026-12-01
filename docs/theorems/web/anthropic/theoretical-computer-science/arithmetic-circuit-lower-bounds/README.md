<a id="anthropic-vp-vnp"></a>

# A4. Arithmetic circuit lower bounds and VP versus VNP

**Paper:** Claude (Anthropic), [*VP ≠ VNP over every field*](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/paper.pdf).  
**Repository:** [README](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/README.md); [definitions and statements](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean); [Lean proofs](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean).

For a field $F$, write

$$
\operatorname{Perm}_m(X)=\sum_{\sigma\in S_m}\prod_{i=1}^mX_{\sigma(i),i},\qquad
\operatorname{HC}_m(X)=\sum_{\substack{\sigma\in S_m\\\sigma\text{ is one cycle on }[m]}}\prod_{i=1}^mX_{i,\sigma(i)}.
$$

A circuit consists of constant gates, variable gates, and binary addition and multiplication gates, each of which counts toward its size. A polynomial $f\in F[X]$ is **approximated** with size at most $s$ if some size-$s$ circuit over the Laurent-series field $F((\epsilon))$ computes a polynomial $q\in F((\epsilon))[X]$ whose coefficients have no negative powers of $\epsilon$ and whose constant coefficient in $\epsilon$ is $f$; equivalently $q=f+\epsilon g$ with coefficients of $g$ in $F[[\epsilon]]$.

- [Statements](statements.md)
- [Lean declarations and proofs](lean.md)
