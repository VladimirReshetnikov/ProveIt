# Proof Outline: Inscribing a Regular Tetrahedron in Every Convex Body in $\mathbb{R}^3$

## Theorem

Let $K \subset \mathbb{R}^3$ be a convex body — equivalently:

1. (**Compact formulation**) $K$ is compact, convex, and has nonempty interior; or
2. (**Bounded positive-volume formulation**) $K$ is bounded, convex, and has positive Lebesgue volume ($0 < \operatorname{vol}(K) < \infty$).

Then there exist four points $a_0, a_1, a_2, a_3 \in \partial K$ and a real number $s > 0$ such that
$$\|a_i - a_j\| = s \qquad \text{for all } i \neq j \in \{0, 1, 2, 3\}.$$
In particular, $\operatorname{conv}\{a_0, a_1, a_2, a_3\}$ is a non-degenerate regular tetrahedron inscribed in $K$ (contained in $\overline{K}$, and in $K$ itself whenever $K$ is closed).

In Lean, these are formalized in [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean) as:
- `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_isCompact`,
- `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_volume_pos`,
- `InscribedTetrahedron.exists_inscribed_regularTetrahedron_of_isClosed_volume_pos`,
together with `InscribedTetrahedron.interior_nonempty_iff_volume_pos`.

---

## Why naive approaches fail, and the core idea

Two tempting elementary strategies fail for general (non-smooth) convex bodies:

- **Fixed-orientation homothety**: even in $\mathbb{R}^2$, an upward-pointing equilateral triangle cannot be non-degenerately inscribed in a tall narrow isosceles triangle $\operatorname{conv}\{(-1, 0), (1, 0), (0, 100)\}$; any smooth approximation's upward triangle collapses to the sharp apex $(0, 100)$ with $s \to 0$.
- **Global maximum-size regular simplex**: maximizing edge length over all orientations can still leave one vertex strictly in the interior (e.g., in $\mathbb{R}^2$, the unique largest equilateral triangle inside $\operatorname{conv}\{(-1, 0), (1, 0), (0, 1.8)\}$ has base $[-1, 1] \times \{0\}$ and apex $(0, \sqrt{3}) \in \operatorname{int} K$).

The key idea here is to **anchor one vertex $a_0$ at a boundary point $p \in \partial K$ touched from inside by a ball $B(c_0, r) \subseteq K$**. Because $B(c_0, r)$ is smooth at $p$:
1. $K$ lies on one side of the unique tangent plane at $p$.
2. Every inward ray from $p$ enters $\operatorname{int} B(c_0, r) \subseteq \operatorname{int} K$ for a distance at least $2 r \cos\theta$, where $\theta$ is the angle to the inward normal.
3. Three unit vectors $u_0, u_1, u_2$ at mutual angle $60^\circ$ ($\langle u_i, u_j \rangle = \tfrac{1}{2}$) cannot all lie near the tangent plane — at least one must point well into the ball! This yields an **explicit uniform positive lower bound** $s \ge \frac{2\sqrt{2}}{3\sqrt{3}}\, r > 0$ on the edge length, completely preventing degeneration to $s = 0$ even when passing to limits from strictly-bottomed approximations.

The topological engine reduces cleanly to **2D Sperner's lemma** on a triangular grid (proved algebraically in $\mathbb{Z}/2\mathbb{Z}$), with no algebraic topology, degree theory, or Hahn–Banach separation required.

---

## Step 1 — Maximal inscribed ball and rigid-motion normalization

*Lean: `exists_maximal_inscribed_ball`, `exists_normalized_isometry` in [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean).*

1. Pick an interior point $c_0 \in \operatorname{int} K$. Since $K$ is compact, $K$ is bounded, so some $y \notin K$ exists. Along the segment $[c_0, y]$, taking $t^* = \sup \{t \in [0, 1] : (1 - t)c_0 + t y \in K\}$ produces a point $q \in \partial K$ with $\|c_0 - q\| \le \|c_0 - y\|$. Thus $\partial K$ is nonempty and compact.
2. Minimize $x \mapsto \operatorname{dist}(c_0, x)$ over the compact set $\partial K$ to obtain $p \in \partial K$ with $r := \operatorname{dist}(c_0, p) > 0$. The same segment argument shows $B(c_0, r) \subseteq K$ (otherwise a boundary point closer than $r$ would exist), and since $K$ is closed, $\overline{B}(c_0, r) \subseteq K$.
3. Apply a rigid motion $T(x) = U(x - p)$ (using a half-turn or negation `exists_linearIsometryEquiv_map_unit` from [`TetrahedronCone.lean`](Lean/InscribedTetrahedron/TetrahedronCone.lean)) mapping $p \mapsto 0$ and $c_0 \mapsto r e_3$, where $e_3 = (0, 0, 1)$. Let $K' = T(K)$. Then:
   - $K'$ is compact and convex, $0 \in \partial K'$, and $\overline{B}(r e_3, r) \subseteq K'$.
   - **$K' \subseteq \{x \in \mathbb{R}^3 : \langle x, e_3 \rangle \ge 0\}$** (elementary proof without Hahn–Banach): if some $y \in K'$ had $\langle y, e_3 \rangle < 0$, then setting $t = \frac{-r \langle y, e_3 \rangle}{\|y\|^2} > 0$ gives
     $$\|(-t y) - r e_3\|^2 = r^2 + t r \langle y, e_3 \rangle < r^2,$$
     so $-t y \in B(r e_3, r) \subseteq \operatorname{int} K'$. Since $0 = \frac{1}{1+t}(-t y) + \frac{t}{1+t} y$ is a strict convex combination of an interior point and a point of $K'$, convexity gives $0 \in \operatorname{int} K'$, contradicting $0 \in \partial K'$.

---

## Step 2 — Strictly-bottomed convex approximations $K_\varepsilon$

*Lean: `approxBody` and supporting lemmas in [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean).*

If $K'$ has a flat face in the plane $\{z = 0\}$, its radial boundary function from $0$ need not be continuous on the equator $S^1 = \{u \in S^2 : u_z = 0\}$. We remove any flat bottom while keeping the entire inscribed ball $\overline{B}(r e_3, r)$ intact.

For $\varepsilon \in (0, 1)$, define
$$K_\varepsilon := \bigl\{(1 - t)\,a + t\bigl((1 - \varepsilon)x + \varepsilon r e_3\bigr) \;\big|\; a \in \overline{B}(r e_3, r),\; x \in K',\; t \in [0, 1]\bigr\},$$
which is $\operatorname{conv}\!\bigl(\overline{B}(r e_3, r) \cup ((1 - \varepsilon)K' + \varepsilon r e_3)\bigr)$. Directly from this explicit representation:
- $K_\varepsilon$ is **compact** (continuous image of $\overline{B}(r e_3, r) \times K' \times [0, 1]$) and **convex**;
- $\overline{B}(r e_3, r) \subseteq K_\varepsilon \subseteq K' \subseteq \{z \ge 0\}$;
- **$K_\varepsilon \cap \{z = 0\} = \{0\}$**: every point of $(1 - \varepsilon)K' + \varepsilon r e_3$ has $z$-coordinate $\ge \varepsilon r > 0$, while every nonzero point of $\overline{B}(r e_3, r)$ has $z > 0$;
- **Interior-ball approximation**: if $B(y, \delta) \subseteq K'$, $0 < \varepsilon \le \tfrac{1}{2}$, and $\varepsilon \|y - r e_3\| < \delta / 4$, then $B(y, \delta / 4) \subseteq K_\varepsilon$ (for any $z \in B(y, \delta/4)$, take $t = 1$ and $x = (1 - \varepsilon)^{-1}(z - \varepsilon r e_3) \in B(y, \delta) \subseteq K'$).

---

## Step 3 — Continuous radial boundary function $\rho$

*Lean: `radialBound`, `continuousOn_radialBound` in [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean).*

Fix any compact convex $L \subseteq \mathbb{R}^3$ with $\overline{B}(r e_3, r) \subseteq L \subseteq \{z \ge 0\}$ and $L \cap \{z = 0\} = \{0\}$ (in particular $L = K_\varepsilon$). On the closed upper hemisphere $\overline{S^2_+} = \{u \in \mathbb{R}^3 : \|u\| = 1,\; \langle u, e_3 \rangle \ge 0\}$, define
$$\rho(u) := \sup \{s \ge 0 : s u \in L\}.$$
Then:
1. $\rho(u) \ge 0$, $\rho(u) u \in \partial L$, and $\rho(u) = 0$ whenever $\langle u, e_3 \rangle = 0$ (since $L \cap \{z = 0\} = \{0\}$).
2. **Exact ball lower bound**: for every $u \in \overline{S^2_+}$,
   $$\|(2 r \langle u, e_3 \rangle) u - r e_3\|^2 = 4 r^2 \langle u, e_3 \rangle^2 - 4 r^2 \langle u, e_3 \rangle^2 + r^2 = r^2,$$
   so $(2 r \langle u, e_3 \rangle) u \in \overline{B}(r e_3, r) \subseteq L$, giving $\rho(u) \ge 2 r \langle u, e_3 \rangle$.
3. **Continuity of $\rho$ on $\overline{S^2_+}$**: let $u_n \to u$ in $\overline{S^2_+}$.
   - *Upper semicontinuity*: $\rho(u_n)$ is uniformly bounded (since $L$ is bounded); any convergent subsequence $\rho(u_{n_k}) \to s$ satisfies $s u = \lim \rho(u_{n_k}) u_{n_k} \in L$ (since $L$ is closed), so $s \le \rho(u)$.
   - *Lower semicontinuity*: if $\langle u, e_3 \rangle = 0$ then $\rho(u) = 0 \le \rho(u_n)$ trivially. If $\langle u, e_3 \rangle > 0$, the midpoint $w := (r \langle u, e_3 \rangle) u$ satisfies
     $$\|w - r e_3\|^2 = r^2 \bigl(1 - \langle u, e_3 \rangle^2\bigr) < r^2,$$
     so $w \in B(r e_3, r) \subseteq \operatorname{int} L$. For any $s'$ with $r \langle u, e_3 \rangle < s' < \rho(u)$, $s' u$ is a strict convex combination of $w \in \operatorname{int} L$ and $\rho(u) u \in L$, hence $s' u \in \operatorname{int} L$. Therefore $s' u_n \in \operatorname{int} L \subseteq L$ eventually, giving $\rho(u_n) \ge s'$ eventually.

---

## Step 4 — Half-turn parameterization of equilateral cones

*Lean: `halfTurn`, `stdVec`, `dualDir`, `coneVec`, `exists_equilateralCone_equal` in [`TetrahedronCone.lean`](Lean/InscribedTetrahedron/TetrahedronCone.lean).*

We want three unit vectors $u_0, u_1, u_2 \in \overline{S^2_+}$ with $\langle u_i, u_j \rangle = \tfrac{1}{2}$ ($i \neq j$) such that $\rho(u_0) = \rho(u_1) = \rho(u_2) > 0$. Then $a_0 = 0$ and $a_{i+1} = s u_i$ form a regular tetrahedron of edge length $s$ with all four vertices on $\partial L$.

Take the three cube-diagonal unit vectors (requiring only $\sqrt{2}$, no trigonometry):
$$v_0 = \frac{1}{\sqrt{2}}(0, 1, 1), \qquad v_1 = \frac{1}{\sqrt{2}}(1, 0, 1), \qquad v_2 = \frac{1}{\sqrt{2}}(1, 1, 0).$$
They satisfy $\|v_i\| = 1$ and $\langle v_i, v_j \rangle = \tfrac{1}{2}$ for $i \neq j$. On the standard 2-simplex
$$\Delta^2 = \bigl\{t = (t_0, t_1, t_2) \in \mathbb{R}^3 : t_i \ge 0,\; t_0 + t_1 + t_2 = 1\bigr\},$$
define the dual direction
$$m(t) := (1 - 2 t_0,\; 1 - 2 t_1,\; 1 - 2 t_2), \qquad n(t) := \frac{m(t)}{\|m(t)\|}.$$
Direct algebra on $\Delta^2$ gives:
- $\frac{1}{3} \le \|m(t)\|^2 \le 3$ (so $m(t) \neq 0$ and $\|m(t)\| \le \sqrt{3}$);
- $\langle v_i, m(t) \rangle = \sqrt{2}\, t_i$;
- $n(t) + e_3 \neq 0$ everywhere on $\Delta^2$ (if $m(t) = -\|m(t)\| e_3$, then $t_0 = t_1 = \tfrac{1}{2}$, forcing $t_2 = 0$ and $1 - 2 t_2 = 1 \le 0$, contradiction).

For any unit vectors $a, b$ with $a + b \neq 0$, the **half-turn** ($180^\circ$ rotation around $a + b$)
$$Q(a, b)(x) := \frac{2 \langle x, a + b \rangle}{\|a + b\|^2}\,(a + b) - x$$
is a linear isometry with $Q(a, b)(a) = b$. Define continuously on $\Delta^2$:
$$u_i(t) := Q\bigl(n(t),\, e_3\bigr)(v_i) \qquad (i = 0, 1, 2).$$
Because $Q(n(t), e_3)$ is an isometry sending $n(t) \mapsto e_3$:
1. $\|u_i(t)\| = 1$ and $\langle u_i(t), u_j(t) \rangle = \langle v_i, v_j \rangle = \tfrac{1}{2}$ for $i \neq j$;
2. $\langle u_i(t), e_3 \rangle = \langle v_i, n(t) \rangle = \frac{\sqrt{2}\, t_i}{\|m(t)\|} \ge 0$, vanishing iff $t_i = 0$;
3. Since $t_0 + t_1 + t_2 = 1$, some $t_i \ge \tfrac{1}{3}$, and $\|m(t)\| \le \sqrt{3}$, so
   $$\max_{i} \langle u_i(t), e_3 \rangle \ge \frac{\sqrt{2}}{3\sqrt{3}}.$$

Setting $g_i(t) := \rho(u_i(t))$, each $g_i$ is continuous on $\Delta^2$, vanishes when $t_i = 0$, and at every $t \in \Delta^2$ satisfies $\max_i g_i(t) \ge 2 r \frac{\sqrt{2}}{3\sqrt{3}} > 0$.

---

## Step 5 — 2D Sperner's lemma and equal-value theorem on $\Delta^2$

*Lean: `sperner2D` in [`Sperner2D.lean`](Lean/InscribedTetrahedron/Sperner2D.lean) and `exists_equal_on_stdSimplex2` in [`SimplexEqualValue.lean`](Lean/InscribedTetrahedron/SimplexEqualValue.lean).*

### Combinatorial 2D Sperner's lemma (mod-2 double counting)
On the triangular grid $\{(i, j) \in \mathbb{N}^2 : i + j \le N\}$ ($N = M + 1 \ge 1$), let $c : \mathbb{N}^2 \to \{0, 1, 2\}$ satisfy the Sperner boundary conditions:
- $i = 0 \implies c(i, j) \neq 0$,
- $j = 0 \implies c(i, j) \neq 1$,
- $i + j = N \implies c(i, j) \neq 2$.

Define the $\mathbb{Z}/2\mathbb{Z}$ door indicator $\operatorname{door}(a, b) = \mathbf{1}_{\{a, b\} = \{0, 1\}}$ and $\operatorname{triDoors}(a, b, c) = \operatorname{door}(a, b) + \operatorname{door}(b, c) + \operatorname{door}(c, a)$. Checking all $3^3 = 27$ triples gives $\operatorname{triDoors}(a, b, c) = 1 \iff a, b, c$ are pairwise distinct (a rainbow triangle).

Summing $\operatorname{triDoors}$ over all upward elementary triangles $\{(i, j), (i+1, j), (i, j+1)\}$ and downward elementary triangles $\{(i+1, j+1), (i+1, j), (i, j+1)\}$ in $\mathbb{Z}/2\mathbb{Z}$, every interior horizontal, vertical, and diagonal edge appears twice and cancels ($x + x = 0$). On the bottom ($j = 0$) and left ($i = 0$) boundaries all door indicators vanish. On the hypotenuse ($i + j = N$), setting $b_i = \mathbf{1}_{c(i, N - i) \neq 0} \in \mathbb{Z}/2\mathbb{Z}$, each hypotenuse edge equals $b_{i+1} - b_i$, telescoping to
$$b_N - b_0 = 0 - 1 = 1 \neq 0 \quad \text{in } \mathbb{Z}/2\mathbb{Z}.$$
Hence at least one elementary triangle is rainbow.

### Continuous equal-value theorem on $\Delta^2$
Color each $t \in \Delta^2$ by an index $\operatorname{color}(t) \in \{0, 1, 2\}$ maximizing $g_i(t)$. Since $\max_j g_j(t) > 0$ everywhere while $t_i = 0 \implies g_i(t) = 0$, we have $t_i = 0 \implies \operatorname{color}(t) \neq i$. Applying `sperner2D` to the grid $N = n + 1$ yields triples $x_n^{(0)}, x_n^{(1)}, x_n^{(2)} \in \Delta^2$ with $\operatorname{color}(x_n^{(a)}) = a$ and $\|x_n^{(a)} - x_n^{(0)}\|_\infty \le \frac{1}{n + 1}$. By compactness of $\Delta^2$, a subsequence converges to a common point $t^* \in \Delta^2$. Continuity gives $g_a(t^*) \ge g_b(t^*)$ for all $a, b$, so
$$g_0(t^*) = g_1(t^*) = g_2(t^*) \ge 2 r \frac{\sqrt{2}}{3\sqrt{3}} > 0.$$

---

## Step 6 — Limit $\varepsilon_n \to 0$ and volume equivalence

*Lean: `exists_inscribed_regularTetrahedron_normalized`, `exists_inscribed_regularTetrahedron_of_isCompact`, `interior_nonempty_iff_volume_pos`, `exists_inscribed_regularTetrahedron_of_volume_pos` in [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean).*

1. Apply Steps 3–5 to $L_n := K_{\varepsilon_n}$ with $\varepsilon_n = \frac{1}{n + 2}$. For each $n$ we obtain vertices $a_n : \{0, 1, 2, 3\} \to K'$ and edge length $s_n \ge \frac{2\sqrt{2}}{3\sqrt{3}}\, r > 0$ with $a_{n, 0} = 0$, $a_{n, j} \in \partial K_{\varepsilon_n}$ ($j = 1, 2, 3$), and $\|a_{n, i} - a_{n, j}\| = s_n$ for $i \neq j$.
2. By compactness of $(K')^4$, pass to a convergent subsequence $a_{\varphi(k)} \to a \in (K')^4$. Then:
   - $\|a_i - a_j\| = s := \|a_0 - a_1\| \ge \frac{2\sqrt{2}}{3\sqrt{3}}\, r > 0$ for all $i \neq j$;
   - $a_0 = 0 \in \partial K'$;
   - For $j \in \{1, 2, 3\}$, $a_j \notin \operatorname{int} K'$: if $B(a_j, \delta) \subseteq K'$, then for large $k$, $\varepsilon_{\varphi(k)} \|a_j - r e_3\| < \delta / 4$ and $a_{\varphi(k), j} \in B(a_j, \delta / 4)$, so Step 2 gives $B(a_j, \delta / 4) \subseteq K_{\varepsilon_{\varphi(k)}}$, forcing $a_{\varphi(k), j} \in \operatorname{int} K_{\varepsilon_{\varphi(k)}}$, contradicting $a_{\varphi(k), j} \in \partial K_{\varepsilon_{\varphi(k)}}$.
   Thus all four vertices $a_0, a_1, a_2, a_3$ lie on $\partial K'$. Pulling back via $T^{-1}$ gives the inscribed regular tetrahedron in $K$.
3. **Volume formulation**: for any convex set $K \subseteq \mathbb{R}^3$,
   $$(\operatorname{int} K).\mathrm{Nonempty} \iff 0 < \operatorname{vol}(K)$$
   (an interior ball has positive Lebesgue measure; conversely, if $\operatorname{int} K = \emptyset$, then $\operatorname{affineSpan}_{\mathbb{R}} K \neq \top$, which has Haar measure $0$). If $K$ is bounded, $\operatorname{vol}(K) < \infty$ and $\overline{K}$ is compact, convex, with $\operatorname{int}(\overline{K}) = \operatorname{int} K$ (by `Convex.interior_closure_eq_interior_of_nonempty_interior`), hence $\partial(\overline{K}) = \partial K$. Applying the compact theorem to $\overline{K}$ yields the bounded positive-volume theorem directly.

---

## Lean module map & axiom audit

| Module | Role |
| --- | --- |
| [`Sperner2D.lean`](Lean/InscribedTetrahedron/Sperner2D.lean) | 2D Sperner's lemma on the triangular grid (`sperner2D`) |
| [`SimplexEqualValue.lean`](Lean/InscribedTetrahedron/SimplexEqualValue.lean) | 2D KKM equal-value theorem on `stdSimplex2` (`exists_equal_on_stdSimplex2`) |
| [`TetrahedronCone.lean`](Lean/InscribedTetrahedron/TetrahedronCone.lean) | Half-turn parameterization and equilateral cone theorem (`exists_equilateralCone_equal`) |
| [`ConvexBody.lean`](Lean/InscribedTetrahedron/ConvexBody.lean) | Maximal ball, normalization, `approxBody`, `radialBound`, main theorems, volume equivalence |
| [`InscribedTetrahedron.lean`](Lean/InscribedTetrahedron.lean) | Root facade module |
| [`Audit.lean`](Lean/InscribedTetrahedron/Audit.lean) | `#print axioms` audit of all 7 public theorems |

All public declarations are audited in [`Audit.lean`](Lean/InscribedTetrahedron/Audit.lean) to depend solely on the three standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.
