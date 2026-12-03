# The circumradius law

Research note, 2 December 2026. Universal lower bounds for the asymptotic
rank of tensors in every rectangular format and every odd order, derived
from the OpenAI preprint "Euclidean geometry in the asymptotic spectrum of
tensors" (24 November 2026 edition), whose theorems are assumed.

## Files

| File | Content |
|---|---|
| `paper.pdf`, `paper.tex` | the note (12 pages), with full proofs |
| `REVIEW.md` | review notes on the OpenAI preprint |
| `SOURCES.md` | what was taken from where, and how closely each source was read |
| `verification/geometry.py` | the function `G`, Fermat–Weber cost, mean width, the extremal triangle |
| `verification/verify.py` | eight numerical checks of Section 4 and of the quoted values |
| `verification/verification_output.txt` | recorded output of the full run |

## Results

For `a, b, c > 0` sorted as `x <= y <= z`:

```
G(a,b,c) = x + y            if z >= x + y
         = z                if x^2 + y^2 <= z^2 < (x + y)^2
         = xyz / (2 * area) if z^2 < x^2 + y^2     (circumdiameter of the triangle x, y, z)
```

Assuming four quoted statements of the preprint (Inputs E, X, C, Z in
Section 2 of the paper):

1. **Theorem 1.1.** Over every field there are tensors of format
   `n^a x n^b x n^c` and a spectral point `F` with `F(T) >= n^(G(a,b,c) - eps)`.
   So their asymptotic rank is at least `n^(G - eps)`, the rank and border
   rank of `N` direct copies are at least `N n^(G - eps)`, and over infinite
   fields this holds for generic tensors.
2. **Theorem 1.2.** No placement of three parties in a Hilbert space gives
   a Euclidean spectral point with value above `n^G(a,b,c)` on the format.
3. **Corollary 1.3.** `G` exceeds the largest flattening exponent exactly
   when the triangle with sides `a, b, c` is acute. For `n x n x n^c` the
   exponent is `2 / sqrt(4 - c^2)` for `c < sqrt 2` (`2/sqrt 3` at `c = 1`).
4. **Corollary 1.4.** Order `2m+1`: tensors in `(k^n)^{(2m+1)}` with
   asymptotic rank at least `n^(2m^2 / sqrt(4m^2 - 1) - eps)`, above the
   flattening bound `n^m`. Even orders: Euclidean spectral points never beat
   flattening.

Two intermediate results:

- **Theorem 3.1** (uses Inputs E, X, C). The largest Euclidean price in a
  format with leg dimensions `2^(h w_i)` at sites `x_i` is
  `h * min_p sum_i w_i |p - x_i|` up to `o(h)`.
- **Theorem 4.1** (unconditional, elementary). For three weighted points,
  `sup FW_w(x) / W(x) = G(w)`, where `W` is the mean width (half the
  perimeter).

## Running the checks

```
cd verification
python3 verify.py --quick     # under a minute
python3 verify.py             # about seven minutes
```

Requires `numpy` and `scipy`. The checks cover Section 4 (the extremal
problem and its lemmas), the bounds for higher orders, and the numbers
quoted in the paper. They do not and cannot test the imported inputs.

## Status

- Conditional on the preprint. Its Part I was read in full; its Parts II and
  III, which prove that spectral flats exist, were not verified.
- Lower bounds only, by one method. The true universal exponents are not
  determined, and the obtuse region is not claimed to be flattening-tight.
- Existence of hard tensors is by genericity; no explicit tensor is given.
- Overlap with prior work. The balanced case `a = b = c` is the lower bound
  catalogued as Hexagon C20 (Alman, Michałek, Vassilevska Williams). The
  acute/obtuse threshold (generic tensors beat flattening exactly when
  `a^2 + b^2 > c^2`) and the three-site case of Theorem 3.1 are in Tomar,
  "Euclidean prices for tensors and graphs" (Hexagon 2612.00226v1, dated
  2 December 2026, catalogue entry R03), found during the final check
  against the catalogue. That paper gives the threshold but not the value of
  `sup FW_w / W` or the extremal triangle. New here, as far as could be
  checked: the function `G` and the extremal triangle (Theorem 4.1), hence
  the exact Euclidean exponent in every format; finite fields and all large
  `n`; direct sums and border rank; Corollary 1.4 and Proposition 5.1 for
  more than three parties. Only abstracts of C20 and R02 and an automated
  extraction of R03 were available; no priority is claimed.
- The proofs were written and checked by the same author; there was no
  independent review.
