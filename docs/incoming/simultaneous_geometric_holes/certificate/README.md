# An exact two-generation certificate on the circle

Run `python3 verify.py` from this directory or point Python at the script from elsewhere. It reads the adjacent JSON file and uses Python's standard library. All calculations use integers or rational numbers.

The file lists a subset A of 30 residues modulo 61. The element at position x in the witness array is an exponent j between 0 and 13 such that x plus and minus each of 2^j and 2^(j+1) belongs to A modulo 61. The set was found by swapping residues in a fixed-cardinality search that favored sets with fewer uncovered centers. The verifier checks this particular output by direct substitution at all 61 centers. No optimality claim is made.

## Lifting the witness

Use grid units on the circle of circumference 61. Put an open arc of radius 51/100 around each element of A. The nearest integer residue to an arbitrary real center is at distance at most 1/2. At the exact ratio 1/2 this leaves a margin of 1/100 grid unit for all four hits.

More precisely, on the unit circle let H be the union of the arcs centered at a/61 for a in A, of radius 51/6100. For every real x and every q with |q−1/2| ≤ 10⁻⁷, there is an integer n between 1 and 14 such that

    x + (2^15 / 61) b q^k  (mod 1) belongs to H

for both k = n, n+1 and every real b with ||b|−1| ≤ 10⁻⁷. The coefficients can be chosen independently at the two generations. The same index n in fact works for the entire ratio interval for that center. Take the residue nearest to 61x, read its j, and set n = 14−j. In grid units the two unperturbed steps equal 2^(j+1) and 2^j. The verifier bounds the error over the complete parameter rectangle by evaluating the monotone positive magnitude at its two extreme corners for each k. Negative signs give the same bound. Adding 1/2 for center rounding still leaves every point strictly inside its arc.

Finally A has 13 circular runs of consecutive residues. In grid units a run of length L contributes L+2/100 to the union length. Distinct runs are disjoint, since there is at least one empty grid cell between them. Hence the measure of H is exactly (30+26/100)/61 = 1513/3050, less than 1/2. This finite example covers the displayed parameter ranges and block length. The infinite theorem is proved in the manuscript.
