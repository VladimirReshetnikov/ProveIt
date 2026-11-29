'use strict';

// Verify the integral branching identity on small adjacent flags.
// Run with Node.js. All polynomial coefficients and pairings are exact integers.
function indices(n) { return Array.from({length: n}, (_, i) => i); }
function constant(v) { return v ? new Map([[0, BigInt(v)]]) : new Map(); }
function variable(i) { return new Map([[8 ** i, 1n]]); }
function plus(P, Q) {
  const result = new Map(P);
  for (const [k, v] of Q) {
    const value = (result.get(k) || 0n) + v;
    if (value) result.set(k, value); else result.delete(k);
  }
  return result;
}
function scale(P, v) {
  if (!v) return new Map();
  return new Map([...P].map(([k, a]) => [k, a * v]));
}
function times(P, Q) {
  const result = new Map();
  for (const [i, u] of P) for (const [j, v] of Q) {
    const k = i + j, value = (result.get(k) || 0n) + u * v;
    if (value) result.set(k, value); else result.delete(k);
  }
  return result;
}
function determinant(A) {
  if (!A.length) return constant(1);
  let answer = constant(0);
  for (let j = 0; j < A.length; j++) {
    const cut = A.slice(1).map(row => row.filter((_, k) => k !== j));
    answer = plus(answer, scale(times(A[0][j], determinant(cut)), (-1n) ** BigInt(j)));
  }
  return answer;
}
function minor(A, rows) {
  return determinant(rows.map(i => indices(rows.length).map(j => A[i][j])));
}
function factorial(k) { return k < 2 ? 1n : BigInt(k) * factorial(k-1); }
function fock(A, B) {
  let total = 0n;
  for (let [code, v] of A) {
    let term = v * (B.get(code) || 0n);
    while (code) { term *= factorial(code % 8); code = Math.floor(code / 8); }
    total += term;
  }
  return total;
}
function branchingChecks() {
  const stats = {count:0, negativeSign:0, zeroTarget:0, nonzeroTarget:0,
                 forcedSingularPivot:0, sharpExample:0};
  for (let n = 1; n <= 4; n++) for (let q = 0; q <= n+1; q++) {
    const p = Math.min(Math.max(0,q-1),n-1), m = n-p;
    const original = indices(n).map(i => indices(n).map(j =>
      BigInt(4 * Number(i === j) + ((7*i + 3*j + i*j) % 5) - 2)));
    for (let mask = 0; mask < 4 ** (n-1); mask++) {
      const columns = [];
      let valid = true;
      for (let h = 1; h < n; h++) {
        const bits = (mask >> (2*(h-1))) & 3;
        if (h < q && (bits & 1)) valid = false;
        if (bits & 1) columns.push([h,false]);
        if (bits & 2) columns.push([h,true]);
      }
      if (!valid || columns.length > 3) continue;
      const order = [...indices(p).map(i => i+1),0,...indices(m-1).map(i => p+i+1)];
      const Y = indices(m).map(i => indices(m).map(j => variable(i+m*j)));
      let P = constant(1), highest = constant(1);
      for (const [h,shifted] of columns) if (h > p) {
        const k = h-p;
        P = times(P, minor(Y, indices(k).map(i => i + Number(shifted))));
        highest = times(highest, minor(Y,indices(k)));
      }
      const hook = fock(highest,highest);
      const sign = (-1n) ** BigInt(p*columns.filter(([h,s]) => h>p && !s).length);
      const frame = indices(n).map(i => indices(n).map(j => {
        if (j < p) return constant(i === order[j] ? 1 : 0);
        const position = order.indexOf(i);
        return position < p ? constant(0) : Y[position-p][j-p];
      }));
      for (let variant = 0; variant < 3; variant++) {
        const X = original.map(row => row.slice());
        if (variant === 1 && p) X[1].fill(0n);
        if (variant === 2 && p) for (let i = 0; i < p; i++) X[order[i]][0] = 0n;
        const Xpoly = X.map(row => row.map(constant));
        let target = 1n, kernel = constant(1);
        for (const [h,shifted] of columns) {
          target *= (minor(Xpoly,indices(h).map(i => i+Number(shifted))).get(0) || 0n);
          const product = indices(h).map(i => indices(h).map(j =>
            frame.reduce((sum,row,k) => plus(sum,scale(row[i],X[k][j])),constant(0))));
          kernel = times(kernel,determinant(product));
        }
        if (fock(P,kernel) !== sign*hook*target)
          throw Error('Contraction failed for ' + [n,q,mask,variant].join(', '));
        stats.count++;
        if (sign<0n) stats.negativeSign++;
        if (target) stats.nonzeroTarget++; else stats.zeroTarget++;
        if (variant === 2 && p) stats.forcedSingularPivot++;
        if (n===3 && q===2 && columns.length===2 && columns.every(([h])=>h===2) && hook===2n)
          stats.sharpExample++;
      }
    }
  }
  return stats;
}
// Base-8 monomials are safe here. Every variable exponent is at most three.
// The largest possible digit index is 15, so every key is an exact JS integer.
console.log(JSON.stringify(branchingChecks(),null,2));
