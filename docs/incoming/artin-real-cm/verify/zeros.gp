\\ Numerical sanity checks (NOT proofs): zeros of sample Artin L-functions of uniform sign.
\\ For each L-function we (1) locate zeros on the critical line by sign changes of the Hardy
\\ Z-function (lfunzeros), and (2) count ALL zeros of the completed function Lambda in the
\\ rectangle -1 <= Re s <= 2, |Im s| <= T by the argument principle (winding number of Lambda
\\ along the boundary).  Agreement of the two counts means: every zero with |Im s| < T is on
\\ the critical line, to the numerical precision used.
default(realprecision, 38);

\\ continuous variation of arg(f) along the segment a -> b, adaptive subdivision
segvar(f, a, b, fa, fb, depth) =
{ my(d = arg(fb/fa), m, fm);
  if (abs(d) < 0.7 || depth > 40, return(d));
  m = (a+b)/2; fm = f(m);
  segvar(f, a, m, fa, fm, depth+1) + segvar(f, m, b, fm, fb, depth+1);
}
pathvar(f, a, b, n) =
{ my(s = 0, p0 = a, f0 = f(a), p1, f1);
  for (i = 1, n, p1 = a + (b-a)*i/n; f1 = f(p1); s += segvar(f, p0, p1, f0, f1, 0); p0 = p1; f0 = f1);
  s;
}
\\ number of zeros minus poles of Lambda inside the rectangle [-1,2] x [-T,T]
winding(L, T) =
{ my(ld = lfuninit(L, [1/2, 3/2, T]), f = (s -> lfunlambda(ld, s)), v);
  v = pathvar(f, 2 - I*T, 2 + I*T, ceil(8*T)) + pathvar(f, 2 + I*T, -1 + I*T, 60)
    + pathvar(f, -1 + I*T, -1 - I*T, ceil(8*T)) + pathvar(f, -1 - I*T, 2 - I*T, 60);
  v / (2*Pi);
}
report(name, L, T) =
{ my(z = lfunzeros(L, T), r = lfunorderzero(L), w = winding(L, T), zz = select(t -> t > 1e-9, z));
  print("== ", name);
  print("   conductor/gamma: ", lfunparams(L));
  print("   order of vanishing at s=1/2: ", r);
  print("   zeros found on the line with 0 < gamma < ", T, ": ", #zz);
  print("   first ordinates: ", strjoin(vector(min(#zz, 6), i, strprintf("%.6f", zz[i])), ", "));
  print("   zeros expected in |Im s| < T if all are on the line: 2*", #zz, " + ", r, " = ", 2*#zz + r);
  print("   argument-principle count of all zeros in the strip:  ", strprintf("%.6f", w), if(abs(w - (2*#zz + r)) < 1e-6, "   -> AGREE", "   -> MISMATCH"));
  print("   functional equation check (lfuncheckfeq, bits):      ", lfuncheckfeq(L));
  [name, #zz, r, w];
}
