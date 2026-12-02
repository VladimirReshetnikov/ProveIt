#!/usr/bin/env python3
"""
search_big.py k q [factor]  -- exceptions among the multiples n of B_q (q not dividing n)
with n <= factor * q^k (k log q)^2 (factor defaults to 4), in arbitrary precision.
Used for k = 10, where n exceeds 64 bits.  Standard library only.
"""
import math
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from verify import is_prime_mr, primorial_below, representation  # noqa: E402

k, q = int(sys.argv[1]), int(sys.argv[2])
factor = float(sys.argv[3]) if len(sys.argv) > 3 else 4.0
b = primorial_below(q)
bound = int(factor * q**k * (k * math.log(q)) ** 2)
count, exc = 0, []
for n in range(b, bound + 1, b):
    if n % q == 0:
        continue
    count += 1
    if representation(n, k, is_prime_mr) is None:
        exc.append(n)
        print("E", n, flush=True)
print("# k=%d q=%d B_q=%d bound=%d candidates=%d exceptions=%d largest=%d"
      % (k, q, b, bound, count, len(exc), exc[-1] if exc else 0))
