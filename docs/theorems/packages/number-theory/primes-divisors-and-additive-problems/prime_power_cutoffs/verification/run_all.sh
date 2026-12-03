#!/bin/bash
# Reproduces every computation of the note and writes c_report.txt and verify_report.txt.
#   ./run_all.sh            about 12 minutes on one core (needs gcc, python3, 2.5 GB of memory)
#   ./run_all.sh --classes  only the class-by-class recomputation of M_q for q <= 47, written to
#                           classes_report.txt (about 25 minutes)
set -e
cd "$(dirname "$0")"
W=$(mktemp -d)
gcc -O2 -o "$W/census" census.c -lm
C="$W/census"
PY="python3 -I"
if [ "$1" = "--classes" ]; then
  { echo "## M_q for fifth powers, class by class with Miller-Rabin (no sieve), q <= 47"
    for q in 2 3 5 7 11 13 17 19 23 29 31 37 41 43 47; do $C classes 5 $q; done
  } 2>&1 | tee classes_report.txt
  rm -rf "$W"; exit 0
fi
{
echo "## 1. validation on the published cases k = 3 and k = 4"
$C sieve 3 41 100000000
for qm in "2 17" "3 109" "5 1621" "7 9371" "11 47737" "13 120401"; do set -- $qm; $C cand 3 $1 $2 | tail -1; done
$C brute 3 2000000 | tail -1
$C sieve 4 23 2000000000
for qm in "2 41" "3 647" "5 20063" "7 92369" "11 1189213" "13 2987429" "17 9951083" "19 19423919" "23 42026629"; do
  set -- $qm; $C cand 4 $1 $2 | tail -1; done
$C brute 4 20000000 | tail -1

echo "## 2. fifth powers: exact maxima M_q of the least primes modulo q^5, q <= 47 (sieve)"
$C sieve 5 47 150000000000 | tee "$W/sieve5.txt"

echo "## 3. fifth powers: exceptions among the multiples of B_q up to M_q, q <= 31"
: > "$W/exc5.txt"
grep -v '^#' "$W/sieve5.txt" | while read q m phi M st; do
  if [ "$q" -le 31 ]; then
    $C cand 5 $q $M > "$W/c5_$q.txt"; tail -1 "$W/c5_$q.txt"
    grep '^E' "$W/c5_$q.txt" | awk -v q=$q '{print q, $2}' >> "$W/exc5.txt"
  fi
done
sort -k2,2n "$W/exc5.txt" > exceptions_k5.txt
echo "# list written: $(wc -l < exceptions_k5.txt) exceptions"

echo "## 4. fifth powers: direct marking of all n <= 10^9 (independent of M_q)"
$C brute 5 1000000000 > "$W/brute5.txt"; tail -1 "$W/brute5.txt"
grep '^E' "$W/brute5.txt" | awk '{print $2}' | sort -n > "$W/b5.lst"
awk '{print $2}' exceptions_k5.txt > "$W/c5.lst"
if cmp -s "$W/b5.lst" "$W/c5.lst"; then echo "# the two lists are identical"; else echo "# LISTS DIFFER"; fi

echo "## 5. fifth powers: multiples of B_q up to the conditional bound, q = 37, 41, 43 (redundant with M_q < B_q)"
for q in 43 41 37; do $C mult 5 $q; done

echo "## 6. large exceptions for k = 6..9 (multiples of B_q up to 4 q^k (k log q)^2; q with at most 3*10^6 candidates)"
for k in 6 7 8 9; do
  for q in 61 59 53 47 43 41 37 31 29 23 19 17; do
    read B NMAX CNT <<< $($PY -c "
import math
k,q=$k,$q
B=1
for r in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61):
    if r<q: B*=r
n=min(int(4*q**k*(k*math.log(q))**2),9*10**18)
print(B,n,n//B)")
    if [ "$CNT" -ge 1 ] && [ "$CNT" -le 3000000 ] && [ "$B" -lt 9000000000000000000 ]; then
      $C search $k $q $NMAX | tail -1; fi
  done
done
echo "## 7. large exceptions for k = 10 (arbitrary precision)"
for q in 67 61 59 53 47 43; do $PY search_big.py 10 $q | tail -1; done

} 2>&1 | tee c_report.txt
$PY verify.py | tee verify_report.txt
rm -rf "$W"
