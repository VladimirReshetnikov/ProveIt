# Imaginary quadratic fields whose class group has exponent dividing 4, among the candidates of cand.c.
import sys, cypari2
pari = cypari2.Pari()
rows=[]
for line in open(sys.argv[1]):
    x=int(line); D=-x
    if not pari.isfundamental(D): continue
    cyc=[int(c) for c in pari.quadclassunit(D)[1]]
    e=max(cyc) if cyc else 1
    if 4 % e == 0: rows.append((x,e,cyc))
from collections import Counter
cnt=Counter(e for _,e,_ in rows)
print("# fields with class-group exponent 1,2,4 found:",cnt[1],cnt[2],cnt[4]," total",len(rows))
print("# largest |D| by exponent:",{e:max(x for x,ee,_ in rows if ee==e) for e in cnt})
for x,e,cyc in rows: print(-x,e,cyc)
