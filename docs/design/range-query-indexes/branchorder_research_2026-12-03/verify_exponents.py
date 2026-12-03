"""Independent numerical verification of exponent balance and savings."""
from decimal import Decimal as D, getcontext
import csv
getcontext().prec=45
rows=[]
for k in map(D,['0.625','0.75','0.875','1']):
    g=(k+D('.5')+((k+D('.5'))**2-D('.5')).sqrt())/4
    t=k+1-g
    assert abs(t-(D('.5')+g+1/(16*g)))<D('1e-40')
    sq=k/2+D(13)/16
    assert t<=sq+D('1e-40') and t<=k+D('.5')+D('1e-40')
    if k>D('.625'):assert t<sq and t<k+D('.5')
    rows.append([k,g,k+D('.5'),sq,t])
    print(' '.join(f'{v:.9f}' for v in rows[-1]))
assert abs(rows[-1][-1]-(13-D(7).sqrt())/8)<D('1e-40')
with open('exponents.csv','w',newline='') as f:
    w=csv.writer(f);w.writerow(['patch_exponent','bucket_count_exponent','sequential','square_blocked','rectangular']);w.writerows(rows)
print('PASS: balance, endpoint and strict improvements for displayed cases.')
