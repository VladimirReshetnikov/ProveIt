"""Exhaustive independent checks of the stabilizer formula over F_3 in dim 3."""
from itertools import product
import json

P = 3
N = 3

def mm(a, b):
    return [[sum(x*y for x,y in zip(row,col)) % P for col in zip(*b)] for row in a]

def tr(a):
    return list(map(list, zip(*a)))

def det(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
            -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
            +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])) % P

def fixes(a, vectors):
    return all([sum(x*y for x,y in zip(row,v)) % P for row in a] == v for v in vectors)

e1,e2,e3 = [1,0,0], [0,1,0], [0,0,1]
u,v = [1,1,1], [1,2,0]
cases = [
    ("nondegenerate_all_free", [1,1,1], [], 48),
    ("nondegenerate_nondegenerate_line", [1,1,1], [e1], 8),
    ("nondegenerate_isotropic_line", [1,1,1], [u], 6),
    ("nondegenerate_nondegenerate_plane", [1,1,1], [e1,e2], 2),
    ("nondegenerate_degenerate_plane", [1,1,1], [u,v], 1),
    ("radical_line_fixed_complement", [1,1,0], [e1,e2], 2),
    ("radical_line_fixed_radical_and_line", [1,1,0], [e1,e3], 6),
    ("radical_line_only_radical_fixed", [1,1,0], [e3], 72),
    ("radical_line_only_nondegenerate_line_fixed", [1,1,0], [e1], 12),
    ("radical_line_all_free", [1,1,0], [], 144),
    ("zero_form_fixed_plane", [0,0,0], [e1,e2], 18),
    ("zero_form_fixed_line", [0,0,0], [e1], 432),
    ("zero_form_all_free", [0,0,0], [], 11232),
]

def main():
    counts = [0]*len(cases)
    forms = {tuple(d): [[d[i] if i==j else 0 for j in range(N)] for i in range(N)] for _,d,_,_ in cases}
    checked = 0
    for entries in product(range(P), repeat=N*N):
        a = [list(entries[i*N:(i+1)*N]) for i in range(N)]
        if not det(a):
            continue
        checked += 1
        preserved = {d: mm(mm(tr(a),b),a)==b for d,b in forms.items()}
        for j, (_,d,w,_) in enumerate(cases):
            if preserved[tuple(d)] and fixes(a,w):
                counts[j] += 1
    report = {"field":P,"dimension":N,"invertible_matrices_checked":checked,"cases":[]}
    for (name,diag,w,expected), actual in zip(cases,counts):
        assert actual==expected,(name,actual,expected)
        report["cases"].append({"name":name,"diagonal_form":diag,"fixed_vectors":w,"expected":expected,"actual":actual})
    print(json.dumps(report,indent=2))

if __name__=="__main__":
    main()
