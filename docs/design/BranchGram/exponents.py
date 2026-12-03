from fractions import Fraction as F
b,g,d=F(437,1000),F(63,1000),F(1,20)
assert b+g==F(1,2)
assert (18+b+g)*d < 1
rows={
'query':b*d,
'fork_amortized':1-b*d,
'space':2-(2*b+g)*d,
'matched_space_explicit_checkpoint_query':(b+g/2)*d,
'direct_scan':d,
'full_slab_amortized_fork':1-(2*b+g)*d,
'explicit_full_slab_per_fork_output_lower_bound':1-2*b*d,
'slab_size':18*d,
'path_batch_size':(18+b)*d,
}
for name,value in rows.items():
    print(f'{name}: {float(value):.6f} ({value})')
