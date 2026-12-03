"""Exact arithmetic for the displayed tradeoffs; no external dependencies."""
from fractions import Fraction as F
alpha, eta, beta = F(63,1000), F(437,1000), F(97,100)
assert 1/(1+alpha) < beta < 1
values = {
    'root_space_D_exponent': 1-alpha,
    'root_update_D_exponent': 1-eta,
    'root_query_D_exponent': eta,
    'mask_space_D_exponent': 2-(1+alpha)*beta,
    'mask_update_D_exponent': 2-2*beta,
    'mask_query_D_exponent': beta,
    'mask_vs_literal_masked_saving': alpha*beta,
    'mask_vs_literal_unmasked_saving': (1+alpha)*beta-1,
    'mask_vs_STACS_general_upper_bound_saving': beta*(1+alpha-F(1,3)),
}
assert values['root_space_D_exponent']==F(937,1000)
assert values['root_update_D_exponent']==F(563,1000)
assert values['mask_space_D_exponent']==F(96889,100000)
assert values['mask_update_D_exponent']==F(6,100)
assert values['mask_vs_literal_masked_saving']==F(6111,100000)
assert values['mask_vs_literal_unmasked_saving']==F(3111,100000)
for key,value in values.items():
    print(f'{key}: {value} = {float(value):.9f}')
print('PASS')
