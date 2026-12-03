#!/usr/bin/env python3
"""Export the explicit H_n graph and the signed specialization recipe as JSON.
Vertex IDs are zero-based. The graph itself has no negative interactions or fields;
'field_recipe' describes only the algebraic reduction, not promised physical inputs.
"""
import argparse, json
from verify import make_graph, adjacency

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('n',type=int,help='order of the source permanent (n >= 2)')
a=p.parse_args()
if a.n<2: p.error('n must be >= 2')
fields,edges,ports,wires,external,soft_edges=make_graph(a.n)
N=len(fields)+len(edges)
adj=adjacency(len(fields),edges)
recipe=[]
for i,w in enumerate(fields):
    info={'vertex':i,'r_power':-len(adj[i])}
    if isinstance(w,tuple): info['base_field']={'t_times_X_ij':list(w)}
    else: info['base_field']=w
    recipe.append(info)
for i in range(len(edges)):
    recipe.append({'vertex':len(fields)+i,'field':'-lambda^(-2)'})
print(json.dumps({'source_order':a.n,'vertices':N,'edges':soft_edges,
    'old_vertex_count':len(fields),'subdivision_vertex_count':len(edges),
    'r_definition':'lambda/(lambda+1)','field_recipe':recipe},indent=2))
