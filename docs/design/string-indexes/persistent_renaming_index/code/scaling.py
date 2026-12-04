"""Reproducible structural-work experiment, not an elapsed-time benchmark.

Every update starts from the same retained root: repeated branches cannot spend
an amortization credit belonging to an earlier branch.  Run: python3 scaling.py
"""

from __future__ import annotations

import csv
import gc
import json
from pathlib import Path
import random
import statistics

from parametric_windows import Family, L, P, Stats


def experiment(n: int, trials: int = 64) -> dict:
    rng = random.Random(1907+n)
    family = Family(n,seed=20261203)
    data = tuple(L(i%5) if i%8 == 0 else P(i%13) for i in range(n))
    build = Stats()
    root = family.build(data,build)
    updates,allocations,queries,lces,changes = [],[],[],[],[]
    for _ in range(trials):
        position = rng.randrange(1,n-1)
        old = data[position]
        replacement = P((old.value+1)%13)
        if old == replacement:
            replacement = P(14)
        update = Stats()
        child = root.substitute(position,replacement,update)
        updates.append(update.visits); allocations.append(update.nodes)
        changes.append(update.logical_changes)
        left = rng.randrange(n//3+1)
        right = rng.randrange(2*n//3,n+1)
        query = Stats()
        child.fingerprint(left,right,query)
        queries.append(query.visits)
        lce = Stats()
        root.parameterized_lce(0,child,0,stats=lce)
        lces.append(lce.visits)
        assert root.tokens() == data if n <= 256 else root.token(position) == old
        assert child.distinct_parameters(left,right) == len({
            t.value for t in child.window_tokens(left,right) if t.kind == "P"})
    logn = n.bit_length()-1
    return {"n":n,"log2_n":logn,"trials":trials,
            "build_nodes":build.nodes,
            "update_visits_median":int(statistics.median(updates)),
            "update_visits_max":max(updates),
            "update_nodes_median":int(statistics.median(allocations)),
            "update_nodes_max":max(allocations),
            "query_visits_median":int(statistics.median(queries)),
            "query_visits_max":max(queries),
            "lce_visits_median":int(statistics.median(lces)),
            "lce_visits_max":max(lces),
            "changed_records_max":max(changes),
            "max_update_nodes_div_log2n_squared":round(max(allocations)/logn**2,4),
            "max_query_visits_div_log2n_squared":round(max(queries)/logn**2,4)}


if __name__ == "__main__":
    rows = []
    for n in (64,256,1024,4096,16384):
        row = experiment(n)
        rows.append(row)
        print(json.dumps(row),flush=True)
        gc.collect()
    with Path("scaling_results.csv").open("w",newline="") as stream:
        writer = csv.DictWriter(stream,fieldnames=list(rows[0]))
        writer.writeheader(); writer.writerows(rows)
    Path("scaling_results.json").write_text(json.dumps({
        "experiment":"independent branches from a retained root",
        "bases_seed":20261203,
        "units":"actual immutable node allocations and structural node visits",
        "note":"Finite structural-work observations; asymptotic bounds require the proof.",
        "rows":rows},indent=2)+"\n")
