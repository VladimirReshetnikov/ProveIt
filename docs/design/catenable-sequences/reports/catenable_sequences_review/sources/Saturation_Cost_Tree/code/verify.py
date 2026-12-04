"""Independent exact semantic and branching-persistence verification.

Run: python3 code/verify.py (from the package directory).
The oracle explicitly applies each clipping event; it does not compose profiles.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import random
import time

from saturation_tree import Event, Summary, SaturationTree, compose

COUNTS = {"full_run_checks": 0, "range_run_checks": 0,
          "retained_version_checks": 0, "symbolic_interval_checks": 0,
          "associativity_checks": 0, "budget_checks": 0,
          "branching_operations": 0, "split_join_checks": 0}


def oracle(events, x):
    x, total = Q(x), Q(0)
    for e in events:
        z = e.a*x+e.b
        below, above = max(Q(0), e.low-z), max(Q(0), z-e.high)
        x = min(e.high, max(e.low, z))
        total += e.holding*x+e.under*below+e.over*above+e.fixed
    return x, total


def check(tree, events, inputs, deep=False):
    assert len(tree) == len(events)
    assert tree.events() == events
    for x in inputs:
        expected = oracle(events, x)
        assert tree.run(x) == expected, (events, x, tree.run(x), expected)
        assert tree.terminal(x) == expected[0]
        COUNTS["full_run_checks"] += 1
    if deep:
        tree.assert_valid()


def affine_oracle_cells(events):
    """Construct exact affine cells by direct event refinement, without trees.

    Each record is (left,right,state_m,state_b,cost_m,cost_b), with None
    endpoints denoting infinities. This is an intentionally slow oracle.
    """
    cells = [(None, None, Q(1), Q(0), Q(0), Q(0))]
    for e in events:
        updated = []
        for lo, hi, sm, sb, cm, cb in cells:
            zm, zb = e.a*sm, e.a*sb+e.b
            cuts = []
            if zm:
                for threshold in (e.low, e.high):
                    p = (threshold-zb)/zm
                    if (lo is None or lo < p) and (hi is None or p < hi):
                        cuts.append(p)
            edges = [lo] + sorted(set(cuts)) + [hi]
            for a, b in zip(edges, edges[1:]):
                probe = ((a+b)/2 if a is not None and b is not None else
                         b-1 if a is None and b is not None else
                         a+1 if a is not None else Q(0))
                z = zm*probe+zb
                if z < e.low:
                    tm, tb = Q(0), e.low
                    dm, db = -e.under*zm, e.holding*e.low+e.under*(e.low-zb)+e.fixed
                elif z > e.high:
                    tm, tb = Q(0), e.high
                    dm, db = e.over*zm, e.holding*e.high+e.over*(zb-e.high)+e.fixed
                else:
                    tm, tb = zm, zb
                    dm, db = e.holding*zm, e.holding*zb+e.fixed
                updated.append((a,b,tm,tb,cm+dm,cb+db))
        cells = updated
    return cells


def symbolic_check(events):
    tree = SaturationTree.from_events(events)
    cells = affine_oracle_cells(events)
    profile = tree.profile()
    allcuts = {r[0] for r in profile.breakpoints()}
    if tree._root is not None:
        terminal = tree._root.forward
        if terminal.low < terminal.high:
            allcuts.add((terminal.low-terminal.b)/terminal.a)
            allcuts.add((terminal.high-terminal.b)/terminal.a)
    for lo, hi, *_ in cells:
        if lo is not None:
            allcuts.add(lo)
        if hi is not None:
            allcuts.add(hi)
    edges = [None] + sorted(allcuts) + [None]
    for lo, hi in zip(edges, edges[1:]):
        p = ((lo+hi)/2 if lo is not None and hi is not None else
             hi-1 if lo is None and hi is not None else
             lo+1 if lo is not None else Q(0))
        ref = next(c for c in cells if (c[0] is None or c[0] < p)
                   and (c[1] is None or p < c[1]))
        assert profile.line_at(p) == (ref[4],ref[5])
        assert tree.terminal(p) == ref[2]*p+ref[3]
        second = (p+hi)/2 if hi is not None else p+1
        assert tree.terminal(second) == ref[2]*second+ref[3]
        COUNTS["symbolic_interval_checks"] += 1
    check(tree,events,allcuts,deep=True)


def random_event(rng, nonnegative=False):
    low = rng.randint(0 if nonnegative else -5, 4)
    high = low+rng.randint(0,9)
    return Event(a=rng.choice([Q(1,2),Q(1),Q(3,2),Q(2)]),
                 b=Q(rng.randint(-12,12),rng.choice([1,2,3])),
                 low=low, high=high,
                 holding=rng.randint(0 if nonnegative else -3,5),
                 under=rng.randint(0 if nonnegative else -3,5),
                 over=rng.randint(0 if nonnegative else -3,5),
                 fixed=rng.randint(0 if nonnegative else -3,5))


def main():
    start = time.perf_counter()
    rng = random.Random(20261203)
    grid = [Q(i,3) for i in range(-24,37)]
    atoms = [Event(b=-2,high=3,holding=2,under=3,over=1),
             Event(a=Q(1,2),b=2,low=-1,high=4,holding=-1,under=2,over=4),
             Event(a=2,b=-1,low=2,high=2,holding=3,under=1,over=2),
             Event(a=Q(3,2),b=0,low=0,high=5,holding=1,under=-1,over=3)]
    for length in range(4):
        for events in product(atoms,repeat=length):
            symbolic_check(list(events))
            check(SaturationTree.from_events(events),list(events),grid)
    for _ in range(250):
        symbolic_check([random_event(rng) for _ in range(rng.randrange(1,25))])
    # Semantically test associativity, including collapsed terminal maps.
    for _ in range(150):
        a,b,c = [Summary.leaf(random_event(rng)) for _ in range(3)]
        lhs,rhs = compose(compose(a,b),c),compose(a,compose(b,c))
        for x in grid[::5]:
            assert lhs.run(x) == rhs.run(x)
            COUNTS["associativity_checks"] += 1
    # Histories branch from arbitrary retained old versions.
    versions = [(SaturationTree(),[])]
    for step in range(1800):
        old, events = rng.choice(versions)
        op = rng.choice(["replace","insert","delete","reverse","split",
                         "concat","slice","splice","range_reverse"])
        n = len(events)
        lo = rng.randrange(n+1)
        hi = rng.randrange(lo,n+1)
        if op == "replace" and n:
            idx,e = rng.randrange(n),random_event(rng)
            new, seq = old.replace(idx,e),events[:]
            seq[idx] = e
        elif op == "insert":
            e=random_event(rng)
            new,seq=old.insert(lo,e),events[:lo]+[e]+events[lo:]
        elif op == "delete" and n:
            idx=rng.randrange(n)
            new,seq=old.delete(idx),events[:idx]+events[idx+1:]
        elif op == "reverse":
            new,seq=old.reverse(),events[::-1]
        elif op == "split":
            a,b=old.split(lo)
            check(a,events[:lo],[-4,0,7])
            check(b,events[lo:],[-4,0,7])
            new,seq=a.concat(b),events[:]
        elif op == "concat":
            other,ev=rng.choice(versions)
            new,seq=old.concat(other),events+ev
        elif op == "slice":
            new,seq=old.slice(lo,hi),events[lo:hi]
        elif op == "splice":
            other,ev=rng.choice(versions)
            new,seq=old.splice(lo,hi,other),events[:lo]+ev+events[hi:]
        elif op == "range_reverse":
            new,seq=old.reverse_range(lo,hi),events[:lo]+events[lo:hi][::-1]+events[hi:]
        else:
            continue
        if len(seq)>160:
            new,seq=new.slice(0,80),seq[:80]
        check(new,seq,[-12,Q(-1,2),0,Q(5,3),10,30],deep=(step%17==0))
        for _ in range(3):
            a=rng.randrange(len(seq)+1)
            b=rng.randrange(a,len(seq)+1)
            x=Q(rng.randrange(-20,30),3)
            assert new.run(x,a,b)==oracle(seq[a:b],x)
            COUNTS["range_run_checks"]+=1
        stale,stale_events=rng.choice(versions)
        check(stale,stale_events,[-2,3,9])
        COUNTS["retained_version_checks"]+=1
        COUNTS["branching_operations"]+=1
        versions.append((new,seq))
    # Every split boundary on progressively taller ropes, including lazy reversal
    # and concatenation of differently sized pieces.
    for size in (1,2,3,7,16,31,64,127,257):
        events=[Event(b=(i%7)-3,low=-10000,high=10000,
                      holding=(i%5)-2,under=i%3,over=i%4)
                for i in range(size)]
        tree=SaturationTree.from_events(events).reverse()
        rev=events[::-1]
        for boundary in range(size+1):
            left,right=tree.split(boundary)
            restored=left.concat(right)
            rotated=right.concat(left)
            check(restored,rev,[-7,3])
            check(rotated,rev[boundary:]+rev[:boundary],[-7,3])
            if boundary%37==0:
                rotated.assert_valid()
            COUNTS["split_join_checks"]+=1
        doubled=tree.concat(tree)
        check(doubled,rev+rev,[-8,0,11],deep=True)
    # Larger nonconstant cost profiles and exact repeated replay from one root.
    n=255
    events=[Event(b=-1,high=n,holding=1) for _ in range(n+1)]
    base=SaturationTree.from_events(events)
    assert base.profile().node_count==n+1
    assert base.terminal(-100)==base.terminal(10000)==0
    for i in range(24):
        e=Event(a=Q(i+1,7),b=-1,high=n,holding=1)
        new=base.replace(0,e)
        check(new,[e]+events[1:],[0,Q(11,3),100,500],deep=(i==23))
        check(base,events,[0,100,500])
    for _ in range(200):
        events=[random_event(rng,True) for _ in range(rng.randrange(1,45))]
        tree=SaturationTree.from_events(events)
        if rng.choice([False,True]):
            tree,events=tree.reverse(),events[::-1]
        for _ in range(8):
            x=Q(rng.randrange(-20,30),3)
            budget=Q(rng.randrange(0,300),2)
            state,total,index=x,Q(0),None
            for i,e in enumerate(events):
                state,increment=oracle([e],state)
                total+=increment
                if total>budget:
                    index=i
                    break
            assert tree.first_budget_excess(x,budget)==index
            COUNTS["budget_checks"]+=1
    result={"status":"passed","seed":20261203,
            "checks":COUNTS,"retained_versions":len(versions),
            "elapsed_seconds":round(time.perf_counter()-start,4),
            "oracle":"exact Fraction direct simulation and independent cell refinement",
            "scope":"linear-cost implementation, not a formal proof"}
    path=Path(__file__).resolve().parents[1]/"results"/"verification.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
