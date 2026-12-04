#!/usr/bin/env python3
"""Deterministic integration verification for SeamDeque.

Run ``python verify.py --output ../results/verification.json`` from code/.
No third-party dependencies are required.  Assertions compare public behavior
with ordinary lists and check the mathematical seam identities independently.
Operation counters check reduction-level ancestor-call budgets; they are not
timing benchmarks or a substitute for the asymptotic proofs in the paper.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import random
import time
from typing import Any, Callable

import finger_tree as ft
from seam_deque import Arena, Piece, SeamDeque


CHECKS: Counter[str] = Counter()


def check(condition: bool, label: str) -> None:
    CHECKS[label] += 1
    if not condition:
        raise AssertionError(label)


def piece_list(q: SeamDeque) -> list[Piece]:
    return list(ft.iter_items(q._tree))


def shape(q: SeamDeque) -> list[tuple[Any, Any, int]]:
    return [(p.anchor, p.tail, p.sign) for p in piece_list(q)]


def same_shape(a: SeamDeque, b: SeamDeque) -> bool:
    aa, bb = shape(a), shape(b)
    return len(aa) == len(bb) and all(
        x[0] is y[0] and x[1] is y[1] and x[2] == y[2]
        for x, y in zip(aa, bb)
    )


def validate(q: SeamDeque, expected: list[Any], *, ancestors: bool = True) -> None:
    q.validate(ancestors=ancestors)
    check(len(q) == len(expected), "logical_length")
    check(list(q) == expected, "list_oracle")
    pieces = piece_list(q)
    charges = sum(int(a.sign == 1) + int(b.sign == -1)
                  for a, b in zip(pieces, pieces[1:]))
    check(q.kappa == charges, "seam_charge_identity")
    check(q.pieces <= q.kappa + 2, "piece_bound")
    check(q.pieces <= len(q), "nonempty_pieces")
    if expected:
        check(q.front() == expected[0], "front_oracle")
        check(q.back() == expected[-1], "back_oracle")


def from_pieces(pieces: list[Piece], arena: Arena) -> SeamDeque:
    tree = ft.empty()
    for piece in pieces:
        tree = ft.append(tree, piece)
    return SeamDeque(tree, arena)


def split_charge(q: SeamDeque, cut: int) -> int:
    """Charge of an existing seam at cut; zero inside a piece or at an end."""
    pieces = piece_list(q)
    end = 0
    for a, b in zip(pieces, pieces[1:]):
        end += a.weight
        if end == cut:
            return int(a.sign == 1) + int(b.sign == -1)
    return 0


def concat_defect(a: SeamDeque, b: SeamDeque) -> int:
    if not a.pieces or not b.pieces:
        return 0
    pa, pb = ft.back(a._tree), ft.front(b._tree)
    fused = int(pa.fuse(pb) is not None)
    return int(pa.sign == 1) + int(pb.sign == -1) - fused


def expect_index_error(action: Callable[[], Any]) -> None:
    try:
        action()
    except IndexError:
        CHECKS["invalid_index_rejected"] += 1
    else:
        raise AssertionError("IndexError not raised")


def exhaustive_interval_algebra() -> dict[str, int]:
    """All sign words through length five, with every possible rank cut."""
    cases = 0
    cuts = 0
    for count in range(1, 6):
        for signs in product((-1, 1), repeat=count):
            arena = Arena()
            pieces = []
            expected: list[int] = []
            for i, sign in enumerate(signs):
                piece = arena.import_path([10*i, 10*i+1, 10*i+2], indexed=False)
                assert piece is not None
                if sign == -1:
                    piece = piece.reversed()
                pieces.append(piece)
                expected.extend(list(piece))
            q = from_pieces(pieces, arena)
            validate(q, expected)
            for cut in range(len(q)+1):
                a, b = q.split_at(cut)
                validate(a, expected[:cut])
                validate(b, expected[cut:])
                check(a.kappa+b.kappa == q.kappa-split_charge(q, cut),
                      "split_exact_conservation")
                combined = a.concat(b)
                validate(combined, expected)
                check(same_shape(q, combined), "split_rejoin_normal_form")
                check(combined.kappa == a.kappa+b.kappa+concat_defect(a,b),
                      "concat_exact_defect")
                reversed_q = b.reverse().concat(a.reverse())
                validate(reversed_q, list(reversed(expected)))
                check(same_shape(reversed_q, q.reverse()), "reverse_split_rejoin")
                check(reversed_q.kappa == q.kappa, "reverse_kappa")
                cuts += 1
            for i in range(len(q)):
                check(q[i] == expected[i], "exhaustive_rank_lookup")
            # Every slice of these small, deliberately nonfusible paths.
            for lo in range(len(q)+1):
                for hi in range(lo, len(q)+1):
                    sliced = q.slice(lo, hi)
                    validate(sliced, expected[lo:hi], ancestors=False)
                    check(sliced.kappa <= q.kappa, "slice_nonincrease")
            cases += 1
    return {"sign_words": cases, "all_rank_cuts": cuts}


def singleton_and_fusion_cases() -> dict[str, int]:
    arena = Arena()
    full = SeamDeque.from_values(range(20), indexed=False, arena=arena)
    # Fusing across one seam must reconstruct the exact original interval.
    for reverse in (False, True):
        q = full.reverse() if reverse else full
        values = list(q)
        for cut in range(1,len(q)):
            a,b = q.split_at(cut)
            check(ft.back(a._tree).fuse(ft.front(b._tree)) is not None,
                  "same_path_fragments_fuse")
            merged = a.concat(b)
            check(merged.pieces == 1, "one_local_fusion")
            check(same_shape(merged,q), "fused_endpoints_restored")
            validate(merged, values)
    # Singletons retain their signs, including after reversal and slicing.
    for sign in (-1,1):
        q = SeamDeque.empty(arena)
        q = q.push_left(7) if sign == -1 else q.push_right(7)
        check(q.describe_pieces() == [(sign,1)], "singleton_sign_retained")
        check(q.reverse().describe_pieces() == [(-sign,1)], "singleton_sign_reversed")
        check(q.slice(0,1).describe_pieces() == [(sign,1)], "singleton_slice_sign")
        check(q.kappa == 0, "singleton_zero_kappa")
    # Depth and payload equality do not imply shared ancestry.
    x = SeamDeque.from_values([1,2,3], indexed=False, arena=arena)
    y = SeamDeque.from_values([1,2,3], indexed=False, arena=arena)
    combined = x.concat(y)
    check(combined.pieces == 2, "different_branches_do_not_fuse")
    validate(combined,[1,2,3,1,2,3])
    # No cascading repair: retain unrelated neighbors on both sides.
    left,right = full.split_at(9)
    before = SeamDeque.from_values([-2,-1],arena=arena)
    after = SeamDeque.from_values([20,21],arena=arena)
    a,b = before.concat(left), right.concat(after)
    merged = a.concat(b)
    check(merged.pieces == a.pieces+b.pieces-1, "noncascading_fusion_count")
    validate(merged,[-2,-1]+list(range(20))+[20,21])
    return {"fusion_cuts_both_orientations":38}


def independent_arenas_and_opaque_values() -> dict[str,int]:
    arenas = [Arena() for _ in range(4)]
    versions = [SeamDeque.from_values(range(i*10,i*10+6),arena=a)
                for i,a in enumerate(arenas)]
    q = versions[0].reverse().concat(versions[1])
    q = q.concat(versions[2].reverse()).concat(versions[3])
    expected = list(reversed(range(6)))+list(range(10,16))+list(reversed(range(20,26)))+list(range(30,36))
    validate(q,expected)
    for cut in range(len(q)+1):
        a,b = q.split_at(cut)
        validate(a,expected[:cut])
        validate(b,expected[cut:])
        check(same_shape(a.concat(b),q), "cross_arena_split_rejoin")
    # Exercise extension through arenas inherited from both concatenands.
    changed = q.push_left(-1).push_right(99)
    validate(changed,[-1]+expected+[99])
    for i,old in enumerate(versions):
        validate(old,list(range(i*10,i*10+6)))

    class Opaque:
        def __eq__(self, other: Any) -> bool:
            raise AssertionError("payload equality must not be called")

    payloads = [Opaque() for _ in range(8)]
    a = SeamDeque.from_values(payloads[:4])
    b = SeamDeque.from_values(payloads[4:])
    combined = a.concat(b)
    c,d = combined.split_at(3)
    result = d.reverse().concat(c.reverse()).reverse()
    result.validate()
    check(all(x is y for x,y in zip(result,payloads)) and len(result)==len(payloads),
          "opaque_payload_identity")
    check(result.pieces == combined.pieces, "opaque_values_no_semantic_fusion")
    return {"independent_arenas":4,"opaque_payloads":8}


def endpoint_only_branching(rng: random.Random, steps: int=3500) -> dict[str,int]:
    history: list[tuple[SeamDeque,list[int]]] = [(SeamDeque.empty(),[])]
    maximum_length=0
    for step in range(steps):
        old,values = history[rng.randrange(len(history))]
        op = rng.randrange(7)
        if op==0:
            new=old.push_left(step); expected=[step]+values
        elif op==1:
            new=old.push_right(step); expected=values+[step]
        elif op==2 and values:
            value,new=old.pop_left(); expected=values[1:]
            check(value==values[0],"endpoint_branch_pop_left")
        elif op==3 and values:
            new,value=old.pop_right(); expected=values[:-1]
            check(value==values[-1],"endpoint_branch_pop_right")
        elif op==4:
            new=old.reverse(); expected=values[::-1]
        elif op==5:
            lo=rng.randrange(len(values)+1); hi=rng.randrange(lo,len(values)+1)
            new=old.slice(lo,hi); expected=values[lo:hi]
        else:
            # Favor some long lineages while continuing to branch from old roots.
            new=old
            expected=list(values)
            for extra in range(8):
                new=new.push_right(step*10+extra); expected.append(step*10+extra)
        validate(new,expected)
        check(new.kappa==0 and new.pieces<=2,"endpoint_only_two_piece_invariant")
        validate(old,values,ancestors=False)
        history.append((new,expected))
        maximum_length=max(maximum_length,len(new))
    # Recheck roots in reverse order after all arena branches have been appended.
    for old,values in reversed(history[::19]):
        validate(old,values)
    return {"branching_operations":steps,"retained_versions":len(history),"maximum_length":maximum_length}


def random_persistent_operations(rng:random.Random,steps:int) -> dict[str,int]:
    pool: list[tuple[SeamDeque,list[int]]] = [(SeamDeque.empty(),[])]
    operation_counts:Counter[str]=Counter()
    maximum_pieces=0
    for step in range(steps):
        old,values=pool[rng.randrange(len(pool))]
        op=rng.randrange(11)
        if op==0:
            new=old.push_left(step); expected=[step]+values; label="push_left"
            check(new.kappa==old.kappa,"random_push_preserves_kappa")
        elif op==1:
            new=old.push_right(step); expected=values+[step]; label="push_right"
            check(new.kappa==old.kappa,"random_push_preserves_kappa")
        elif op==2 and values:
            value,new=old.pop_left(); expected=values[1:]; label="pop_left"
            check(value==values[0],"random_pop_left_value")
            check(new.kappa<=old.kappa,"random_pop_nonincrease")
        elif op==3 and values:
            new,value=old.pop_right(); expected=values[:-1]; label="pop_right"
            check(value==values[-1],"random_pop_right_value")
            check(new.kappa<=old.kappa,"random_pop_nonincrease")
        elif op==4:
            new=old.reverse(); expected=values[::-1]; label="reverse"
            check(new.kappa==old.kappa,"random_reverse_preserves_kappa")
        elif op==5:
            lo=rng.randrange(len(values)+1); hi=rng.randrange(lo,len(values)+1)
            new=old.slice(lo,hi); expected=values[lo:hi]; label="slice"
            check(new.kappa<=old.kappa,"random_slice_nonincrease")
        elif op==6:
            other,more=pool[rng.randrange(len(pool))]
            if len(values)+len(more)>240:
                other=SeamDeque.from_values([step]); more=[step]
            new=old.concat(other); expected=values+more; label="concat"
            check(new.kappa==old.kappa+other.kappa+concat_defect(old,other),
                  "random_concat_exact_defect")
            validate(other,more,ancestors=False)
        elif op==7:
            cut=rng.randrange(len(values)+1)
            left,right=old.split_at(cut)
            check(left.kappa+right.kappa==old.kappa-split_charge(old,cut),
                  "random_split_exact_conservation")
            new=right.concat(left); expected=values[cut:]+values[:cut]; label="split_rotate"
            check(new.kappa<=old.kappa+2,"rotation_seam_budget")
        elif op==8 and values:
            index=rng.randrange(len(values)); new=old.set(index,-step)
            expected=values[:]; expected[index]=-step; label="set"
        elif op==9 and values:
            index=rng.randrange(len(values)); new=old.delete(index)
            expected=values[:index]+values[index+1:]; label="delete"
        else:
            index=rng.randrange(len(values)+1); new=old.insert(index,-step)
            expected=values[:index]+[-step]+values[index:]; label="insert"
        validate(new,expected)
        validate(old,values,ancestors=False)
        if expected:
            for index in {0,len(expected)//2,len(expected)-1,rng.randrange(len(expected))}:
                check(new[index]==expected[index],"random_rank_lookup")
        pool.append((new,expected))
        if len(pool)>400:
            # Keep a distributed collection of old roots, not merely newest roots.
            del pool[1+rng.randrange(len(pool)-2)]
        operation_counts[label]+=1
        maximum_pieces=max(maximum_pieces,new.pieces)
    for old,values in pool:
        validate(old,values)
    return {"operations":steps,"maximum_pieces":maximum_pieces,
            **dict(sorted(operation_counts.items()))}


def nonduplicating_cut_permute(rng:random.Random,steps:int=450) -> dict[str,int]:
    q=SeamDeque.from_values(range(160),indexed=False)
    values=list(range(160))
    for step in range(steps):
        cuts=sorted(rng.sample(range(len(values)+1),3))
        previous=q.kappa
        fragments=[]
        lists=[]
        boundaries=[0]+cuts+[len(values)]
        rest=q
        offset=0
        for end in boundaries[1:]:
            part,rest=rest.split_at(end-offset)
            if len(part):
                fragments.append(part); lists.append(values[offset:end])
            offset=end
        check(sum(p.kappa for p in fragments)<=previous,"partition_total_seam_conservation")
        order=list(range(len(fragments))); rng.shuffle(order)
        assembled=SeamDeque.empty()
        expected=[]
        for i in order:
            part=fragments[i]; segment=lists[i]
            if rng.randrange(2):
                part=part.reverse(); segment=segment[::-1]
            assembled=assembled.concat(part); expected.extend(segment)
        p=len(fragments)
        check(assembled.kappa<=previous+min(2*(p-1),p+1),"cut_permute_seam_budget")
        check(assembled.pieces<=q.pieces+p-1,"cut_permute_piece_budget")
        check(assembled.kappa<=5*(step+1),"repeated_four_fragment_budget")
        validate(assembled,expected)
        q,values=assembled,expected
    return {"cut_permute_operations":steps,"final_pieces":q.pieces}


def sharp_splice_budgets() -> dict[str,int]:
    """Witness sharpness of min(2(p-1),p+1), and the fixed-end bound p-1."""

    def partition(q:SeamDeque,cuts:list[int]) -> list[SeamDeque]:
        result=[]
        rest=q
        previous=0
        for cut in cuts:
            part,rest=rest.split_at(cut-previous)
            result.append(part)
            previous=cut
        result.append(rest)
        return result

    def assemble(parts:list[SeamDeque]) -> SeamDeque:
        q=SeamDeque.empty()
        for part in parts:
            q=q.concat(part)
        return q

    for p in range(2,11):
        q=SeamDeque.empty()
        for value in range(1,p+1):
            q=q.push_left(value)
        q=q.push_right(p+1)
        check(q.pieces==2 and q.kappa==0,"sharp_source_two_arms")
        if p==2:
            left,right=q.split_at(p)
            parts=[right,left]
        else:
            fragments=partition(q,list(range(1,p)))
            parts=[fragments[0].reverse(),fragments[-1].reverse(),
                   *reversed(fragments[1:-1])]
        expected=[x for part in parts for x in part]
        out=assemble(parts)
        validate(out,expected)
        check(out.kappa-q.kappa==min(2*(p-1),p+1),"general_reassembly_bound_sharp")
        check(ft.front(out._tree).sign==1 and ft.back(out._tree).sign==-1,
              "sharp_reassembly_no_exposed_growable_arms")
        if p>=3:
            check(out.pieces==q.pieces+p-1,"sharp_reassembly_piece_bound")

    # Fixed first and last fragments preserve both exposed orientation flags.
    q=SeamDeque.empty()
    for value in range(1,9):
        q=q.push_left(value)
    q=q.push_right(9)
    fragments=partition(q,[2,4,6])
    for reverse_b,reverse_c in product((False,True),repeat=2):
        a,b,c,d=fragments
        if reverse_b:
            b=b.reverse()
        if reverse_c:
            c=c.reverse()
        parts=[a,c,b,d]
        out=assemble(parts)
        validate(out,[x for part in parts for x in part])
        check(out.kappa<=q.kappa+3,"fixed_end_move_three_seam_budget")
        if not reverse_b and not reverse_c:
            check(out.kappa==q.kappa+3,"fixed_end_move_bound_sharp")

    # Endpoint operations can restore exposed arms without reducing kappa.
    # Thus +5 can occur at EVERY general four-fragment edit, not only the first.
    general=SeamDeque.empty()
    fixed=SeamDeque.empty()
    repeats=30
    for step in range(repeats):
        for extra in range(4):
            general=general.push_left(100*step+extra)
            fixed=fixed.push_left(100*step+extra)
        general=general.push_right(100*step+99)
        fixed=fixed.push_right(100*step+99)
        check(general.kappa==5*step,"general_endpoint_work_preserves_budget")
        check(fixed.kappa==3*step,"fixed_endpoint_work_preserves_budget")
        a,b,c,d=partition(general,[1,2,3])
        parts=[a.reverse(),d.reverse(),c,b]
        general=assemble(parts)
        validate(general,[x for part in parts for x in part])
        check(general.kappa==5*(step+1),"repeated_general_bound_sharp")
        a,b,c,d=partition(fixed,[1,2,3])
        parts=[a,c,b,d]
        fixed=assemble(parts)
        validate(fixed,[x for part in parts for x in part])
        check(fixed.kappa==3*(step+1),"repeated_fixed_end_bound_sharp")
    return {"fragment_counts_checked":9,"fixed_end_orientation_cases":4,
            "repeated_sharp_edits_each_family":repeats,
            "general_final_kappa":general.kappa,"fixed_end_final_kappa":fixed.kappa}


def self_concat_occurrences() -> dict[str,int]:
    a=SeamDeque.empty().push_right("a")
    b=SeamDeque.empty().push_left("b")
    q=a.concat(b)
    check(q.kappa==2 and q.pieces==2,"selfconcat_base")
    retained=[q]
    for power in range(1,21):
        old=q
        q=q.concat(q)
        check(len(q)==2**(power+1),"selfconcat_logical_length")
        check(q.pieces==2**(power+1),"selfconcat_logical_piece_occurrences")
        check(q.kappa==2**(power+1),"selfconcat_doubles_seam_potential")
        for index in (0,1,len(q)//2-1,len(q)//2,len(q)-2,len(q)-1):
            check(q[index]==("a" if index%2==0 else "b"),"selfconcat_rank_lookup")
        check(old.pieces==2**power,"selfconcat_old_root_unchanged")
        retained.append(q)
    # Avoid enumerating exponential-size content; sample old roots by rank.
    for old in retained:
        check(old[0]=="a" and old[len(old)-1]=="b","selfconcat_retained_versions")
    return {"doublings":20,"logical_pieces":q.pieces,"distinct_payload_vertices":2}


def boundary_splice_cases() -> dict[str,int]:
    """Moving/reversing a range retains the tighter bound even at an end."""
    base=SeamDeque.empty()
    for value in range(4):
        base=base.push_left(value)
    for value in range(4,7):
        base=base.push_right(value)
    left,right=base.split_at(4)
    arena=Arena()
    atoms=[]
    for values,sign in [([0,1],1),([2],-1),([3,4],-1),([5,6],1)]:
        piece=arena.import_path(values,indexed=False)
        assert piece is not None
        atoms.append(piece if sign==1 else piece.reversed())
    roots=[base,base.reverse(),right.concat(left),from_pieces(atoms,arena)]
    moves=0; reversals=0
    for q in roots:
        values=list(q)
        for i in range(len(q)+1):
            for j in range(i,len(q)+1):
                a,rest=q.split_at(i)
                b,c=rest.split_at(j-i)
                reversed_range=a.concat(b.reverse()).concat(c)
                validate(reversed_range,values[:i]+values[i:j][::-1]+values[j:])
                check(reversed_range.kappa<=q.kappa+2,"subrange_reverse_all_boundaries")
                reversals+=1
                for k in range(j,len(q)+1):
                    a,rest=q.split_at(i)
                    b,rest=rest.split_at(j-i)
                    c,d=rest.split_at(k-j)
                    for rb,rc in product((False,True),repeat=2):
                        bb=b.reverse() if rb else b
                        cc=c.reverse() if rc else c
                        moved=a.concat(cc).concat(bb).concat(d)
                        expected=(values[:i]+(values[j:k][::-1] if rc else values[j:k])
                                  +(values[i:j][::-1] if rb else values[i:j])+values[k:])
                        validate(moved,expected)
                        check(moved.kappa<=q.kappa+3,"block_move_all_boundaries")
                        moves+=1
    return {"roots":len(roots),"moves_with_empty_boundary_cases":moves,
            "subrange_reversals":reversals}


def myers_against_naive(rng:random.Random) -> dict[str,int]:
    arena=Arena(); nodes=[arena.root]
    for i in range(5000):
        if i<1800 or rng.randrange(4)==0:
            parent=nodes[-1]
        else:
            parent=nodes[rng.randrange(len(nodes))]
        nodes.append(arena.add_leaf(parent,i))
    queries=0; maximum_steps=0
    for _ in range(14000):
        node=nodes[rng.randrange(len(nodes))]
        depth=rng.randrange(node.depth+1)
        expected=node
        while expected.depth>depth:
            assert expected.parent is not None
            expected=expected.parent
        arena.stats.reset_work()
        answer=arena.ancestor(node,depth)
        check(answer is expected,"myers_matches_naive_parent_walk")
        check(arena.stats.ancestor_queries==1,"ancestor_call_counter_exact")
        maximum_steps=max(maximum_steps,arena.stats.ancestor_steps)
        queries+=1
    check(arena.stats.published==5000,"one_node_per_add_leaf")
    # Invalid source arena and impossible depths are rejected.
    for node,depth in [(Arena().root,0),(nodes[-1],-1),(nodes[-1],nodes[-1].depth+1)]:
        try:
            arena.ancestor(node,depth)
        except ValueError:
            CHECKS["invalid_ancestor_rejected"]+=1
        else:
            raise AssertionError("invalid ancestor query accepted")
    return {"vertices":5000,"naive_comparison_queries":queries,"maximum_observed_link_steps":maximum_steps}


def ancestor_call_budgets() -> dict[str,int]:
    arena=Arena()
    q=SeamDeque.from_values(range(60),indexed=False,arena=arena)
    case_count=0

    def calls(action:Callable[[],Any],expected:int,label:str) -> Any:
        nonlocal case_count
        arena.stats.reset_work()
        value=action()
        check(arena.stats.ancestor_queries==expected,label)
        case_count+=1
        return value

    for oriented in (q,q.reverse()):
        calls(oriented.front,0,"peek_zero_ancestor_calls")
        calls(oriented.back,0,"peek_zero_ancestor_calls")
        calls(lambda:oriented[0],0,"endpoint_index_zero_ancestor_calls")
        calls(lambda:oriented[len(oriented)-1],0,"endpoint_index_zero_ancestor_calls")
        calls(lambda:oriented[17],1,"interior_index_one_ancestor_call")
        calls(lambda:oriented.split_at(0),0,"endpoint_split_zero_ancestor_calls")
        calls(lambda:oriented.split_at(len(oriented)),0,"endpoint_split_zero_ancestor_calls")
        calls(lambda:oriented.split_at(17),1,"interior_split_one_ancestor_call")
        calls(lambda:oriented.slice(9,44),2,"interior_slice_two_ancestor_calls")
        calls(lambda:oriented.push_left(-1),0,"push_zero_ancestor_calls")
        calls(lambda:oriented.push_right(61),0,"push_zero_ancestor_calls")
        calls(oriented.reverse,0,"reverse_zero_ancestor_calls")
    calls(q.pop_left,1,"shallow_pop_one_ancestor_call")
    calls(q.pop_right,0,"deep_pop_zero_ancestor_calls")
    calls(q.reverse().pop_left,0,"deep_pop_zero_ancestor_calls")
    calls(q.reverse().pop_right,1,"shallow_pop_one_ancestor_call")
    a,b=q.split_at(27)
    calls(lambda:a.concat(b),0,"fusing_concat_zero_ancestor_calls")
    separate=SeamDeque.from_values(range(6),indexed=False,arena=arena)
    combined=q.concat(separate)
    calls(lambda:q.concat(separate),0,"nonfusing_concat_zero_ancestor_calls")
    calls(lambda:combined.split_at(len(q)),0,"existing_seam_split_zero_ancestor_calls")
    for empty in (SeamDeque.empty(arena),):
        calls(lambda:q.concat(empty),0,"empty_concat_zero_ancestor_calls")
        calls(lambda:empty.concat(q),0,"empty_concat_zero_ancestor_calls")
    return {"budget_cases":case_count}


def indexed_bulk_paths(rng:random.Random) -> dict[str,int]:
    arena=Arena()
    q=SeamDeque.from_values(range(8192),indexed=True,arena=arena)
    check(q.pieces==1,"indexed_import_single_piece")
    retained=q
    for _ in range(1500):
        index=rng.randrange(1,len(q)-1)
        arena.stats.reset_work()
        check(q[index]==index,"indexed_rank_oracle")
        check(arena.stats.ancestor_queries==1 and arena.stats.indexed_hits==1
              and arena.stats.ancestor_steps==0,"indexed_rank_direct_lookup")
    for _ in range(160):
        cut=rng.randrange(1,len(q)-1)
        arena.stats.reset_work()
        a,b=q.split_at(cut)
        check(arena.stats.ancestor_queries==1 and arena.stats.indexed_hits==1
              and arena.stats.ancestor_steps==0,"indexed_split_direct_lookup")
        check(same_shape(a.concat(b),q),"indexed_split_rejoin")
    # Extension from an imported tail, and extension from an interior old slice.
    extended=q
    for value in range(8192,8240):
        extended=extended.push_right(value)
    branch=q.slice(0,4000).push_right(-1).push_right(-2)
    for index in (1,213,2048,3998):
        arena.stats.reset_work()
        check(branch[index]==index,"indexed_old_prefix_branch_lookup")
        check(arena.stats.indexed_hits==1,"indexed_prefix_after_branch")
    check(list(branch)[-2:]==[-1,-2],"indexed_branch_suffix")
    check(extended[8100]==8100 and extended[8239]==8239,"indexed_extension_lookup")
    check(len(retained)==8192 and retained[8191]==8191,"indexed_old_import_unchanged")
    validate(q,list(range(8192)),ancestors=False)
    return {"imported_values":8192,"direct_index_queries":1500,"direct_split_queries":160}


def edge_contracts() -> dict[str,int]:
    empty=SeamDeque.empty()
    q=SeamDeque.from_values([0,1,2])
    for action in (empty.front,empty.back,empty.pop_left,empty.pop_right,
                   lambda:q[-1],lambda:q[3],lambda:q.split_at(-1),
                   lambda:q.split_at(4),lambda:q.slice(2,1),
                   lambda:q.slice(-1,2),lambda:q.set(3,7),lambda:q.delete(-1)):
        expect_index_error(action)
    check(empty.concat(q) is q and q.concat(empty) is q,"empty_concat_identity")
    validate(q.reverse().reverse(),[0,1,2])
    return {"invalid_operations":12}


def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--seed",type=int,default=20261203)
    parser.add_argument("--random-operations",type=int,default=9000)
    args=parser.parse_args()
    rng=random.Random(args.seed)
    start=time.perf_counter()
    sections:dict[str,dict[str,int]]={}
    sections["exhaustive_interval_algebra"]=exhaustive_interval_algebra()
    sections["singleton_and_fusion_cases"]=singleton_and_fusion_cases()
    sections["independent_arenas_and_opaque_values"]=independent_arenas_and_opaque_values()
    sections["endpoint_only_branching"]=endpoint_only_branching(rng)
    sections["random_persistent_operations"]=random_persistent_operations(rng,args.random_operations)
    sections["nonduplicating_cut_permute"]=nonduplicating_cut_permute(rng)
    sections["sharp_splice_budgets"]=sharp_splice_budgets()
    sections["boundary_splice_cases"]=boundary_splice_cases()
    sections["self_concat_occurrences"]=self_concat_occurrences()
    sections["myers_against_naive"]=myers_against_naive(rng)
    sections["ancestor_call_budgets"]=ancestor_call_budgets()
    sections["indexed_bulk_paths"]=indexed_bulk_paths(rng)
    sections["edge_contracts"]=edge_contracts()
    result={"status":"passed","seed":args.seed,"elapsed_seconds":round(time.perf_counter()-start,3),
            "assertions":sum(CHECKS.values()),"check_counts":dict(sorted(CHECKS.items())),
            "sections":sections,
            "scope":"Executable checks support the implementation; mathematical time bounds rely on the paper's proofs and stated backend contracts."}
    if args.output is not None:
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
