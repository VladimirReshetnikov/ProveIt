"""Read-only instrumentation of the five pinned sequence reference implementations.

No source files are modified. Counts expose work, not wall-clock benchmark claims.
Run from any directory: python3 analysis/audit_code/structural_audit.py
"""
from __future__ import annotations
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
SOURCES = ROOT / "sources"
OUT = ROOT / "analysis" / "structural_audit_results.json"

def load(name):
    path = SOURCES / name / (name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def afsd_materialization(module):
    cls = module.ActedFusionSpineDeque
    original = cls.to_list
    counts = []
    def traced(self):
        counts.append(self._dual.size)
        return original(self)
    am = module.make_affine_sum_monoid()
    rows = []
    for n in (64, 256, 1024, 4096):
        tree = cls.empty(am, B=4)
        for i in range(n):
            tree = tree.push_right(i)
        cls.to_list = traced
        counts.clear()
        result = tree.apply_all((2, 1)).push_right(7)
        cls.to_list = original
        assert result.measure_all() == n*n+7
        assert result[n] == 7 and tree[0] == 0
        rows.append({"n":n,"operation":"apply_all((2,1)).push_right(7)",
                     "materialized_elements":sum(counts),"to_list_calls":len(counts)})
    return rows

def router_rebuilds(module, classname):
    cls = getattr(module, classname)
    router = module.FusionRangeNode
    original_descriptor = router.__dict__["build"]
    original = router.build
    counts = []
    def traced(rcls, summaries, am):
        counts.append(len(summaries))
        return original(summaries, am)
    am = module.make_affine_sum_monoid()
    rows=[]
    for B in (4, 8, 16, 32):
        tree = cls.empty(am, B=B)
        for i in range(B*B+2*B):
            tree = tree.push_right(i)
        router.build = classmethod(traced)
        row={"B":B,"n":len(tree),"top_degree":len(tree._top)}
        for name,fn in (("reverse",lambda:tree.reverse()),
                        ("apply_all",lambda:tree.apply_all((2,1))),
                        ("push_right",lambda:tree.push_right(0))):
            counts.clear();fn()
            row[name+"_router_degrees"]=list(counts)
        router.build=original_descriptor
        rows.append(row)
    return rows

def dsd_resize(module):
    cls=module.DirectSparseDeque
    chunk=module._Chunk
    original=chunk.materialize
    original_build_desc=chunk.__dict__["build"]
    original_build=chunk.build
    materialized=[];built=[]
    def trace_mat(self,am):
        materialized.append(self.dual.size)
        return original(self,am)
    def trace_build(ccls,items,am):
        built.append(len(items))
        return original_build(items,am)
    rows=[]
    am=module.make_affine_sum_monoid()
    for n in (1024,4096,16384):
        tree=cls.from_list(list(range(n)),am)
        chunk.materialize=trace_mat;chunk.build=classmethod(trace_build)
        for kind,fn in (("split_at_n_over_8",lambda:tree.split_at(n//8)),
                        ("reverse_first_eighth",lambda:tree.reverse_range(0,n//8))):
            materialized.clear();built.clear();res=fn()
            row={"n":n,"B":tree._B,"operation":kind,
                 "materialized_elements":sum(materialized),"rebuilt_element_summaries":sum(built)}
            rows.append(row)
        chunk.materialize=original;chunk.build=original_build_desc
    return rows

def dsd_combine_count(module):
    from dataclasses import replace
    count=[0]
    orig=module.make_affine_sum_monoid()
    def comb(a,b): count[0]+=1;return a+b
    am=replace(orig,m_combine=comb)
    tree=module.DirectSparseDeque.from_list(list(range(4096)),am)
    count[0]=0
    got=tree.query_range(1,4095)
    assert got==sum(range(1,4095))
    return {"n":4096,"range":[1,4095],"base_monoid_combines":count[0],
            "dual_summary_combines":count[0]//2}

def spine_branching(module):
    original=module._spine_push_right_high
    count=[0]
    def traced(*args,**kwargs):
        count[0]+=1;return original(*args,**kwargs)
    module._spine_push_right_high=traced
    current=module.SpineFingerTree.empty()
    best_tree=None;best=0;rows=[]
    for n in range(1,16385):
        count[0]=0; nxt=current.push_right(1)
        if count[0]>best: best=count[0];best_tree=current
        current=nxt
        if n in (64,256,1024,4096,16384):
            repeats=[]
            for _ in range(16):
                count[0]=0;branch=best_tree.push_right(2);repeats.append(count[0])
                assert branch[-1]==2 and best_tree[-1]==1
            rows.append({"build_endpoint_operations":n,"retained_version_n":best_tree._size,
                         "recursive_carry_calls_each_branch":repeats})
    module._spine_push_right_high=original
    return rows

def spine_equalheight(module):
    names=("_ft_push_right","_ft_push_left")
    originals={name:getattr(module,name) for name in names}
    counts={name:0 for name in names}
    for name in names:
        def traced(*a,_name=name,**kw):
            counts[_name]+=1;return originals[_name](*a,**kw)
        setattr(module,name,traced)
    current=module.SpineFingerTree.empty().push_right(1)
    rows=[];best=0;record=None
    for k in range(1,1025):
        for name in names: counts[name]=0
        nxt=module.SpineFingerTree.concat(current,current)
        cost=sum(counts.values())
        if cost>best:
            best=cost;record={"input_log2_n":k-1,"input_height":current.height(),
                              "recursive_inner_spine_push_calls":cost}
        current=nxt
        if k in (16,64,256,1024):rows.append({"tested_tower_exponents_through":k,"largest_observed":dict(record)})
    for name,fn in originals.items():setattr(module,name,fn)
    return rows

def llfd_split_counts(module):
    cls=module.LogLogFusionDeque
    orig=module._unpack_anode
    count=[0]
    def traced(*args):count[0]+=1;return orig(*args)
    am=module.make_affine_sum_monoid();rows=[]
    tree=cls.empty(am,B=4).push_right(1)
    for k in range(1,61):
        tree=cls.concat(tree,tree)
        if k in (8,16,24,32,40,48,56,60):
            module._unpack_anode=traced;count[0]=0
            a,b=tree.split_at(tree._dual.size//2+1)
            module._unpack_anode=orig
            assert a._dual.size+b._dual.size==tree._dual.size
            assert a.measure_all()+b.measure_all()==tree._dual.size
            rows.append({"log2_n":k,"height":tree.height(),"unpack_calls":count[0]})
    return rows

def integer_hash_collision(module,classname):
    am=module.make_cdfr_fingerprint_monoid();cls=getattr(module,classname)
    x=module.P1*module.P2
    a=cls.empty(am).push_right(0);b=cls.empty(am).push_right(x)
    return {"x":x,"different_singletons_compare_equal":a.equals_by_summary(b),
            "values":[a[0],b[0]]}

def main():
    s=load("spine_finger_tree");f=load("fusion_spine_deque")
    a=load("acted_fusion_spine_deque");l=load("loglog_fusion_deque");d=load("direct_sparse_deque")
    result={
        "commit":"00c5480c999bbb5b70268c22fdb9b98164a0710a",
        "spine_missing_methods":{name:not hasattr(s.SpineFingerTree,name) for name in ("reverse","split_at","split")},
        "afsd_materialization":afsd_materialization(a),
        "afsd_router_rebuilds":router_rebuilds(a,"ActedFusionSpineDeque"),
        "llfd_router_rebuilds":router_rebuilds(l,"LogLogFusionDeque"),
        "dsd_resize":dsd_resize(d),
        "dsd_combines":dsd_combine_count(d),
        "spine_persistent_branching":spine_branching(s),
        "spine_equalheight":spine_equalheight(s),
        "llfd_split_counts":llfd_split_counts(l),
        "hash_collision":integer_hash_collision(a,"ActedFusionSpineDeque"),
    }
    OUT.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))

if __name__=="__main__":main()
