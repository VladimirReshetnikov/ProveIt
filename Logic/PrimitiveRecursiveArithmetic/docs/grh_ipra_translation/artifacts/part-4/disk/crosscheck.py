"""Compare exact subprograms to the pinned disk checker, then emit Lean replay vectors."""
import argparse
import json
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"upstream"))
import attachment_evaluator as ref
import disk_certificate as disk
import disk_program as nat

def rq(value):
    value=Q(value)
    return nat.frac(disk.signed_code(value.numerator),value.denominator)

def cq(z):
    return nat.pair(rq(z[0]),rq(z[1]))

def cases():
    rows=[]
    def check(f,args,want):
        got=getattr(nat,f)(*args)
        assert got==want,(f,args,got,want)
        rows.append([f,list(args),int(want)])

    for n,t in [(1,Q(1,8)),(2,Q(1,16)),(5,Q(1,32)),(19,Q(1,2000))]:
        check('log_approx',[n,rq(t)],rq(ref.log_int(n,t)))
    for t in [Q(1,3),Q(1,256)]:
        check('pi_approx',[rq(t)],rq(ref.pi_approx(t)))
    for z,t in [(ref.c(0),Q(1,4)),(ref.c(Q(-7,3),Q(-4,7)),Q(1,8)),(ref.c(0,Q(7,2)),Q(1,64))]:
        check('exp_approx',[cq(z),rq(t)],cq(ref.exp_approx(z,t)))
    for k in [1,3,8]:
        for i,w in enumerate(disk.circle_grid(k)):
            check('node',[i,k],cq(w))
    tables = [(1,(0,)),(3,(-1,0,1)),(5,(-1,0,1,3,2)),(4,(-1,0,-1,0))]
    for q,table in tables:
        d = disk.Disk(q,table,ref.c(Q(9,8),Q(-1,4)),Q(1,16),ref.c(2),1,2,2*q,3)
        u = disk.encode(d)
        check('exact_fields',[u,15+q],1)
        for i,v in enumerate(disk.unpack(u)):
            check('word',[u,i],v)
        h=ref.phi(q)
        check('valid_table',[u,q,h],ref.valid_character(q,table))
        z = ref.c(1,Q(-1,4))
        for N in [q,2*q]:
            y,E=ref.evaluate(q,table,z,N,Q(1,8))
            check('sample',[u,q,h,int(ref.principal(table)),cq(z),N,rq(Q(1,8))],nat.pair(cq(y),rq(E)))
        check('bad_disk',[u],disk.bad_disk(u))
    for q,table in [(4,(-1,0,-1,-1)),(5,(-1,0,1,1,1))]:
        d = disk.Disk(q,table,ref.c(1),Q(1,16),ref.c(2),1,2,q,3)
        u=disk.encode(d)
        check('valid_table',[u,q,ref.phi(q)],0)
        check('bad_disk',[u],0)
    for u in [0,1,2,3,6,14,97,9999,131071]:
        check('bad_disk',[u],int(disk.bad_disk(u)))
    # True Dirichlet samples can pass at some panels and fail at others.
    d = disk.Disk(1,(0,),ref.c(Q(127,64)),Q(1,64),ref.c(Q(13,8)),1,32,32,5)
    u = disk.encode(d)
    D = disk.box_derivative_bound(1,d.center,d.radius)
    toll=2*(d.radius*D+d.order*ref.l1(d.coefficient))/d.panels_per_quadrant
    for j in [0,32,64]:
        w=list(disk.circle_grid(32))[j]
        z=ref.add(d.center,ref.scale(w,d.radius))
        y,E=ref.evaluate(1,(0,),z,32,Q(1,32))
        passes=ref.l1(ref.sub(y,ref.mul(d.coefficient,w)))+E+toll<ref.linf(d.coefficient)
        assert passes==(j==0)
        check('panel',[u,1,1,1,cq(d.center),rq(d.radius),cq(d.coefficient),1,32,32,rq(Q(1,32)),j,rq(toll)],passes)
    # Check every small word framing against the independent decoder; no GRH premise.
    for u in range(1,4096):
        data=disk.unpack(u)
        for k in range(u.bit_length()+1):
            assert nat.exact_fields(u,k)==(data is not None and len(data)==k)
        if data is not None:
            assert [nat.word(u,i) for i in range(len(data))]==data
    return rows

def lean_source(rows):
    # Finitary comparisons with exact external reference values; a mismatch fails replay.
    lines=['import DiskProgram','open DiskPort','namespace DiskVectors','set_option maxRecDepth 16384',
           'def check (name : String) (a b : Nat) : IO Unit :=',
           '  if a == b then pure () else throw (IO.userError ("mismatch in " ++ name))',
           'def runChecks : IO Unit := do']
    for f,args,y in rows:
        vec="Fin.elim0"
        for v in reversed(args):
            vec=f"(Fin.cases {v} {vec})"
        lines.append(f'  check "{f}" (d_{f}.run {vec}) {y}')
    lines+=['  IO.println "Passed all exact Lean/reference vectors."','#eval runChecks','end DiskVectors']
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write-vectors',type=Path)
    opt=parser.parse_args()
    rows=cases()
    if opt.write_vectors: opt.write_vectors.write_bytes(lean_source(rows).encode('utf-8'))
    print(f'{len(rows)} exact vectors. Exhaustive gamma framing on 4095 positive inputs.')
