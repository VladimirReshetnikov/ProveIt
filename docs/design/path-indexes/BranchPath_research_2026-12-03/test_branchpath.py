import random
import unittest
from branchpath import BranchPath, floyd


class Tests(unittest.TestCase):
    def test_random_branching(self):
        checks=0; accepted=0; rejected=0
        for seed in range(16):
            r=random.Random(seed)
            n=r.randrange(3,11); b=r.randrange(1,n+1)
            # Potential-shifted weights produce negative arcs but no negative cycles.
            pot=[r.randrange(-12,13) for _ in range(n)]
            def arc():
                x,y=r.randrange(n),r.randrange(n)
                return x,y,r.randrange(0,15)+pot[y]-pot[x]
            root=[arc() for _ in range(n)]
            ds=BranchPath(n,root,b)
            histories=[root]; mats=[floyd(n,root)]; parents=[None]
            for k in range(140):
                v=len(histories)-1 if r.random()<.58 else r.randrange(len(histories))
                e=arc() if r.random()<.82 else (r.randrange(n),r.randrange(n),r.randrange(-25,9))
                try: expected=floyd(n,histories[v]+[e])
                except ValueError:
                    with self.assertRaises(ValueError): ds.add_arc(v,*e)
                    self.assertEqual(len(ds.versions),len(histories)); rejected+=1; continue
                child=ds.add_arc(v,*e); accepted+=1
                self.assertEqual(child,len(histories)); histories.append(histories[v]+[e]); mats.append(expected); parents.append(v)
                for vid in (child,r.randrange(len(histories))):
                    self.assertEqual(ds.matrix(vid),mats[vid]); checks+=n*n
                    x,y=r.randrange(n),r.randrange(n); threshold=r.randrange(-20,35)
                    cur=vid; first=None
                    while cur is not None:
                        d=mats[cur][x][y]
                        if d is not None and d<=threshold: first=cur
                        cur=parents[cur]
                    self.assertEqual(ds.first_at_most(vid,x,y,threshold),first)
                self.assertLess(ds.max_scan,2*b)
                self.assertLessEqual(ds.max_tiles_per_update,ds.quota)
        print(f'random: {accepted} accepted, {rejected} rejected, {checks} distance-entry checks')

    def test_fork_storm_and_dead_jobs(self):
        n=15; b=5; ds=BranchPath(n,b=b)
        tip=0
        for i in range(b-1): tip=ds.add_arc(tip,i,i+1,1)
        # All children are grid nodes; only one quantum per job. No completed
        # checkpoint is required to keep any of these children queryable.
        leaves=[ds.add_arc(tip,b-1,b,w) for w in range(1,101)]
        self.assertEqual(len(ds.jobs),100)
        self.assertTrue(any(not ds.ready(v) for v in leaves))
        for i,v in enumerate(leaves): self.assertEqual(ds.distance(v,0,b),b+i)
        # Finish one branch using its own descendants, with other jobs pending.
        p=leaves[0]
        for i in range(b): p=ds.add_arc(p,b+i,b+i+1,1)
        self.assertTrue(ds.ready(leaves[0]))
        self.assertEqual(ds.distance(p,0,2*b),2*b)
        self.assertEqual(ds.distance(leaves[-1],0,b),b+99)
        # Each processed quantum produces at most quota*q^2 retained cells.
        self.assertLessEqual(ds.tiles_built*ds.q**2,(len(ds.versions)-1)*ds.quota*ds.q**2)
        print(f'fork storm: {len(ds.jobs)} jobs, {ds.tiles_built} tiles, max scan {ds.max_scan}, max tiles/update {ds.max_tiles_per_update}')

    def test_reject_and_infinity(self):
        ds=BranchPath(4,[(0,1,-4)],b=3)
        self.assertIsNone(ds.distance(0,1,0))
        with self.assertRaises(ValueError): ds.add_arc(0,1,0,3)
        v=ds.add_arc(0,1,0,4)
        self.assertEqual(ds.distance(v,0,0),0)
        a=ds.add_arc(v,1,2,-10**30)
        c=ds.add_arc(a,2,3,10**30+2)
        for _ in range(4): c=ds.add_arc(c,3,3,0)
        self.assertEqual(ds.distance(c,0,3),-2)
        self.assertIsNone(ds.distance(c,3,0))

if __name__=='__main__': unittest.main(verbosity=2)
