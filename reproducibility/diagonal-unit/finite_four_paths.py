"""Sequence-form minimax game for four unit-length-k requests and W=1 or W=2.

Payoff matrices are exact integer arrays. SciPy is used only for discovering
strategies. The same arrays support rational primal and dual verification.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import json

import numpy as np

from finite_four import actual_sets, compact, intersections, region_relabel, renamed, shapes4, tree4
from finite_minimax import patterns


def bits(mask):
    return tuple(i for i in range(mask.bit_length()) if mask>>i&1)


def bitset(labels):
    return sum(1<<i for i in labels)


@lru_cache(None)
def multiset_paths(symbols):
    """Equal negative symbols represent interchangeable new labels."""
    return tuple(sorted(set(permutations(symbols))))


def numbered(action, groups):
    nxt={v:iter(ids) for v,ids in groups.items()}
    return tuple(i if i>=0 else next(nxt[i]) for i in action)


def prefixes(path):
    mask=0
    for i in path:
        mask|=1<<i
        yield mask


def hits(path,world):
    return next((i for i,x in enumerate(path) if not (world>>x&1)),len(path))


def common_run(p,q):
    return next((i for i,(x,y) in enumerate(zip(p,q)) if x!=y),len(p))


@dataclass
class Worlds:
    masks: np.ndarray
    shape_ids: np.ndarray
    starts: np.ndarray
    weights: np.ndarray
    scale: int


@dataclass
class Decision:
    key: tuple
    shapes: np.ndarray
    numerators: np.ndarray
    scale: int
    actions: tuple
    mass: np.ndarray


class FourGame:
    def __init__(self,k,window):
        if window not in (1,2):
            raise ValueError('use one or two slots')
        self.k,self.window=k,window
        self.shapes=shapes4(k)
        self.lookup={}
        self.den=[]
        maps=[region_relabel(order) for order in permutations(range(4))]
        for i,shape in enumerate(self.shapes):
            orbit={renamed(shape,mapping) for mapping in maps}
            self.lookup.update((x,i) for x in orbit)
            self.den.append(len(orbit)*(4*k-tree4(intersections(shape))))
        self.actions={}
        self.decisions={}
        self._world_cache={}
        self.build()
        self._world_cache.clear()

    def worlds(self,a,b,c):
        key=(a,b,c)
        if key in self._world_cache:
            return self._world_cache[key]
        ground=bits(a|b|c)
        role={x:((a>>x)&1)+2*((b>>x)&1)+4*((c>>x)&1) for x in ground}
        cells=tuple(bitset(x for x in ground if role[x]==t) for t in range(8))
        sizes=tuple(m.bit_count() for m in cells)
        scale=prod(factorial(s) for s in sizes)
        records=[]
        for d in range(self.k+1):
            for included in combinations(ground,d):
                mask=bitset(included)
                take=tuple((mask&cell).bit_count() for cell in cells)
                shape=tuple(s-t for s,t in zip(sizes,take))+(self.k-d,)+take[1:]
                count=prod(comb(s,t) for s,t in zip(sizes,take))
                records.append((self.lookup[shape],mask,scale//count))
        records.sort()
        all_ids=np.array([s for s,_,_ in records],dtype=np.int32)
        ids,starts=np.unique(all_ids,return_index=True)
        world=Worlds(np.array([m for _,m,_ in records],dtype=np.int32),ids,starts,
                     np.array([w for _,_,w in records],dtype=np.int64),scale)
        self._world_cache[key]=world
        return world

    def calculate(self,s,q,c_old,bc_count):
        k,w=self.k,self.window
        p=tuple(range(k))
        a=bitset(p)
        b=s|(((1<<(k-s.bit_count()))-1)<<k)
        b_fresh=b&~a
        if w==1:
            b_and_c=bc_count
        else:
            b_and_c=bitset(bits(b_fresh)[:bc_count])
        c=c_old|b_and_c
        c|=((1<<(k-c.bit_count()))-1)<<(b.bit_length() if b.bit_length()>k else k)
        world=self.worlds(a,b,c)
        z=(s&c_old).bit_count()
        overlap=s.bit_count()
        obs=comb(overlap,z)*comb(k-overlap,(c_old&~s).bit_count())
        if w==1:
            obs*=comb(k,overlap)*comb(k-overlap,b_and_c.bit_count())
        scale=obs*world.scale
        masks=world.masks
        mask_hits={}

        def hit(path):
            if path not in mask_hits:
                vec=np.zeros(len(masks),dtype=np.int16)
                for v in prefixes(path):
                    vec+=(masks&v)==v
                mask_hits[path]=vec
            return mask_hits[path]

        actions=[]
        columns=[]
        base_scores=[]
        if w==1:
            initial=common_run(p,q)
            hprev=np.maximum(hit(p),hit(q))
            prefixmax=max(hits(path,c) for path in (p,q))
            groups={-1:bits(c&~(a|b))}
            symbols=bits(c&(a|b))+(-1,)*len(groups[-1])
            for raw in multiset_paths(symbols):
                path=numbered(raw,groups)
                shared=max(common_run(p,path),common_run(q,path))
                cost=4*k-initial-shared-np.maximum(hprev,hit(path))
                actions.append((2,path))
                columns.append(np.add.reduceat(world.weights*cost,world.starts))
                base_scores.append((shared==prefixmax,shared,sum((x in p)+(x in q) for x in path[:k//2])))
        else:
            hd=hit(p)
            for active,(served,remaining) in enumerate(((b,c),(c,b)),1):
                if active==2 and b==c:
                    continue
                r=hits(p,remaining)
                rd=np.array([(int(x)&remaining).bit_count() for x in masks],dtype=np.int16)
                groups={-1:bits(served&remaining&~a),-2:bits(served&~(remaining|a))}
                symbols=bits(served&a)+(-1,)*len(groups[-1])+(-2,)*len(groups[-2])
                for raw in multiset_paths(symbols):
                    path=numbered(raw,groups)
                    shared=common_run(p,path)
                    t=hits(path,remaining)
                    hd2=hit(path)
                    # First two fixed paths, one remaining observed row, and the hidden row.
                    better=np.maximum.reduce([shared+rd,r+hd2,t+hd])
                    better=np.maximum(better,min(shared,r)+max(shared,r,t))
                    better=np.maximum(better,np.minimum(shared,hd)+np.maximum(np.maximum(shared,hd),hd2))
                    better=np.maximum(better,np.minimum(r,hd)+np.maximum(np.maximum(r,hd),rd))
                    better=np.maximum(better,np.minimum(t,hd2)+np.maximum(np.maximum(t,hd2),rd))
                    cost=4*k-np.minimum(min(shared,r),hd)-better
                    actions.append((active,path))
                    columns.append(np.add.reduceat(world.weights*cost,world.starts))
                    base_scores.append((min(shared,r)+max(shared,r,t),shared,t))

        table=np.stack(columns,axis=1)
        # Identical payoff columns and strictly dominated decisions are unnecessary.
        order=sorted(range(len(actions)),key=lambda j:(base_scores[j],actions[j]),reverse=True)
        unique=[]
        observed=set()
        for j in order:
            code=table[:,j].tobytes()
            if code not in observed:
                observed.add(code)
                unique.append(j)
        kept=[]
        for j in unique:
            if not any(np.all(table[:,other]<=table[:,j]) for other in unique if j!=other):
                kept.append(j)
        assert kept
        key=(c_old,bc_count)
        reach=np.add.reduceat(world.weights,world.starts)
        return Decision(key,world.shape_ids,table[:,kept],scale,tuple(actions[j] for j in kept),reach)

    def build(self):
        k,w=self.k,self.window
        for s in range(1<<k):
            a=s.bit_count()
            if w==1:
                groups={-1:tuple(range(k,2*k-a))}
                actions=[numbered(raw,groups) for raw in multiset_paths(bits(s)+(-1,)*(k-a))]
            else:
                actions=[s]
            for action in actions:
                first=s if w==1 else a
                self.actions.setdefault(first,[]).append(action)
                entries=[]
                for c_old in range(1<<k):
                    room=k-c_old.bit_count()
                    if w==1:
                        counts=(subset<<k for d in range(min(k-a,room)+1) for subset in patterns(k-a,d))
                    else:
                        counts=range(min(k-a,room)+1)
                    for bc in counts:
                        entries.append(self.calculate(s,action if w==1 else (),c_old,bc))
                self.decisions[first,action]=entries

    def summary(self):
        ds=[d for group in self.decisions.values() for d in group]
        return len(self.shapes),len(self.decisions),len(ds),sum(len(d.actions) for d in ds),sum(d.numerators.nbytes for d in ds)

    def initial_baseline(self,first):
        if self.window==2:
            return (1<<first)-1
        start=hits(tuple(range(self.k)),first)
        return tuple(range(start))+tuple(x for x in reversed(bits(first)) if x>=start)+tuple(range(self.k,2*self.k-first.bit_count()))

    def check_reach(self):
        """At each first observation all its actions yield the same exact probability."""
        from math import lcm
        expected=np.zeros(len(self.shapes),dtype=object)
        costs=np.array([4*self.k-tree4(intersections(shape)) for shape in self.shapes],dtype=np.int64)
        for first,choices in self.actions.items():
            reference=None
            for a in choices:
                ds=self.decisions[first,a]
                denom=lcm(*(d.scale for d in ds))
                acc=np.zeros(len(self.shapes),dtype=np.int64)
                for d in ds:
                    acc[d.shapes]+=(denom//d.scale)*d.mass
                    assert np.all(d.numerators>= (costs[d.shapes]*d.mass)[:,None])
                    assert np.all(d.numerators<= (4*self.k*d.mass)[:,None])
                current=tuple(F(int(num),denom) for num in acc)
                if reference is None:
                    reference=current
                else:
                    assert current==reference
            expected+=np.array(reference,dtype=object)
        assert all(expected[i]==self.den[i]//costs[i] for i in range(len(costs)))

    def sequence_lp(self):
        from scipy.sparse import coo_matrix
        from scipy.optimize import linprog

        rows,cols,values=[],[],[]
        eq_r,eq_c=[],[]
        priors=[]
        first_columns={}
        extras=[]
        root=len(self.shapes)
        rowcount=root

        def put(rs,cs,vs):
            rows.extend(rs)
            cols.extend(cs)
            values.extend(vs)

        for fs,(first,choices) in enumerate(self.actions.items()):
            for ai,a in enumerate(choices):
                xc=len(priors)
                first_columns[first,ai]=xc
                priors.append(int(a!=self.initial_baseline(first)))
                eq_r.append(fs)
                eq_c.append(xc)
                base=np.zeros(root)
                for ji,d in enumerate(self.decisions[first,a]):
                    denom=np.array([float(d.scale*self.den[int(s)]) for s in d.shapes])
                    base[d.shapes]+=d.numerators[:,0]/denom
                    if len(d.actions)==1:
                        continue
                    delta=d.numerators[:,1:]-d.numerators[:,:1]
                    ls,us=np.nonzero(delta)
                    start=len(priors)
                    width=len(d.actions)-1
                    put(d.shapes[ls],start+us,delta[ls,us]/denom[ls])
                    put([rowcount]*(width+1),[xc,*range(start,start+width)],[-1]+[1]*width)
                    rowcount+=1
                    priors.extend([1]*width)
                    extras.extend((first,ai,ji,u) for u in range(1,width+1))
                nz=np.flatnonzero(base)
                put(nz,[xc]*len(nz),base[nz])
        last=len(priors)
        put(range(root),[last]*root,[-1]*root)
        inequalities=coo_matrix((values,(rows,cols)),shape=(rowcount,last+1)).tocsc()
        equalities=coo_matrix((np.ones(len(eq_r)),(eq_r,eq_c)),shape=(len(self.actions),last+1)).tocsc()
        options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9}
        args=dict(A_ub=inequalities,b_ub=np.zeros(rowcount),A_eq=equalities,b_eq=np.ones(len(self.actions)),
                  method='highs',options=options)
        res=linprog([0]*last+[1],**args)
        if not res.success:
            raise RuntimeError(res.message)
        dual={i:F(float(-v)).limit_denominator(10**7) for i,v in enumerate(res.ineqlin.marginals[:root]) if v<-1e-9}
        value=F(float(res.fun)).limit_denominator(10**7)
        tie=linprog(priors+[0],bounds=[(0,None)]*last+[(float(value),float(value))],**args)
        if not tie.success:
            raise RuntimeError(tie.message)
        first_weights={(f,i):F(float(tie.x[c])).limit_denominator(10**7)
                       for (f,i),c in first_columns.items() if tie.x[c]>1e-9}
        used=set(first_columns.values())
        extra_cols=(c for c in range(last) if c not in used)
        second_weights={key:F(float(tie.x[c])).limit_denominator(10**7)
                        for key,c in zip(extras,extra_cols,strict=True) if tie.x[c]>1e-9}
        return value,dual,first_weights,second_weights

    def verify(self,prior,first_weights,second_weights):
        assert sum(prior.values())==1 and all(v>=0 for v in prior.values())
        bound,_=self.best_response(prior)
        score=[F(0)]*len(self.shapes)
        for first,choices in self.actions.items():
            assert sum(first_weights.get((first,i),0) for i in range(len(choices)))==1
            for ai,a in enumerate(choices):
                x=first_weights.get((first,ai),F(0))
                assert x>=0
                for ji,d in enumerate(self.decisions[first,a]):
                    ws={u:second_weights[first,ai,ji,u] for u in range(1,len(d.actions))
                        if (first,ai,ji,u) in second_weights}
                    assert all(v>=0 for v in ws.values()) and sum(ws.values())<=x
                    if not x:
                        continue
                    ws[0]=x-sum(ws.values())
                    for j,s in enumerate(d.shapes):
                        num=sum(p*int(d.numerators[j,u]) for u,p in ws.items())
                        score[int(s)]+=num/(d.scale*self.den[int(s)])
        return bound,max(score)

    def serialize(self,value,dual,x,z):
        first=[]
        for s,choices in self.actions.items():
            active=[(i,x[s,i]) for i in range(len(choices)) if (s,i) in x]
            if active!=[(choices.index(self.initial_baseline(s)),F(1))]:
                first.extend([s,i,str(w)] for i,w in active)
        return {'value':str(value),'dual':[[i,str(w)] for i,w in dual.items()],
                'first':first,'second':[[*key,str(p)] for key,p in z.items()]}

    def restore(self,record):
        dual={i:F(p) for i,p in record['dual']}
        first={(s,i):F(p) for s,i,p in record['first']}
        altered={s for s,_ in first}
        for s,choices in self.actions.items():
            if s not in altered:
                first[s,choices.index(self.initial_baseline(s))]=F(1)
        second={(s,a,j,u):F(p) for s,a,j,u,p in record['second']}
        assert all(s in self.actions and 0<=i<len(self.actions[s]) for s,i in first)
        for s,a,j,u in second:
            ds=self.decisions[s,self.actions[s][a]]
            assert 0<=j<len(ds) and 1<=u<len(ds[j].actions)
        return F(record['value']),dual,first,second

    def best_response(self,prior):
        """Exact Bayes lower bound, with ties broken by stored canonical order."""
        weights={i:p/self.den[i] for i,p in prior.items() if p}
        total=F(0)
        policy={}
        for first,choices in self.actions.items():
            best=None
            for a in choices:
                amount=F(0)
                seconds=[]
                for d in self.decisions[first,a]:
                    live=[(j,weights[int(s)]) for j,s in enumerate(d.shapes) if int(s) in weights]
                    nums=[sum(p*int(d.numerators[j,u]) for j,p in live) for u in range(len(d.actions))]
                    idx=min(range(len(nums)),key=nums.__getitem__)
                    seconds.append(idx)
                    amount+=F(nums[idx],d.scale)
                if best is None or amount<best:
                    best,policy[first]=amount,(a,seconds)
            total+=best
        return total,policy

    def literal_baseline(self,limits=None):
        """Independently average labeled streams, new-label orders and actual trie sizes."""
        k,w=self.k,self.window

        @lru_cache(maxsize=8192)
        def finish(fixed,free):
            best=4*k
            for tail in product(*(permutations(row) for row in free)):
                size=len({p[:i] for p in fixed+tail for i in range(1,k+1)})
                best=min(best,size)
            return best

        count=0
        for sid,shape in enumerate(self.shapes):
            if limits is not None and sid not in limits:
                continue
            rows=actual_sets(shape)
            offline=4*k-tree4(intersections(shape))
            expected=F(0)
            for first in self.actions:
                a=self.initial_baseline(first)
                for d in self.decisions[first,a]:
                    idx=np.flatnonzero(d.shapes==sid)
                    if len(idx):
                        expected+=F(int(d.numerators[idx[0],0]),d.scale*self.den[sid])
            observed=F(0)
            for A,B,C,D in permutations(rows):
                for p in permutations(A):
                    s=bitset(i for i,x in enumerate(p) if x in B)
                    cc=bitset(i for i,x in enumerate(p) if x in C)
                    if w==1:
                        first=s
                        middle=self.initial_baseline(first)
                        orderings=[tuple(permutations(B-A)),tuple(permutations(C-(A|B)))]
                    else:
                        first=len(A&B)
                        middle=self.initial_baseline(first)
                        if middle!=s:
                            continue
                        orderings=[tuple(permutations((B-A)&C)),tuple(permutations(B-(A|C))),
                                   tuple(permutations(C-(A|B)))]
                    den=24*prod(map(len,orderings))*(factorial(k) if w==1 else factorial(first)*factorial(k-first))
                    for perm_group in product(*orderings):
                        names=tuple(p)+sum(perm_group,())
                        bc=(bitset(i+k for i,x in enumerate(perm_group[0]) if x in C) if w==1 else len((B-A)&C))
                        ds=self.decisions[first,middle]
                        d=next(item for item in ds if item.key==(cc,bc))
                        who,act=d.actions[0]
                        chosen=tuple(names[j] for j in act)
                        if w==1:
                            fixed=(p,tuple(names[j] for j in middle),chosen)
                            free=(tuple(sorted(D)),)
                        else:
                            fixed=(p,chosen)
                            free=(tuple(sorted(C if who==1 else B)),tuple(sorted(D)))
                        observed+=F(finish(fixed,free),den*offline)
                        count+=1
            assert expected==observed,(shape,w,expected,observed)
        return count


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--k',type=int,default=3)
    ap.add_argument('--window',type=int,choices=(1,2),default=1)
    ap.add_argument('--discover',action='store_true')
    ap.add_argument('--dump',action='store_true')
    ap.add_argument('--literal',action='store_true')
    args=ap.parse_args()
    game=FourGame(args.k,args.window)
    print('Shapes, first choices, second states, undominated actions, integer bytes:',game.summary(),flush=True)
    game.check_reach()
    if args.literal:
        if args.k<=2:
            ids=None
        elif args.k==4:
            ids={247} if args.window==1 else {2}
        else:
            ids={0,1,len(game.shapes)//2,len(game.shapes)-1}
        print('Independent labeled streams and trie completions:',game.literal_baseline(ids),flush=True)
    path=Path(__file__).with_name('finite-four-certificates.json')
    if path.exists():
        contents=json.loads(path.read_text(encoding='utf-8'))
        record=contents.get(f'{args.k},{args.window}')
        if record:
            value,dual,x,z=game.restore(record)
            assert game.verify(dual,x,z)==(value,value)
            print('Stored rational minimax value:',value,flush=True)
    if args.discover:
        value,dual,x,z=game.sequence_lp()
        print('Discovered value, dual support, first and second weights:',value,len(dual),len(x),len(z),flush=True)
        print('Dual:',[(i,compact(game.shapes[i]),p) for i,p in dual.items()],flush=True)
        pair=game.verify(dual,x,z)
        print('Verified lower and upper:',pair,flush=True)
        if args.dump:
            assert pair==(value,value)
            print('CERTJSON '+json.dumps(game.serialize(value,dual,x,z),separators=(',',':')))


if __name__=='__main__':
    main()
