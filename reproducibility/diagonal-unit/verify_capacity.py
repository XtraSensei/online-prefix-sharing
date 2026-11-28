"""Finite checks for capacity, prefix-packing and the leaf-LRU transfer."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt

from verify_structure import external_path, floor_decimal, log2_bounds, trees
from verify_iid import balanced_bill


def path_nodes(path):
    return tuple(path[:h] for h in range(1,len(path)+1))


def leaf_lru(requests, capacity):
    live = {}
    cost = 0
    states = []
    for time,path in enumerate(requests,1):
        for node in path_nodes(path):
            cost += node not in live
            live[node] = time
        while len(live)>capacity:
            parents = {node[:-1] for node in live}
            leaf = min((p for p in live if p not in parents), key=lambda p:(live[p],p))
            del live[leaf]
        states.append(frozenset(live))
    return cost,states


def expansion(requests):
    return tuple(page for path in requests for seq in (path_nodes(path),path_nodes(path)[::-1]) for page in seq)


def page_lru(pages, capacity, boundary):
    cache = {}
    costs = 0
    states = []
    for i,page in enumerate(pages,1):
        if page not in cache:
            costs += 1
            if len(cache)==capacity:
                del cache[min(cache,key=cache.get)]
        cache[page]=i
        if i%boundary==0:
            states.append(frozenset(cache))
    return costs,states


def belady(pages,capacity):
    where = {}
    following = [0]*len(pages)
    for i in reversed(range(len(pages))):
        p=pages[i]
        following[i]=where.get(p,len(pages))
        where[p]=i
    cache={}
    misses=0
    for i,p in enumerate(pages):
        if p not in cache:
            misses+=1
            if len(cache)==capacity:
                del cache[max(cache,key=cache.get)]
        cache[p]=following[i]
    return misses


@lru_cache(None)
def check_packing(live):
    top=max(map(len,live),default=0)
    checked=0
    for depth in range(2,top+1):
        high=[p for p in live if len(p)==depth]
        for shallow in range(1,depth):
            ancestors={p[:shallow] for p in high}
            assert len(ancestors)*(depth-shallow+1)<=len(live)
            checked+=1
    return checked


def check_traces(k,ground,length,capacities):
    paths=tuple(permutations(range(ground),k))
    traces=tests=augmented=0
    for seq in product(paths,repeat=length):
        pages=expansion(seq)
        opt={c:belady(pages,c) for c in capacities[:-1]}
        for cap in capacities:
            cost,states=leaf_lru(seq,cap)
            assert (cost,states)==page_lru(pages,cap,2*k)
            for state in states:
                assert all(p[:-1] in state for p in state if len(p)>1)
                check_packing(state)
            for small,value in opt.items():
                if small<cap:
                    assert (cap-small)*cost<=cap*value
                    augmented+=1
            tests+=1
        traces+=1
    return traces,tests,augmented


def grid(k,lo,d):
    t=lo
    out=[]
    while t<k:
        after=min(k,(t*(d+1)+d-1)//d)
        out.append((t,after-t))
        t=after
    return out


def shares(k,ts):
    weights=[]
    for _,step in ts:
        j=0
        while step*(1<<(2*j))<k:
            j+=1
        weights.append(F(1,1<<j))
    total=sum(weights)
    return [(w/total+F(1,len(ts)))/6 for w in weights]


def check_menus():
    grids=skips=0
    for k in range(3,150):
        for d in (2,3,5,8):
            ts=grid(k,max(1,k//10),d)
            p=shares(k,ts)
            assert sum(p)==F(1,3) and all(x>0 for x in p)
            assert sum(F(delta,k)/w for (_,delta),w in zip(ts,p))<=100*d
            assert sum(delta for _,delta in ts)==k-ts[0][0]
            grids+=1
            if k<23 and d<=3:
                for enabled in product((False,True),repeat=len(ts)):
                    best=next((t for (t,_),on in zip(ts,enabled) if on),k)
                    bill=ts[0][0]+sum(delta for (_,delta),on in zip(ts,enabled) if not on)
                    assert best<=bill
                    skips+=1
    return grids,skips


def check_dfs_cuts():
    checks=0
    ground=tuple(permutations(range(4),3))
    for selected in combinations(ground,4):
        ordered=sorted(selected)
        full=len({v for p in ordered for v in path_nodes(p)})
        for b in (1,2,3,4):
            chunks=sum(len({v for p in ordered[i:i+b] for v in path_nodes(p)})
                       for i in range(0,len(ordered),b))
            assert chunks<=full+3*((len(ordered)-1)//b)
            checks+=1
    return checks


def check_cyclic_pinning():
    """Use concrete preorders to check capacity, ancestor closure and node marginals."""
    paths=tuple(permutations(range(4),3))
    intervals=marginals=0
    for leaves in combinations(paths,3):
        # On tuple prefixes, lexicographic order visits a node before all children.
        ordered=sorted({node for path in leaves for node in path_nodes(path)})
        size=len(ordered)
        for count in range(size+1):
            included={p:0 for p in ordered}
            for start in range(size):
                segment=[ordered[(start+j)%size] for j in range(count)]
                selected={ancestor for p in segment for ancestor in path_nodes(p)}
                assert len(selected)<=count+2*3
                assert all(len(p)==1 or p[:-1] in selected for p in selected)
                for p in selected:
                    included[p]+=1
                intervals+=1
            assert all(hits>=count for hits in included.values())
            marginals+=size
    return intervals,marginals


def check_refresh_counts():
    """Compare the hypergeometric first-stage occurrence formula with exact counts."""
    checks=0
    for n in range(2,14):
        for first in range(1,n):
            stages=[]
            start=first
            while start<n:
                size=min(start,n-start)
                stages.append((start,size))
                start+=size
            for copies in range(1,n+1):
                raw=0
                for positions in combinations(range(n),copies):
                    for start,size in stages:
                        if positions[0]>=start:
                            raw+=sum(start<=i<start+size for i in positions)
                predicted=sum(F(size*copies,n)*F(comb(n-copies,start),comb(n-1,start))
                              for start,size in stages)
                assert F(raw,comb(n,copies))==predicted and predicted<=4
                checks+=1
    return checks


def check_shuffled_working_sets():
    """Verify the marked-set mean, variance bound and hits on every non-overfull window."""
    paths=tuple(permutations(range(3),2))
    states=trials=0
    for rows in combinations_with_replacement(paths,4):
        full=[set(path_nodes(path)) for path in rows]
        for mask in (0,1,2):
            marked=[s if mask==0 else {p for p in s if (sum(p)+len(p))%3!=mask} for s in full]
            universe=set().union(*marked)
            freq={p:sum(p in s for s in marked) for p in universe}
            for l in range(1,len(rows)):
                weighted_hit=sum(F(f,4)*(1-F(comb(4-f,l),comb(3,l))) for f in freq.values())
                mean=sum(1-F(comb(4-f,l),comb(4,l)) for f in freq.values())
                raw_distinct=raw_hit=var=0
                arrangements=0
                for perm in permutations(range(4),l+1):
                    start,now=perm[:-1],perm[-1]
                    old=set().union(*(marked[i] for i in start))
                    raw_distinct+=len(old)
                    var+=(len(old)-mean)**2
                    common=len(marked[now]&old)
                    raw_hit+=common
                    arrangements+=1
                    touched=set().union(*(full[i] for i in perm))
                    if common:
                        _,before=leaf_lru([rows[i] for i in start],len(touched))
                        assert len(full[now]&before[-1])>=common
                        trials+=1
                assert F(raw_distinct,arrangements)==mean
                assert F(raw_hit,arrangements)==weighted_hit
                assert var/arrangements<=l*4
                states+=1
    return states,trials


def check_observed_hierarchy():
    """Reconstruct the empirical layout using only integer-cut membership and observed sets."""
    tests=equal_edges=0
    k=3
    population=tuple(sum(1<<x for x in item) for item in combinations(range(5),k))
    for size in (3,4,5):
        # Every 3/4-row family, plus five representative five-row families.
        families=combinations(population,size)
        if size==5:
            families=(tuple(population[(i+j)%len(population)] for j in range(5)) for i in range(5))
        full=(1<<size)-1
        for rows in families:
            def common(group):
                mask=(1<<5)-1
                for i,row in enumerate(rows):
                    if group>>i&1:
                        mask&=row
                return mask
            groups={mask:common(mask) for mask in range(1,full+1)}
            for tree in trees(full):
                raw={}
                def visit(node):
                    if isinstance(node,int):
                        return 1<<node
                    a,b=map(visit,node)
                    raw[a|b]=(a,b)
                    return a|b
                visit(tree)
                true_cost=k+sum(k-groups[node].bit_count() for node in raw)
                visible={full}
                for parent,children in raw.items():
                    for child in children:
                        if groups[child]!=groups[parent]:
                            visible.add(child)
                        else:
                            equal_edges+=1
                for seen in range(1,full+1):
                    hierarchy={node&seen for node in visible if node&seen}
                    hierarchy.update(1<<i for i in range(size) if seen>>i&1)
                    paths={}
                    paid=set()
                    for group in sorted(hierarchy,key=int.bit_count,reverse=True):
                        supersets=[p for p in paths if group&p==group]
                        parent=min(supersets,key=int.bit_count) if supersets else 0
                        delta=groups[group]&~groups.get(parent,0)
                        path=paths.get(parent,())+tuple(i for i in range(5) if delta>>i&1)
                        paths[group]=path
                        paid.update(path_nodes(path))
                        assert sum(1<<i for i in path)==groups[group]
                    assert len(paid)<=true_cost
                    for leaf in range(size):
                        if seen>>leaf&1:
                            path=paths[1<<leaf]
                            assert all(path[:len(p)]==p for node,p in paths.items() if node>>leaf&1)
                    tests+=1
    return tests,equal_edges


def capacity_certificate(k,n,w,cap,r,d,t,gap,width):
    """Exact per-window lower bound on the hidden-disjoint-omission witness."""
    assert 0<d<=k and 2<=r<=n and (r-1)*d<k
    assert 1<=gap<k-t and w<=width<=n
    groups,tail=divmod(n,r)
    def tree(j):
        return k+d*(external_path(j)-(j-1)) if j else 0
    offline=groups*tree(r)+tree(tail)
    survival=F(comb(t+gap,d),comb(k-(r-2)*d,d))
    unlimited=(r-1)*F(comb(t,d),comb(k-(r-2)*d,d))
    # Split width's array of blocks into at most 64 groups. Inside a group,
    # use its latest start (fewest remaining items) for every block.
    # This is conservative and works even with astronomical n,k values.
    blocks=n//width
    stride=max(1,(blocks+63)//64)
    total=F(0)
    expected_groups=width-F(comb(width,2)*(r-1),n-1)
    for i in range(0,blocks,stride):
        stop=min(i+stride,blocks)
        remaining=n-(stop-1)*width
        conditional=min(F(1),unlimited,F(r*cap,remaining*(gap+1))*survival)
        usable=max(F(0),expected_groups-(w-1)-width*conditional)
        total+=(stop-i)*(t+1)*usable
    return total/offline


def numeric_witnesses():
    ln2,_=log2_bounds()
    rows=[]
    for j in (24,48,96,192):
        k,w=1<<j,8
        n=k*w
        for power in (2,4):
            # C/n=k^(1/power) exactly; j is divisible by both denominators.
            cap=n*(1<<(j//power))
            # Pick finite integer parameters. Each candidate is itself a certificate.
            center=max(2,int((j//power-j.bit_length()+3)*ln2))
            trials=[]
            for d in range(max(2,center-3),center+7,2):
                r=max(2,k//(j*isqrt(d+1)))
                width=w*max(2,isqrt(k//r))
                for percent in range(10,56,3):
                    t=percent*k//100
                    gap=max(1,t//max(1,d-1))
                    if t+gap<k:
                        trials.append((capacity_certificate(k,n,w,cap,r,d,t,gap,width),d,percent))
            best,d,percent=max(trials)
            log_r_lower=(j//power-(j-1).bit_length())*ln2
            certified=best*j*ln2*log_r_lower/k
            rows.append((j,power,d,percent,floor_decimal(certified,5)))
    return rows


def iid_bill(n,k,d,cap):
    """At each depth use the best legal ancestor to bound cached hits."""
    total=F(0)
    denom=comb(k+d,d)
    numer=[comb(k+d-h,d) for h in range(k+1)]
    for h in range(1,k+1):
        physical=min([denom]+[(cap//(h-h0+1))*numer[h0] for h0 in range(1,h+1)])
        split=min(n,(physical+numer[h]-1)//numer[h])
        hit=split*(split-1)//2*numer[h]+(n-split)*physical
        total+=n-F(hit,denom)
    return total


def main():
    ap=ArgumentParser()
    ap.add_argument('--extended',action='store_true')
    args=ap.parse_args()
    specs=[(2,3,4,[2,3,4,5,6]),(3,4,2,[3,4,6,8])]
    if args.extended:
        specs=[(2,3,5,[2,3,4,5,6]),(3,4,3,[3,4,6,8])]
    found=[check_traces(*inputs) for inputs in specs]
    print('Path traces, exact leaf/page-state matches, capacity comparisons:',tuple(map(sum,zip(*found))),flush=True)
    print('Distinct prefix-closed states checked:',check_packing.cache_info().currsize)
    print('Space shares and all-subset suffix bounds:',check_menus())
    print('Lexicographic cut certificates:',check_dfs_cuts())
    print('Cyclic pinning intervals and marginal checks:',check_cyclic_pinning())
    print('Exact dyadic refresh counts:',check_refresh_counts())
    print('Shuffled working-set moments and prefix-hit certificates:',check_shuffled_working_sets())
    print('Reconstructed empirical hierarchies; equal-residual edges:',check_observed_hierarchy())
    for row in numeric_witnesses():
        print('Finite-capacity lower (log2 k, power denominator, omissions, residual %, normalized):',row,flush=True)
    for k in (16,64,256):
        entries=[]
        for p in sorted({1,2,4,16,k}):
            values=[(iid_bill(k,k,d,p*k)/balanced_bill(k,k,d),d) for d in range(1,k.bit_length()+5)]
            cr,d=max(values)
            entries.append((p,d,floor_decimal(cr,4)))
        assert all(F(entries[i][2])>=F(entries[i+1][2]) for i in range(len(entries)-1))
        print('Public iid depth certificate for k; (C/k,d,ratio):',k,entries,flush=True)


if __name__=='__main__':
    main()
