"""Four requests, three visible initially. Exact payoffs for all Venn shapes."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb

from finite_minimax import certificate, contain, solve


def region_relabel(order):
    return tuple(sum(((mask >> old) & 1) << new for new,old in enumerate(order))
                 for mask in range(1 << len(order)))


def renamed(shape, mapping):
    out=[0]*len(shape)
    for i,count in enumerate(shape):
        out[mapping[i]]=count
    return tuple(out)


@lru_cache(None)
def shapes4(k):
    maps=[region_relabel(order) for order in permutations(range(4))]
    shared=sorted((v for v in range(1,16) if v.bit_count()>=2),
                  key=lambda v:(-v.bit_count(),v))
    covered=set()
    representatives=[]
    slots=[0]*16

    def visit(index, remaining):
        if index==len(shared):
            for i,r in enumerate(remaining):
                slots[1<<i]=r
            shape=tuple(slots)
            if shape not in covered:
                orbit={renamed(shape,mapping) for mapping in maps}
                covered.update(orbit)
                representatives.append(min(orbit))
            return
        mask=shared[index]
        room=min(remaining[i] for i in range(4) if mask>>i&1)
        for count in range(room+1):
            slots[mask]=count
            visit(index+1,[r-count*((mask>>i)&1) for i,r in enumerate(remaining)])

    visit(0,[k]*4)
    return tuple(sorted(representatives))


def intersections(shape):
    return tuple(sum(c for code,c in enumerate(shape) if code&mask==mask)
                 for mask in range(len(shape)))


def tree4(weights):
    """Maximum savings over the fifteen rooted binary hierarchies on four leaves."""
    value=max(weights[3]+weights[12],weights[5]+weights[10],weights[9]+weights[6])
    for triple in (7,11,13,14):
        best_pair=max(weights[triple^(1<<i)] for i in range(4) if triple>>i&1)
        value=max(value,weights[triple]+best_pair)
    return weights[15]+value


def observations(shape):
    """Canonicalize the three observed rows and symmetrize all ties."""
    trials=[]
    for hidden in range(4):
        candidates=[]
        for order in permutations(i for i in range(4) if i!=hidden):
            view=renamed(shape,region_relabel(order+(hidden,)))
            state=tuple(view[j]+view[j+8] if j else 0 for j in range(8))
            candidates.append((state,view))
        best=min(state for state,_ in candidates)
        tied=[view for state,view in candidates if state==best]
        trials.extend((best,view,F(1,4*len(tied))) for view in tied)
    merged=Counter()
    for state,view,p in trials:
        merged[state,view]+=p
    return merged


@lru_cache(None)
def moves(state):
    out=[]
    for i in range(3):
        labels=tuple(j for j,m in enumerate(state) if j>>i&1 for _ in range(m))
        out.extend((i,path) for path in sorted(set(permutations(labels))))
    return tuple(out)


def prefix_in(path, row):
    return next((j for j,code in enumerate(path) if not (code>>row&1)),len(path))


def baseline4(state):
    """Keep the two visible paths with the most savings after the first commitment."""
    w=intersections(state)
    def score(move):
        first,path=move
        b,c=[j for j in range(3) if j!=first]
        hb,hc=prefix_in(path,b),prefix_in(path,c)
        return min(hb,hc)+max(hb,hc,w[(1<<b)|(1<<c)]),sum(code.bit_count()*(len(path)-j)
                                                                      for j,code in enumerate(path))
    return max(moves(state),key=score)


def terminal_savings(first, h, weights):
    b,c=[j for j in range(3) if j!=first]
    rows=(b,c,3)
    hb,hc,hd=h
    best=max(hb+weights[(1<<c)|8],hc+weights[(1<<b)|8],hd+weights[(1<<b)|(1<<c)])
    triple=(1<<b)|(1<<c)|8
    best=max(best,weights[triple]+max(weights[triple^(1<<j)] for j in rows))
    for u,v in combinations(range(3),2):
        best=max(best,min(h[u],h[v])+max(h[u],h[v],weights[(1<<rows[u])|(1<<rows[v])]))
    return min(h)+best


def expected_cost(state,view,move):
    first,path=move
    others=[j for j in range(3) if j!=first]
    hb,hc=[prefix_in(path,i) for i in others]
    common=intersections(view)
    counts=[0]*8
    previous=terminal_savings(first,(hb,hc,0),common)
    savings=F(previous)
    for depth,code in enumerate(path,1):
        counts[code]+=1
        survive=F(1)
        for j,count in enumerate(counts):
            if count:
                survive*=contain(state[j],view[j+8],count)
        if not survive:
            break
        value=terminal_savings(first,(hb,hc,depth),common)
        savings+=survive*(value-previous)
        previous=value
    return 4*len(path)-savings


def game4(k):
    shapes=shapes4(k)
    actions={}
    costs=Counter()
    for shape in shapes:
        opt=4*k-tree4(intersections(shape))
        for (state,view),p in observations(shape).items():
            actions[state]=moves(state)
            for action in actions[state]:
                costs[shape,state,action]+=p*expected_cost(state,view,action)/opt
    return shapes,actions,costs


def actual_sets(shape):
    rows=[set() for _ in range(4)]
    offset=0
    for mask,count in enumerate(shape):
        for i in range(4):
            if mask>>i&1:
                rows[i].update(range(offset,offset+count))
        offset+=count
    return rows


def literal_four(k):
    """Verify the anchored-hierarchy formula by building literal tries."""
    count=0
    for shape in shapes4(k):
        rows=actual_sets(shape)
        common=intersections(shape)
        for first in range(4):
            other=[j for j in range(4) if j!=first]
            view=renamed(shape,region_relabel((first,*other)))
            for path in permutations(rows[first]):
                hs=tuple(next((a for a,x in enumerate(path) if x not in rows[j]),k) for j in other)
                predicted=4*k-terminal_savings(0,hs,intersections(view))
                best=4*k
                for rest in product(*(permutations(rows[j]) for j in other)):
                    nodes={p[:a] for p in (path,*rest) for a in range(1,k+1)}
                    best=min(best,len(nodes))
                assert predicted==best and best>=4*k-tree4(common)
                count+=1
    return count


def compact(shape):
    return tuple((i,c) for i,c in enumerate(shape) if c)


def stored4(k,data):
    if k not in (2,3,4):
        raise ValueError('stored three-slot certificates cover k=2,3,4')
    primal={(s,baseline4(s)):F(1) for s in data[1]}
    if k>2:
        state=(0,k-2,k-1,1,k-1,1,0,0)
        choice=(1,(3,)+(2,)*(k-1))
        weight=F(1,k+5)
        primal[state,baseline4(state)]-=weight
        primal[state,choice]=primal.get((state,choice),F(0))+weight
    law={7:1,8:1,15:k-1} if k<4 else {6:1,7:1,8:1,11:1,13:1,15:1}
    shape=tuple(law.get(i,0) for i in range(16))
    return primal,{shape:F(1)},{2:F(25,24),3:F(17,16),4:F(235,216)}[k]


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--k',type=int,default=3)
    parser.add_argument('--literal',action='store_true')
    parser.add_argument('--discover',action='store_true')
    args=parser.parse_args()
    if args.literal:
        print('Literal anchored-trie checks:',literal_four(args.k),flush=True)
    data=game4(args.k)
    shapes,actions,_=data
    print('Four-row shapes, observation states, moves:',len(shapes),len(actions),sum(map(len,actions.values())),flush=True)
    if args.k in (2,3,4):
        p,d,value=stored4(args.k,data)
        assert certificate(data,p,d)==(value,value)
        print('Stored exact minimax value:',value,flush=True)
    if args.discover:
        primal,dual=solve(data,args.k,3,denominator=10**8,baseline_rule=baseline4)
        print('Exact lower and upper:',certificate(data,primal,dual),flush=True)
        print('Dual:',[(compact(s),p) for s,p in dual.items()],flush=True)
        print('Policy exceptions:',[(s,a,p) for (s,a),p in primal.items() if a!=baseline4(s)],flush=True)


if __name__=='__main__':
    main()
