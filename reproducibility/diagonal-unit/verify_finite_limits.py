"""Independent finite audits for the two-type game and the batch improvement."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

from finite_minimax import baseline, offline, templates, window_two_cost
from verify_structure import emit_layouts, nodes, trees


def two_types():
    checks=0
    for n in range(2, 12):
        for w in range(1, n+1):
            monochrome=[]
            for f in range(1,n):
                good=sum(all(i<f for i in a) or all(i>=f for i in a) for a in combinations(range(n),w))
                assert good == comb(f,w)+comb(n-f,w)
                monochrome.append(F(good,comb(n,w)))
            beta=F(1) if w==1 else 1-F(w,n)
            assert max(monochrome)==beta
            for k in range(1,10):
                for d in range(k+1):
                    initial=[next((i for i in range(k) if i in holes),k) for holes in combinations(range(k),d)]
                    saved=F(sum(initial),len(initial))
                    assert saved==F(k-d,d+1)
                    excess=(2*k-saved)/(k+d)-1
                    assert excess==F(d*(k-d),(d+1)*(k+d))
                    checks+=1
    return checks


@cache
def layout(rows):
    if not rows:
        return ()
    options=(tuple(emit_layouts(h,rows)) for h in trees((1<<len(rows))-1))
    return min(options,key=nodes)


def batch_trials():
    families=prefix_checks=0
    for ground,k,n in ((4,2,3),(4,2,4),(4,3,4)):
        pop=[sum(1<<j for j in row) for row in combinations(range(ground),k)]
        for rows in combinations_with_replacement(pop,n):
            optimum=nodes(layout(rows))
            common=rows[0]
            for row in rows:
                common&=row
            r=k-common.bit_count()
            for w in range(1,n):
                sizes=[min(w,n-j) for j in range(0,n,w)]
                total=F(0)
                delta=F(0)
                for size in sizes:
                    batches=list(combinations(range(n),size))
                    total+=F(sum(nodes(layout(tuple(rows[i] for i in b))) for b in batches),len(batches))
                    delta+=F(comb(n//2,size)+comb(n-n//2,size),comb(n,size))
                assert delta>0 and optimum>=k+r
                assert total<=len(sizes)*optimum-delta*(optimum-k)
                # The first-batch common intersection is a freely permutable
                # prefix. Check its expected overlap with the full-flow core.
                for b in combinations(range(n),w):
                    core=rows[b[0]]
                    for i in b:
                        core&=rows[i]
                    labels=tuple(j for j in range(ground) if core>>j&1)
                    counts=[next((i for i,v in enumerate(p) if not(common>>v&1)),len(p)) for p in permutations(labels)]
                    assert F(sum(counts),len(counts))>=F(k-r,r+1)
                    prefix_checks+=1
                families+=1
    return families,prefix_checks


def three_rows():
    audited=balanced=0
    for k in range(2,16):
        for shape in templates(k):
            z,*pairs=shape
            x,y,u=[v-z for v in pairs]
            h=k-z
            T=offline(k,shape)
            actual=sum((window_two_cost(k,baseline(k,2,a),a,b,c,z)
                        for a,b,c in permutations(pairs)),F(0))/6
            numerator=3*h+F(y-4*u,3)+F(z,3)*sum(F(1,j+1) for j in (x,y,u))
            assert 2-actual/T>=numerator/T
            if x==y==u and z==k-2*x:
                a=z+x
                patterns=(sum(1<<i for i in s) for s in combinations(range(k),a))
                best=min(window_two_cost(k,m,a,a,a,z) for m in patterns)
                target=1+F((k-2*x)*x,(x+1)*(k+3*x))
                assert best/T==actual/T==target
                balanced+=1
            audited+=1
    return audited,balanced


if __name__=='__main__':
    print('Two-type states and exact first-prefix savings:',two_types(),flush=True)
    print('Batch improvement families and common-prefix checks:',batch_trials(),flush=True)
    print('Three-row inequalities and balanced optimal responses:',three_rows(),flush=True)
