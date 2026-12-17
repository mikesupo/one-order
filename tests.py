"""Exact adversarial tests for the finite-job construction. Exponential loops are test oracles only."""
from itertools import combinations_with_replacement, permutations, accumulate
from fractions import Fraction as F
from random import Random
from bisect import bisect_right
from finite_jobs import solve,prepare,order_from,routes
from hard import feasible,slow_feasible,prices

def sums(xs):
    s=[0]
    for x in xs:s+=[t+x for t in s]
    return s

def verify(a,w,rows,D,order,path,rho):
    assert sorted(order)==list(range(len(a)))
    assert all(p&~q==0 for p,q in zip(path,path[1:]))
    aa,ww=sums(a),sums(w)
    assert aa[path[-1]]==sum(a)
    levels=[z[0] for z in rows]
    target=[z[1] for z in rows]
    pre=list(accumulate(a[j] for j in order))
    for need,opt in zip(aa,ww):
        idx=bisect_right(levels,(8*D+1)*opt//(8*D))-1
        assert target[idx]>=need
        wait=sum(w[j] for j,q in zip(order,pre) if q>sum(a)-need)
        hit=next(p for p in path if aa[p]>=need)
        assert wait<=ww[hit] and ww[hit]*rho.denominator<=opt*rho.numerator
    return len(aa)

def test_orders():
    rng=Random(187903)
    kinds=[(0,0),(3,0),(0,5),(2,1),(1,9),(3,2),(6,7)]
    total=jobs=both=0
    def cases():
        for n in range(6):
            yield from combinations_with_replacement(kinds,n)
        for z in range(500):
            n=rng.randint(1,8)
            if z%4==0:yield [(F(rng.randint(0,41),rng.randint(1,12)),F(rng.randint(0,102),rng.randint(1,17))) for _ in range(n)]
            elif z%4==1:yield [(rng.randint(0,9),10**35+rng.randint(0,100)) for _ in range(n)]
            elif z%4==2:yield [(1<<i,rng.randint(0,500)) for i in range(n)]
            else:yield [(rng.randint(0,30),rng.randint(0,15)) for _ in range(n)]
    for case in cases():
        a,w,rows,D=prepare(case)
        for force in ([False,True] if len(case)<=5 and len(rows)<=16 else [False]):
            order,path,rho,how=solve(case,force_extended=force)
            assert rho<=4-F(1,2*D)
            total+=verify(a,w,rows,D,order,path,rho)
            both+=force
        jobs+=1
    print('Job lists',jobs,'additional forced extended scans',both,'subset comparisons',total)
    # The exact optimum at demand 9 is 40000000002. Force strict rounding loss.
    a,w,rows,D=prepare([(1,2*10**10),(2,2*10**10+1),(8,2*10**10+2)])
    val=next(p for p,s,_ in rows if s>=9)
    assert val==4*10**10+3
    print('Strict compression example',val,'vs',4*10**10+2)
    a,w,rows,D=prepare([(10,6),(14,17),(11,15),(3,10),(6,17)])
    assert routes(a,w,rows,F(3,2),False) is None
    path=routes(a,w,rows,F(3,2),True)
    assert path is not None
    verify(a,w,rows,D,order_from(path,5),path,F(3,2))
    print('Stress test at 3/2: direct scan stalls, extended reaches',path)

def bid_value(v):
    best=None
    for mask in range(1<<(len(v)-1)):
        cost=0
        first=0
        ratio=F(0)
        for j,w in enumerate(v):
            if j==len(v)-1 or mask>>j&1:
                cost+=w
                ratio=max(ratio,F(cost,v[first]))
                first=j+1
        if best is None or ratio<best:best=ratio
    return best

def test_lower():
    rng=Random(98351)
    nlists=0
    for n in range(1,9):
        for _ in range(36):
            v=sorted(rng.sample(range(1,150),n))
            r=bid_value(v)
            for ratio,legal in [(r,True),(r-F(1,10**6),False)]:
                fast=feasible(v,ratio)
                assert fast[1]==slow_feasible(v,ratio)[1] and (fast[0] is not None)==legal
            nlists+=1
    print('Bidding DP vs exhaustive thresholds',nlists,'at optimum and just below')
    count=0
    for n in range(1,7):
        for _ in range(12):
            v=sorted(rng.sample(range(1,90),n))
            opt=bid_value(v)
            least=None
            for perm in permutations(range(n)):
                records=[]
                cost=0
                ratios=[0]*n
                for j in reversed(perm):
                    cost+=v[j]
                    if not records or records[-1]<j:
                        for s in range(0 if not records else records[-1]+1,j+1):
                            ratios[s]=F(cost,v[s])
                            # Compare actual prefix waiting weight against the record proof.
                            budget=(1<<n)-1-(1<<s)
                            left=sum(v)
                            for l in perm:
                                if budget<(1<<l):break
                                budget-=1<<l
                                left-=v[l]
                            assert left==cost
                        records.append(j)
                assert max(ratios)>=opt
                if least is None or max(ratios)<least:least=max(ratios)
                count+=1
            assert least==opt
    print('Lower transfer checked against',count,'job orders across 72 lists')
    for k in (4,8,10,16,32,50,64):
        v=prices(k)
        low=4-F(13,k*k)
        bids,j=feasible(v,low)
        assert bids is None and feasible(v,F(4))[0] is not None
        if k<=10:assert j==slow_feasible(v,low)[1]
        print(f'Hard family: n={len(v)}, R={low}, first unreachable price number={j+1} (one-based)')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    test_orders()
    test_lower()
    print('Finite-job checks passed')
