"""Exact lower-bound demonstration with delivery quantities known in advance.
Verify the 1,000-job target with the quadratic recurrence, then construct an
explicit choice of delivery dates against any supplied order. No floating point.
"""
from fractions import Fraction
from hard import prices, slow_feasible

def example(order):
    v=prices(10)
    n=len(v)
    assert sorted(order)==list(range(n))
    W=sum(v)
    total=(1<<n)-1
    # Before the order is known, fix the increasing capacities and final fill.
    levels=[total-(1<<j) for j in range(n-1,-1,-1)]+[total]
    quantities=[y-x for x,y in zip([0]+levels,levels)]
    assert min(quantities)>0 and sum(quantities)==total
    # Freeze every other gap at one. Choose this common length in advance too.
    long=400*n*W
    waiting=0
    last=-1
    found=None
    for i in reversed(order):
        waiting+=v[i]
        if i>last:
            if 100*waiting>387*v[last+1]:
                found=last+1
                break
            last=i
    assert found is not None
    j=found
    dates=[0]
    for end in levels[:-1]:
        dates.append(dates[-1]+(long if end==total-(1<<j) else 1))
    def cost(sequence):
        res=used=d=0
        for job in sequence:
            used+=1<<job
            while levels[d]<used:
                d+=1
            res+=v[job]*dates[d]
        return res
    comparator=[x for x in range(n) if x!=j]+[j]
    us,them=cost(order),cost(comparator)
    assert 100*us>387*them>0
    return quantities,dates,j,us,them

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    first=slow_feasible(prices(10),Fraction(387,100))
    assert first==(None,748)
    print('Quadratic all-predecessor recurrence, first blocked endpoint (one-based)',first[1]+1)
    from random import Random
    rng=Random(1904)
    n=1000
    orders=[list(range(n)),list(reversed(range(n)))]+[rng.sample(range(n),n) for _ in range(32)]
    same=None
    for order in orders:
        q,d,j,u,v=example(order)
        if same is not None:assert q==same
        same=q
        assert len(q)==len(d)==1001
    print('Fixed 1001 delivery quantities,',len(orders),'sample orders checked by direct completion times')
    print('Every tested cost exceeded 387/100 times the supplied comparator cost.')
