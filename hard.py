"""Exact certificates for the geometric-price lower bound. No floating point."""
from fractions import Fraction

def prices(k):
    # A slight integer perturbation of geometric spacing. Not a theorem about
    # every k. Each finite instance is certified against its printed target.
    v = [10**10]
    for _ in range(k**3-1):
        v.append(v[-1] + (2*v[-1]+k*k-1)//(k*k))
    return v

def feasible(v, ratio):
    """Return a feasible increasing list of indices, or the first blocked index.
    For j>=0, cost[j+1] is the least total bill of a legal path ending at j.
    An earlier endpoint that failed stays infeasible as the candidate increases.
    """
    p,q=ratio.numerator,ratio.denominator
    assert v and v[0]>0 and all(a<b for a,b in zip(v,v[1:]))
    cost=[0]
    previous=[]
    i=0
    for j,t in enumerate(v):
        while i<=j and q*(cost[i]+t)>p*v[i]:
            i+=1
        if i>j:
            # Check the full failing column, independent of the pointer.
            assert all(q*(cost[z]+t)>p*v[z] for z in range(j+1))
            return None,j
        previous.append(i-1)
        cost.append(cost[i]+t)
        assert cost[-1]>cost[-2]
    bids=[]
    j=len(v)-1
    while j>=0:
        bids.append(j)
        j=previous[j]
    bids=bids[::-1]
    prefix=0
    prev=-1
    for j in bids:
        prefix+=v[j]
        assert q*prefix<=p*v[prev+1]
        prev=j
    return bids,None

def slow_feasible(v,ratio):
    p,q=ratio.numerator,ratio.denominator
    cost=[0]
    for j,b in enumerate(v):
        choices=[c+b for c,t in zip(cost,v) if q*(c+b)<=p*t]
        if not choices:return None,j
        cost.append(min(choices))
    return cost[-1],None

def jobs(k):
    # Materialize only for small k. Demand j requires j+1 bits.
    for j,p in enumerate(prices(k)):
        yield 1<<j,p

if __name__=="__main__":
    for k in (4,8,16,32,50,64):
        v=prices(k)
        R=4-Fraction(13,k*k)
        ok,j=feasible(v,R)
        print(k,len(v),str(R),float(R),j, 'failed' if ok is None else 'passed',v[-1].bit_length())
