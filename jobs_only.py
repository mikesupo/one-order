"""S.A.I.L. | Michael S. Moniz | integral scaling and auxiliary construction.
Input is a list of (demand, weight) pairs. No delivery data are accepted.
The integral scaling, mass and menu routines are from Factor Four v0.3.
"""
from math import lcm
from fractions import Fraction

def integral(values):
    if not all(isinstance(v,(int,Fraction)) and v>=0 for v in values):
        raise ValueError("Use nonnegative integers or Fraction values")
    denominator=lcm(*(v.denominator for v in values))
    return [int(v*denominator) for v in values],denominator

def mass(lst,mask):
    return sum(x for i,x in enumerate(lst) if (mask>>i)&1)

def menu(a,w,D):
    n=len(a)
    for H in sorted({0,*w}):
        # cost -> (consumption, mask). Keep just one maximizer at each cost.
        T={0:(0,0)}
        for j,(amount,weight) in enumerate(zip(a,w)):
            if weight>H: continue
            label=(weight*(n+1)*D+H-1)//H if H else 0
            for v,(used,mask) in list(T.items()):
                key=v+label
                if key not in T or T[key][0]<used+amount:
                    T[key]=(used+amount,mask|(1<<j))
            assert len(T)<=1+n*(n+1)*D
        for used,mask in T.values():
            yield used,mass(w,mask),mask


def construct(jobs):
    """Return the fixed order, partial unions and number of strict expansions."""
    n=len(jobs)
    if not n:return (),[0],0
    a,_=integral([j[0] for j in jobs])
    w,_=integral([j[1] for j in jobs])
    D=8*n*(n+1)
    rows=tuple(menu(a,w,D))
    P=0
    chain=[P]
    for t in range(1,n+1):
        old=mass(a,P)
        if old==sum(a):break
        x=min(price for amount,price,_ in rows if amount>old)
        _,_,mask=min(((-amount,price,mask) for amount,price,mask in rows
                      if amount>old and (t+1)*price<=(2*t+3)*x))
        P |= mask
        assert mass(a,P)>old
        chain.append(P)
    assert mass(a,P)==sum(a)
    steps=len(chain)-1
    chain += [P]*(n-steps)
    order=tuple(sorted(range(n),key=lambda j:(sum((p>>j)&1 for p in chain),j)))
    return order,chain,steps

def schedule(jobs):
    return construct(jobs)[0]

if __name__=='__main__':
    print(schedule([(2,2),(3,4),(4,9)]))
