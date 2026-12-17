"""Exact tests for the two supplements. Python 3.10+, no dependencies.
Run with python3 -I check_blocks.py. --write also regenerates the CSV witnesses.
All job indices start at zero. All permutations inside this code are reverse orders.
"""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,permutations
from pathlib import Path
import sys, csv

if not __debug__:
    raise SystemExit("Run without -O")
ROOT=Path(__file__).resolve().parent
R=F(9538995750196,2446821831881)

def cap_table(v,r):
    # D[i] is the largest integer bill (possibly negative) from which the
    # remaining thresholds i..n-1 can be met at r. sum(v) is enough at the end.
    n=len(v)
    limits=[(r.numerator*x)//r.denominator for x in v]
    D=[0]*n+[sum(v)]
    for i in range(n-1,-1,-1):
        D[i]=max(min(limits[i],D[j+1])-v[j] for j in range(i,n))
    return limits,D

def next_bids(v,limits,D,i,bill):
    return [j for j in range(i,len(v)) if bill+v[j]<=min(limits[i],D[j+1])]

def force_path(v,r,emit=False):
    limits,D=cap_table(v,r)
    i=bill=0
    path=[]
    rows=[]
    assert D[0]==0
    while i<len(v):
        js=next_bids(v,limits,D,i,bill)
        assert len(js)==1, (i,bill,js)
        j=js[0]
        path.append(j)
        rows.append((len(path),i,bill,D[i],len(js),j,bill+v[j],limits[i]-(bill+v[j])))
        bill+=v[j]
        i=j+1
    if emit:
        with (ROOT/'unique_bids.csv').open('w',newline='',encoding='utf-8') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow('step first_threshold_index incoming_bill largest_allowed_incoming choices bid_index next_bill threshold_slack_floor'.split())
            writer.writerows(rows)
    return tuple(path)

def direct_steps(v,order):
    """Evaluate every step with exact binary comparison, independently of the bids."""
    n=len(v)
    assert sorted(order)==list(range(n))
    used=[False]*n
    bill=0
    for k,j in enumerate(order,1):
        above=0
        best=sum(v)+1
        for h in reversed(range(n)):
            if used[h]:
                above+=v[h]
            elif above+v[h]<best:
                best=above+v[h]
                witness=h
        assert bill==above
        used[j]=True
        bill+=v[j]
        yield k,j,witness,bill,best

def level_bills(v,order):
    # Index j labels residual 2^j. A reverse prefix first reaches this
    # residual exactly when it encounters an index at least j.
    n=len(v)
    a=[None]*n
    t=bill=0
    for job in order:
        t+=1<<job
        bill+=v[job]
        for j in range((t-(1<<job)).bit_length(),t.bit_length()):
            a[j]=bill
    assert None not in a
    return a

def check_big(emit):
    v=[10**10]
    for _ in range(999):
        v.append(v[-1]+(v[-1]+49)//50)
    path=force_path(v,R,emit)
    assert len(path)==28
    print('Backward DP from the exact target. D[0] = 0. Exactly one continuation at each of 28 bids.')
    print('Unique zero-based bid indices',path)
    assert [i for i,x in enumerate(v) if x%R.denominator==0]==[528]
    paid=[sum(v[j] for j in path if j<=next(k for k in path if k>=i)) for i in range(len(v))]
    assert all(F(p,x)<=R for p,x in zip(paid,v))
    assert [j for j,x in enumerate(v) if F(paid[j],x)==R]==[528]
    assert path[11:13]==(527,563)
    print('Unique tight threshold 528. Bill',paid[528],'versus',v[528])
    first=tuple(path)+tuple(sorted(set(range(len(v)))-set(path),reverse=True))
    second=first[:13]+(0,)+first[13:-1]
    assert first[-1]==0 and first[13]!=second[13]
    for which,order in enumerate((first,second),1):
        rows=list(direct_steps(v,order))
        assert max(F(t,b) for _,_,_,t,b in rows)==R
        assert [k for k,j,h,t,b in rows if F(t,b)==R]==[13]
        levels=level_bills(v,order)
        assert max(F(t,x) for t,x in zip(levels,v))==R
        assert [i for i,x in enumerate(v) if F(levels[i],x)==R]==[528]
        print('Order',which, 'all 1000 steps and all 1000 fixed levels checked. Step 14 uses job',order[13])
    print('Longest shared forward suffix (zero-based identifiers)',tuple(reversed(path[:13])))
    if emit:
        with (ROOT/'two_orders.csv').open('w',newline='',encoding='utf-8') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['forward_position','first_job_index','second_job_index'])
            writer.writerows((i,a,b) for i,(a,b) in enumerate(zip(reversed(first),reversed(second)),1))
    # Control: a loose ratio must allow at least two first bids here.
    lim,d=cap_table(v,F(4))
    assert len(next_bids(v,lim,d,0,0))>1

def small_caps(v):
    n=len(v)
    # All paths and all continuation edges on optimal paths.
    paths=[]
    for a in range(1<<(n-1)):
        B=tuple(j for j in range(n-1) if a>>j&1)+(n-1,)
        bill=0
        start=0
        ratio=F()
        for j in B:
            bill+=v[j]
            ratio=max(ratio,F(bill,v[start]))
            start=j+1
        paths.append((ratio,B))
    r=min(t for t,_ in paths)
    winners={b for t,b in paths if t==r}
    limits,d=cap_table(v,r)
    def walk(i,bill,prefix):
        if i==n:
            yield prefix
        else:
            for j in next_bids(v,limits,d,i,bill):
                yield from walk(j+1,bill+v[j],prefix+(j,))
    assert set(walk(0,0,()))==winners
    return r

def permutations_cached(n):
    for order in permutations(range(n)):
        grouped={}
        g=-1
        for i in order:
            g=max(i,g)
            grouped.setdefault(g,[]).append(i)
        canonical=tuple(i for block in grouped.values() for i in sorted(block,reverse=True))
        def steps(seq):
            mask=0
            rows=[]
            for i in seq:
                rows.append((mask,mask+(1<<i)))
                mask+=1<<i
            return tuple(rows)
        a=steps(order)
        b=steps(canonical)
        records=tuple(a[k] for k,i in enumerate(order) if i in grouped)
        assert records==tuple(b[k] for k,i in enumerate(canonical) if i in grouped)
        yield order,a,b,records

def small():
    for ties in (False,True):
        num=count=improvements=unexpected=0
        for n in range(1,6 if ties else 7):
            perms=list(permutations_cached(n))
            lists=combinations_with_replacement(range(1,8),n) if ties else combinations(range(1,11),n)
            for v in lists:
                num+=1
                bid=small_caps(v)
                # Enumerate every subset with greater work. For fixed P and
                # added job, minimizing the denominator tests every comparator.
                totals=[sum(x for i,x in enumerate(v) if mask>>i&1) for mask in range(1<<n)]
                costs={(mask,mask+(1<<j)): F(totals[mask]+v[j],min(totals[mask+1:]))
                       for mask in range((1<<n)-1) for j in range(n) if not (mask>>j&1)}
                results={}
                for seq,a,b,leaders in perms:
                    x=max(map(costs.get,a))
                    y=max(map(costs.get,b))
                    z=max(map(costs.get,leaders))
                    assert z==y<=x
                    results[seq]=x
                    count+=1
                    improvements+=x>y
                    unexpected+=x>z
                if v in ((1,2),(2,3,6),(2,3,10)):
                    opt=min(results.values())
                    win=[k for k,r in results.items() if r==opt]
                    if v==(2,3,10):
                        assert bid==opt==F(3,2) and win==[(1,0,2)]
                        assert min(results[k] for k in ((2,1,0),(0,2,1),(1,2,0),(0,1,2)))==F(5,3)
                    if not ties:
                        print('Witness',v,'bidding',bid,'schedule',opt,'best reverse orders',win)
        print('Ties allowed' if ties else 'Strict prices',num,'lists,',count,
              'permutations,',improvements,'strict improvements. All normalized costs equal record maxima.')
        assert unexpected==improvements and improvements>0

if __name__=='__main__':
    check_big('--write' in sys.argv)
    small()
    print('PASS')
