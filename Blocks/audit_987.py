"""Position 987 of the 1,000-job instance, counted from one in forward order.

Run with Python 3.10+ and assertions enabled. Optional --write emits
position_987.csv. No input data files or external packages are needed.
All identifiers are zero-based. All bills and thresholds are integers.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import csv
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
NUM, DEN = 9538995750196, 2446821831881
BIDS = (67,122,171,216,259,300,340,379,417,454,491,527,563,
        598,633,667,701,734,766,798,829,859,888,916,942,966,986,999)

class Prefix:
    """At each tree node, store the bill for matching the current bits and
    the cheapest bill of a strictly larger binary word on this interval.
    Larger words either increase the high half, or match it and increase
    the low half. Empty leaves have no strictly larger word.
    """
    def __init__(self,weights):
        n=len(weights)
        self.width = 1 << (n-1).bit_length()
        self.match = [0]*(2*self.width)
        self.inf = sum(weights)+1
        self.up = [self.inf]*(2*self.width)
        self.up[self.width:self.width+n] = weights
        for k in range(self.width-1,0,-1):
            self.up[k]=min(self.up[2*k],self.up[2*k+1])

    def add(self,j,v):
        k=self.width+j
        assert self.up[k]==v
        self.match[k]=v
        self.up[k]=self.inf
        k//=2
        while k:
            lo=2*k
            hi=lo+1
            self.match[k]=self.match[hi]+self.match[lo]
            self.up[k]=min(self.up[hi],self.match[hi]+self.up[lo])
            k//=2

def self_test():
    # Directly enumerate all improving masks, including tied weights.
    count=0
    for n in range(1,7):
        for v in product((1,4),repeat=n):
            totals=[sum(x for i,x in enumerate(v) if m>>i&1) for m in range(1<<n)]
            for m in range(2**n-1):
                tree=Prefix(v)
                for j in range(n):
                    if m>>j&1:
                        tree.add(j,v[j])
                assert tree.match[1]==totals[m]
                assert tree.up[1]==min(totals[m+1:])
                count+=1
    print('Tree queries checked against all larger binary words:',count)

def unique_path(v):
    # The path in BIDS is feasible. Check that a distinct path cannot arrive.
    # Keep minimum bills per next-uncovered threshold, separately for paths
    # agreeing with BIDS so far and paths which have already departed.
    n=len(v)
    choice=dict(zip([0]+[i+1 for i in BIDS[:-1]],BIDS))
    cap=[NUM*x//DEN for x in v]
    a=[None]*(n+1)
    b=[None]*(n+1)
    a[0]=0
    for i in range(n):
        for layer in (a,b):
            if layer[i] is None:continue
            for j in range(i,n):
                s=layer[i]+v[j]
                if s>cap[i]:break
                dst=a if layer is a and j==choice[i] else b
                if dst[j+1] is None or dst[j+1]>s:
                    dst[j+1]=s
    assert a[n]==sum(v[j] for j in BIDS) and b[n] is None
    assert sum(v[j] for j in BIDS[:13])*DEN==NUM*v[528]

def verify(v,rev):
    n=len(v)
    assert sorted(rev)==list(range(n))
    tree=Prefix(v)
    bill=work=0
    steps,levels=[],[]
    headroom=[]
    for k,j in enumerate(rev,1):
        bill+=v[j]
        price=tree.up[1]
        assert DEN*bill<=NUM*price
        if DEN*bill==NUM*price:steps.append(k)
        if k>13:headroom.append((NUM*price//DEN-bill,k))
        # Binary work before and after identifies exactly the fixed levels crossed.
        nxt=work+(1<<j)
        for t in range(work.bit_length(),nxt.bit_length()):
            assert DEN*bill<=NUM*v[t]
            if DEN*bill==NUM*v[t]:levels.append(t)
        work=nxt
        tree.add(j,v[j])
    assert work==(1<<n)-1 and tree.match[1]==sum(v)
    assert steps==[13] and levels==[528]
    return min(headroom)

def main(write):
    self_test()
    n=1000
    v=[10**10]
    for _ in range(n-1):
        v.append((51*v[-1]+49)//50)
    assert all(0<a<b for a,b in zip(v,v[1:]))
    unique_path(v)
    print('Unique bid path at R*. Its first 13 bids saturate threshold 528.')
    base=list(BIDS)+sorted(set(range(n))-set(BIDS),reverse=True)
    limit=NUM*v[599]//DEN-sum(v[j] for j in BIDS[:15])
    assert BIDS[12:15]==(563,598,633)
    assert limit==2594374907879 and v[280]<=limit<v[281]
    assert verify(v,base)==(limit,15)
    print('Minimum headroom after step 13:',limit,'at step 15, fixed threshold 599')
    print('v[280] =',v[280],', v[281] =',v[281])
    rows=[]
    candidates=[]
    for x in range(n):
        if x in BIDS[:13]:
            reason='already in the forced ending'
        elif x>563 and x!=598:
            reason='would change the next record'
        elif x!=598 and v[x]>limit:
            reason='exceeds the allowance at threshold 599'
            assert DEN*(sum(v[j] for j in BIDS[:15])+v[x])>NUM*v[599]
        else:
            reason='attained'
            rev=base[:13]+[x]+[i for i in base[13:] if i!=x]
            assert rev[::-1][986]==x
            verify(v,rev)
            candidates.append(x)
        rows.append([x,v[x],reason])
    excluded_early={67,122,171,216,259}
    assert set(candidates)==({598}|(set(range(281))-excluded_early))
    assert len(candidates)==277
    for label in sorted(set(row[2] for row in rows)):
        print(label, sum(row[2]==label for row in rows))
    print('277 witnesses. Each passes 1000 reverse steps and 1000 fixed levels.')
    print('Only reverse step 13 and fixed level 528 are tight in each witness.')
    print('The remaining 723 jobs are excluded for every optimal schedule.')
    if write:
        with Path(__file__).with_name('position_987.csv').open('w',newline='',encoding='utf-8') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['job_index','weight','forward_position_987'])
            writer.writerows(rows)
    print('PASS')

if __name__=='__main__':
    main('--write' in sys.argv)
