"""Check sections 8-10 using only exact integers and fractions.
Run with python3 -B exact_1000.py in this directory. No search for the
candidate is needed. --write regenerates the two optional CSV witnesses.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import csv
import sys
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")
R = F(9538995750196, 2446821831881)
TARGET = F(97463, 25000)
B = (67,122,171,216,259,300,340,379,417,454,491,527,563,598,
     633,667,701,734,766,798,829,859,888,916,942,966,986,999)

def instance():
    v = [10**10]
    for _ in range(999):
        v.append((51*v[-1]+49)//50)
    return v

def columns(v, r, strict):
    """Quadratic scan over all earlier endpoints, no moving pointer."""
    p,q = r.numerator,r.denominator
    C = [0]
    for price in v:
        choices = []
        for i,c in enumerate(C):
            difference = q*(c+price)-p*v[i]
            if difference < 0 or (not strict and difference == 0):
                choices.append(c+price)
        if not choices:
            return len(C),C  # one-based first failure
        C.append(min(choices))
    return None,C

def payments(v, path):
    assert path[-1] == len(v)-1 and tuple(sorted(set(path))) == path and path[0]>=0
    k = 0
    total = 0
    out = []
    for i in path:
        total += v[i]
        out.append((k,i,v[k],v[i],total,F(total,v[k])))
        k = i+1
    return out

def reverse(v,path):
    return list(path)+sorted(set(range(len(v)))-set(path),reverse=True)

def steps(v,path,brute=False):
    """Return each reverse step and the true lightest set of larger work.
    Each such competitor has a highest differing index h absent from P.
    The cheapest with this h keeps P above h and drops everything below.
    """
    n = len(v)
    bill = mask = 0
    out = []
    if brute:
        weights = [sum(w for i,w in enumerate(v) if (m>>i)&1) for m in range(1<<n)]
    for j in reverse(v,path):
        best = sum(v)+1
        high = 0
        for h in range(n-1,-1,-1):
            if mask >> h & 1:
                high += v[h]
            elif high+v[h] < best:
                best,which = high+v[h],h
        assert high == bill
        if brute:
            assert min(weights[mask+1:]) == best
        bill += v[j]
        out.append((len(out)+1,j,bill,which,best,F(bill,best)))
        mask |= 1<<j
    assert mask == (1<<n)-1
    return out

def deliveries(v,order):
    """All dates are finite. The one long gap may depend on the order."""
    p,q = TARGET.numerator,TARGET.denominator
    n,W = len(v),sum(v)
    assert sorted(order) == list(range(n))
    H = (1<<n)-1
    levels = [H-(1<<j) for j in reversed(range(n))]+[H]
    supplies = tuple(b-a for a,b in zip([0]+levels, levels))
    assert len(supplies)==n+1 and min(supplies)>0 and sum(supplies)==H
    previous = -1
    weight = 0
    for i in reversed(order):
        weight += v[i]
        if i>previous:
            j = previous+1
            if q*weight > p*v[j]:
                break
            previous = i
    else:
        raise AssertionError("No violated cut")
    dates=[0]
    for level in levels[:-1]:
        dates.append(dates[-1]+(100000*n*W if level==H-(1<<j) else 1))
    def cost(perm):
        t = done = value = 0
        for i in perm:
            done += 1<<i
            while levels[t] < done:
                t += 1
            value += v[i]*dates[t]
        return value
    challenger = [i for i in range(n) if i!=j]+[j]
    assert q*cost(order) > p*cost(challenger) > 0
    return supplies

def check_small():
    tested = legal = weak = equal = 0
    for n in range(1,7):
        for v in combinations(range(1,11),n):
            for mask in range(1<<(n-1)):
                path = tuple(i for i in range(n-1) if (mask>>i)&1)+(n-1,)
                rows = payments(v,path)
                r = max(row[-1] for row in rows)
                assert columns(v,r,False)[0] is None
                # Test every subset explicitly to check the highest-bit shortcut.
                sched = max(row[-1] for row in steps(v,path,brute=True))
                tested += 1
                if sched==r:
                    equal += 1
                if all(r*(v[i+1]-v[i])<=bill for _,i,_,_,bill,_ in rows[:-1]):
                    assert sched==r
                    legal += 1
                    weak += any(r*(v[i+1]-v[i])>v[i] for i in path[:-1])
    print(f"Small checks: {tested} paths, {legal} meet the cumulative condition, "
          f"{weak} of them need the weaker test, {equal} have equal ratios overall.")
    v=(2,3,6)
    paths = [(2,),(0,2),(1,2),(0,1,2)]
    assert min(max(t[-1] for t in payments(v,b)) for b in paths)==F(3,2)
    from itertools import permutations
    costs = [max(t[-1] for t in steps(v,b,True)) for b in permutations(range(3))]
    assert costs == [F(11,6),F(8,3),F(11,6),F(9,5),F(3),F(3)]
    print("Counterexample (2,3,6): best bidding 3/2, best scheduling 9/5.")

def save(name,labels,data):
    with Path(__file__).with_name(name).open('w',newline='',encoding='utf-8') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(labels.split())
        w.writerows(data)

def main():
    v = instance()
    assert all(4*(b-a)<=a for a,b in zip(v,v[1:]))
    bills = payments(v,B)
    assert max(bills,key=lambda row:row[-1])[-1]==R
    assert [row[:2] for row in bills if row[-1]==R]==[(528,563)]
    assert F('3.898524858')<R<F('3.898524866') and TARGET<R<4
    print(f"Exact ratio {R}. A path of {len(B)} bids attains it at zero-based threshold 528, bid 563.")
    for r,strict,expected in ((R,True,1000),(R,False,None),(TARGET,False,967),(F(387,100),False,749)):
        fail,C = columns(v,r,strict)
        assert fail==expected
        print("All predecessors", "<" if strict else "<=",r,"first blocked position (one-based)",fail)
    full = steps(v,B)
    assert max(row[-1] for row in full)==R
    print("All 1000 reverse steps verified by minimum improving subset weight.")
    print("Tight steps (one-based):",[s[0] for s in full if s[-1]==R])
    if '--write' in sys.argv:
        save('bids.csv','first_threshold_index bid_index first_threshold bid running_bill ratio',bills)
        save('schedule.csv','reverse_step job_index running_weight first_difference_index minimum_improving_weight ratio',full)
    rng=Random(1904)
    orders=[list(range(1000)),list(reversed(range(1000))),reverse(v,B)[::-1]]
    orders.extend(rng.sample(range(1000),1000) for _ in range(32))
    assert len(set(deliveries(v,order) for order in orders))==1
    print("Fixed 1001 supplies, 35 orders including the optimum, all above 97463/25000 by direct completion costs.")
    check_small()
    print('PASS')

if __name__=='__main__':
    main()
