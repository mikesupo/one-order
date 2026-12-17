"""S.A.I.L. / Michael S. Moniz / finite-job construction.
A small finite implementation. The worst-case polynomial has high degree.
Mask bits always use the input order. No capacity or cost function is read.
"""
from bisect import bisect_right
from fractions import Fraction
from jobs_only import menu, mass, integral

def cube_parameter(n):
    k=8
    while k**3<n:
        k+=1
    return k

def prepare(jobs):
    a=integral([u for u,_ in jobs])[0]
    w=integral([v for _,v in jobs])[0]
    k=cube_parameter(len(a))
    den=144*k*k
    best={0:(0,0)}
    for amount,price,mask in menu(a,w,8*den):
        if price not in best or (amount,-mask)>best[price]:
            best[price]=(amount,-mask)
    rows=[]
    for cost,(amount,minus) in sorted(best.items()):
        if not rows or amount>rows[-1][1]:
            rows.append((cost,amount,-minus))
    assert rows[0][0]==0 and rows[-1][1]==sum(a)
    return a,w,rows,den

def routes(a,w,rows,R,extended):
    """Least retained total weight per attained record. None means a failed scan.
    R is the price-list guarantee before the rounding loss. A record may retain
    a set that covers additional records. Every proposal is checked by cost.
    """
    n=len(a)
    p,q=R.numerator,R.denominator
    qty=[u for _,u,_ in rows]
    L=len(rows)
    order=sorted(range(n),key=lambda j:(w[j],j))
    def reach(V):
        return bisect_right(qty,mass(a,V))-1
    def push(path,block):
        P=path[-1]
        if not block & ~P:
            return path
        f=reach(P)+1
        V=P|block
        if f<L and q*mass(w,V)>p*rows[f][0]:
            return None
        return path+(V,)
    best=[None]*L
    best[0]=(0,(rows[0][2],))
    def offer(i,path):
        if path is None:return
        V=path[-1]
        cost=mass(w,V)
        for t in range(i+1,reach(V)+1):
            if best[t] is None or cost<best[t][0]:
                best[t]=(cost,path)
    for i in range(L-1):
        if best[-1] is not None:break
        if best[i] is None:continue
        base=best[i][1]
        # When the entry already covers a later record, propagate it for free.
        offer(i,base)
        for _,_,Y in rows[i+1:]:
            offer(i,push(base,Y))
        if not extended:continue
        # Start from the stored entry with an optional intermediate row Z.
        # Never replace this local path while completing its next two blocks.
        for z in range(i,L):
            path=base if z==i else push(base,rows[z][2])
            if path is None:continue
            P=path[-1]
            for _,_,Y in rows[z+1:]:
                T=Y & ~P
                offer(i,push(path,Y))
                # One job plus a target row covers the exchange alternative.
                # Here Y plays the role of the middle row A in that case.
                for j in range(n):
                    offer(i,push(path,Y|(1<<j)))
                small=0
                for j in order:
                    bit=1<<j
                    if not T & bit:continue
                    small|=bit
                    for cut in (bit,small):
                        tmp=push(path,T & ~cut)
                        if tmp is not None:
                            offer(i,push(tmp,cut))
    return None if best[-1] is None else best[-1][1]

def order_from(path,n):
    return tuple(sorted(range(n),key=lambda j:(sum((P>>j)&1 for P in path),j)))

def solve(jobs,*,force_extended=False):
    """Return permutation, nested masks, exact certified coefficient and search mode."""
    a,w,rows,D=prepare(jobs)
    R=4-Fraction(1,D)
    path=None if force_extended else routes(a,w,rows,R,False)
    how="direct"
    if path is None:
        how="extended"
        path=routes(a,w,rows,R,True)
    if path is None:raise ArithmeticError("No path reached the final record")
    return order_from(path,len(a)),path,R*(1+Fraction(1,8*D)),how

def schedule(jobs):
    return solve(jobs)[0]

if __name__=="__main__":
    print(solve([(2,2),(3,4),(4,9)]))
