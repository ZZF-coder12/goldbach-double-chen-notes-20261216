"""Independent finite checks of the clean four-factor to two-factor identity.

The large targets use only the stated central subinterval.  There is no
asymptotic inference.  All roots, congruences, products and counts are exact.
"""
from math import isqrt
from pathlib import Path
import csv
import numpy as np

def primes(limit):
    a = np.ones(limit+1, dtype=np.bool_)
    a[:2] = False
    for q in range(2, isqrt(limit)+1):
        if a[q]:
            a[q*q::q] = False
    return np.flatnonzero(a)

def split(start, stop, ps):
    """For [start,stop], compute the least prime divisor, Omega and squarefreeness."""
    n = stop-start+1
    factors = np.zeros(n, dtype=np.uint8)
    smallest = np.zeros(n, dtype=np.int64)
    free = np.ones(n, dtype=np.bool_)
    residual = np.arange(start, stop+1, dtype=np.int64)
    limit = isqrt(stop)
    for t in ps[:np.searchsorted(ps, min(n,limit), side='right')]:
        q = int(t)
        i = (-start) % q
        v = smallest[i::q]
        v[v == 0] = q
        residual[i::q] //= q
        factors[i::q] += 1
        d = q*q
        while d <= stop:
            j = (-start) % d
            free[j::d] = False
            residual[j::d] //= q
            factors[j::d] += 1
            d *= q
    qs = ps[(ps > n) & (ps <= limit)]
    idx = (-start) % qs
    qs = qs[idx < n]
    idx = idx[idx < n]
    np.floor_divide.at(residual,idx,qs)
    np.add.at(factors,idx,1)
    # Even when two large primes divide the same number, retain the first.
    if len(idx):
        unique,order = np.unique(idx,return_index=True)
        first = smallest[unique] == 0
        smallest[unique[first]] = qs[order[first]]
        d = qs*qs
        while len(d):
            j = (-start) % d
            hit = j < n
            np.floor_divide.at(residual,j[hit],qs[hit])
            np.add.at(factors,j[hit],1)
            free[j[hit]] = False
            use = d <= stop//qs
            d = d[use]*qs[use]
            qs = qs[use]
    extra = residual > 1
    factors[extra] += 1
    new = smallest == 0
    smallest[new] = residual[new]
    assert np.all(smallest > 1)
    return smallest,factors,free

def measure(n,lo,hi,ps):
    assert n % 6 in (0,4) and n//3 <= lo <= hi <= 2*n//3
    p = np.arange(lo,hi+1,dtype=np.int64)
    p0,_,_ = split(lo,hi,ps)
    a,ka,fa = split(lo+2,hi+2,ps)
    b,kb,fb = [x[::-1] for x in split(n-hi,n-lo,ps)]
    cut = 1
    while cut**12<=n:
        cut += 1
    prime = p0 == p
    x,y = p+2,n-p
    rough = prime & (a>=cut) & (b>=cut)
    coprime = np.gcd(x,y)==1
    clean = rough & fa & fb & coprime
    four = clean & (ka<=4) & (kb<=4)
    left,right = four & (ka>=3),four & (kb>=3)
    two = clean & (ka<=2) & (kb<=2)
    def direct(m,q):
        # A direct primality test of m/q, independent of Omega and squarefreeness.
        out = m==q
        ok = (q>=cut) & (m//q>q)
        rr,back = np.unique((m//q)[ok],return_inverse=True)
        rem = set(map(int,rr))
        if len(rem):
            cache = {r:isprime(r) for r in rem}
            out[ok] = np.array([cache[int(r)] for r in rr],dtype=np.bool_)[back]
        return out
    cand = np.flatnonzero(rough)
    gd = direct(x[cand],a[cand]) & direct(y[cand],b[cand])
    assert np.array_equal(two[cand],gd & coprime[cand])
    assert two.sum()+left.sum()+right.sum()-np.count_nonzero(left & right)==four.sum()
    return (n,lo,hi,cut,prime.sum(),rough.sum(),four.sum(),left.sum(),right.sum(),
            np.count_nonzero(left & right),two.sum(),gd.sum())

def isprime(n):
    if n < 2:return False
    if n%2==0:return n==2
    d=n-1
    s=0
    while not d%2:
        d//=2
        s+=1
    # Deterministic bases for the input range n < 341550071728321.
    assert n<341550071728321
    for a in (2,3,5,7,11,13,17):
        if a>=n:break
        t=pow(a,d,n)
        if t in (1,n-1):continue
        for _ in range(s-1):
            t=t*t%n
            if t==n-1:break
        else:return False
    return True

def main():
    cases=[(n,n//3,2*n//3) for n in (600000,600004,1200000,1200004,3000000,3000004)]
    for q in (5,7,11,13):
        for d in (-3,-1,3,5):
            n=q**12 + d
            cases.append((n,n//2-120000,n//2+119999))
    ps=primes(isqrt(max(n for n,_,_ in cases)))
    with Path(__file__).with_name('layer_counts.csv').open('w',newline='',encoding='utf8') as f:
        out=csv.writer(f)
        out.writerow(('N','lo','hi','cut','central_primes','rough','clean4','left34',
                      'right34','both34','clean2','original_good'))
        for t in cases:
            record=measure(*t,ps)
            out.writerow(record)
            print(*(int(x) for x in record),flush=True)
if __name__=='__main__':main()
