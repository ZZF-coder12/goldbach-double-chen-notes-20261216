from math import isqrt
from pathlib import Path
from csv import writer
import numpy as np

targets = [500002, 600000, 12000004, 4**12-4, 4**12, 4**12+2,
           18000000, 18000004, 24000000, 24000004, 30000000, 30000004,
           36000000, 36000004, 42000000, 42000004, 48000000, 48000004]
limit = 2 * max(targets) // 3 + 2
sp = np.arange(limit+1, dtype=np.int32)
for q in range(2, isqrt(limit)+1):
    if sp[q] == q:
        part = sp[q*q::q]
        np.minimum(part,q,out=part)

def marks_for(n,m,base):
    cutoff = max(j for j in range(1,30) if j**12<=n)
    hi = max(j for j in range(2,isqrt(n)+1) if j**24<n**11)
    a = sp[m]
    r = m//a
    b = sp[r]
    bad = r//b>1
    ok = (m==a) | ((b==r)&(a<b)&(a>cutoff))
    k = np.zeros_like(m)
    counts = np.zeros(hi+1,dtype=np.int64)
    last = np.zeros_like(m)
    x = m.copy()
    repeated = np.zeros_like(m, dtype=bool)
    while (x>1).any():
        d = sp[x]
        marked = (d!=last)&(d>cutoff)&(d<=hi)
        counts += np.bincount(d[marked & base],minlength=hi+1)
        k += marked
        repeated |= (d==last)&(d>cutoff)
        last = d
        x //= d
    if n>=4**12:
        assert np.all((k<=1)|~ok)
    assert np.all((a<=cutoff)|(k>1)|ok|repeated)
    assert counts.sum() == k[base].sum()
    cube = max(j for j in range(1,hi+1) if j**3<=n)
    inner = counts[:cube+1]
    inner2 = min(int(inner.sum()),2*int(inner.sum()-inner.max()))
    t = r//b
    tail = (b>cube)&bad
    assert np.all(~tail | ((a<=cube)&(b<=t)&(sp[t]==t)))
    cube_pass = (b>cube)|(a==m)
    min_cut = max(j for j in range(1,hi+1) if j**36 <= n**11)
    min_pass = (b>min_cut)|(a==m)
    assert np.all(~(bad & min_pass & base) | ((b<=t)&(sp[t]==t)))
    assert np.all((~bad) | (~(base & (b>hi))))
    return a, a>cutoff, bad, ok, a.astype(np.int64)*b, k, int(counts.sum()), int(counts.max()), inner2, cube_pass, min_pass

def table(n):
    assert n%6 in (0,4)
    p=np.arange(n//3,2*n//3+1,dtype=np.int32)
    p=p[p==sp[p]]
    z = max(i for i in range(1,30) if i**12<=n)
    base=(sp[p+2]>z)&(sp[n-p]>z)
    a,sa,l,gl,d,kl,sl,ml,il,cl,xl = marks_for(n,p+2,base)
    b,sb,r,gr,e,kr,sr,mr,ir,cr,xr = marks_for(n,n-p,base)
    assert np.all(base==(sa & sb))
    good = (gl&gr).sum()
    short = base & l & r & (np.gcd(d,e)==1) & (d*e<=isqrt(n))
    loss = base.astype(np.int32) - (base & l) - (base & r)
    adjusted = loss+short
    def block(label,values):
        return int(np.maximum(np.bincount(label,weights=values),0).sum())
    u = max(i for i in range(1,1000) if i**6<=n)
    coarse = 2*(a<=u)+(b<=u)
    binary = (kl<=1).astype(int)
    bp = (base & (kl<=1) & (kr<=1)).sum()
    assert adjusted.sum()<=block(coarse,adjusted)<=int((base&~l&~r).sum())
    best2 = int(2*base.sum())-min(sl,2*(sl-ml))-min(sr,2*(sr-mr))
    assert best2 <= 2*bp
    balance = int(loss[kl<=1].sum())
    selected = base & cl & cr
    cube_loss = int((selected&l&r).sum())
    cube_net = int(loss[selected].sum())
    sq = int((base & ~l & ~r).sum()) - int(good)
    smallest_net = int(loss[xl & xr].sum())
    assert 0<=sq<=2*isqrt(n)
    assert cube_net + cube_loss == good + sq
    assert smallest_net <= cube_net <= good + sq
    if n>=4**12:
        assert good<=bp<=good+2*(n//z)
        assert good<=balance+(n//z)
        assert balance<=block(binary,loss)
    return [n,int(base.sum()),int(adjusted.sum()),block(coarse,loss),block(coarse,adjusted),
            block(binary,loss),int(bp),int(good),int(bp-good),balance,sl,ml,sr,mr,best2/2,
            int(base.sum())-(il+ir)/2,int(selected.sum()),int((selected&l).sum()),int((selected&r).sum()),
            cube_loss,cube_net,sq,smallest_net]

with Path(__file__).with_name('band_counts.csv').open('w',newline='',encoding='utf-8') as out:
    w=writer(out)
    w.writerow(['N','base','shortSum','four_blocks','four_blocks_short','left_two_blocks','bandPass','good','bandPass_minus_good',
                'leftBalance','sum_left','max_left','sum_right','max_right','best_linear',
                'inner_linear_before_tail','cube_selected','cube_left','cube_right','cube_overlap',
                'cube_net','squares','cut11_36_net'])
    for n in targets:
        data=table(n)
        print(*data,flush=True)
        w.writerow(data)
