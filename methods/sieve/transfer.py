"""Rational lower bounds for one-sided Chen and a transfer through A mod d.
No Lean proof, web access, external packages, or floating point tests.
"""
from fractions import Fraction as Q
H=10**14

def up(a,b):
    return (a+b-1)//b

def functions(n):
    # f and F divided by 2 exp(gamma). Bounds for each [i/n,(i+1)/n].
    m=7*n
    ul=[0]*m; uu=[0]*m; ll=[0]*m; lu=[0]*m
    Flo=Fhi=H*n
    flo=fhi=0
    for i in range(1,m):
        ul[i]=Flo//(i+1)
        ll[i]=flo//(i+1)
        if i>=3*n:
            Flo+=ll[i-n]
            Fhi+=lu[i-n]
        if i>=2*n:
            flo+=ul[i-n]
            fhi+=uu[i-n]
        uu[i]=up(Fhi,i)
        lu[i]=up(fhi,i)
    return ll,uu

def harmonic(n):
    a=[0]
    for j in range(1,8*n+1):a.append(a[-1]+H//j)
    return a

def source(n,m,ll,uu,h):
    # a=1/12, U=theta/a=m/n. Chen subtracts half a single-prime sum
    # over 1 <= u <= 4 and half the switched triple sum.
    base=ll[m]
    single=sum(up(uu[i],m-i-1) for i in range(m-4*n,m-n))
    triple=0
    for i in range(n,4*n):
        # log((8n-i)/(4n)) <= sum_{k=4n}^{8n-i-1} 1/k
        loghi=h[8*n-i-1]-h[4*n-1]+4*n-i
        triple+=up(loghi*12*n,i*(12*n-i))
    return base,up(single,2),up(triple*n,2*m)

def transfer(n,m,ll,uu,h):
    # theta=m/(12n). Upper single payment for z <= ell < sqrt(N).
    base=ll[m]
    single=sum(up(uu[i]*(6*n-m+i+1),6*n*(m-i-1)) for i in range(m-6*n,m-n))
    gain=0
    for i in range(2*n,m-2*n):
        # s in [i/n,(i+1)/n], v in [1,J/n], v+1+s <= m/n.
        # The weight (1-2 theta (1+v)/(1+s+v))/v is decreasing
        # in v and increasing in s throughout this domain.
        J=m-n-i-1
        if J<=n:continue
        A=h[J]-h[n]
        B=h[J+n+i]-h[2*n+i]+J-n
        W=(6*n*(i+n)-m*n)*A-m*i*B
        assert W>=0
        gain+=ll[i]*W//(6*n*(i+n)*H*m)
    return base,single,gain

if __name__=='__main__':
    n=20000
    ll,uu=functions(n)
    h=harmonic(n)
    for t in [48,49]:
        m=12*t*n//100
        a,b,c=source(n,m,ll,uu,h)
        print("Chen",t,"/100, integer coefficients",a,b,c,"surplus",Q(a-b-c,H))
        if t==49:assert 1000*(a-b-c)>8*H
    for t in [526,528,529,530]:
        m=12*t*n//1000
        a,b,c=transfer(n,m,ll,uu,h)
        print("Transfer",t,"/1000, integer coefficients",a,b,c,"surplus",Q(a-b+c,H))
        if t==529:assert 10000*(a-b+c)>3*H
        if t==530:assert 1000*(a-b+c)>H

