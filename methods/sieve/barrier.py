"""Integer lower bounds for the limits of the common-cutoff switching argument.
No floating-point comparisons, online access, or external Python packages.
The proof using these tables is in README.md. It is not a Lean proof.
"""
from fractions import Fraction

H = 10**7

def transfer(v,n):
    # On ((i-1)/n,i/n], use s <= i/n and integrate full bins above s-1.
    # We keep only 1 < s <= 9 and v <= 9. Omitting terms weakens a lower bound.
    m=9*n
    tail=[0]*(m+2)
    for j in range(m,0,-1):
        tail[j]=tail[j+1]+(2*n+2*j-1)*v[j]
    return [0]*(n+1)+[tail[i-n+1]//(i*i) for i in range(n+1,m+1)]

def step_obstruction(n=16,rounds=14):
    b=[0]+[H]*n+[0]*(8*n)
    prefixes=[]
    for _ in range(rounds):
        t=transfer(transfer(b,n),n)
        b=[0]+[H]*n+[min(H,z) for z in t[n+1:]]
        prefixes.append(next((i-1 for i in range(1,len(b)) if b[i]<H),9*n))
    return prefixes

def volumes(n,top,kmax=8):
    # Endpoint integers b_i>=n+1, sum b_i <= top.
    # Right endpoints give lower bounds for integrals of dx/x.
    d=[H]*(top+1)
    result=[]
    for k in range(1,kmax+1):
        nxt=[0]*(top+1)
        for t in range(n+1,top+1):
            nxt[t]=nxt[t-1]+d[t-n-1]//t
        d=nxt
        result.append(d[top])
    return result

if __name__=='__main__':
    prefix=step_obstruction()
    assert prefix[-1]>=74
    print('lower error >= 1 through s = prefix/16:',prefix)
    z=volumes(16,132)
    print('u>=37/4, layer numerators j=2,...,9 with denominator',H,':',z)
    p3=sum(z[2:])
    p2=sum(z[1:])
    assert p3>510*H//1000 and p2>198*H//100
    print('single-side loss for P3 at least',Fraction(p3,H))
    print('single-side loss for P2 at least',Fraction(p2,H))
    z5=volumes(8,72)
    assert z5[2]>525*H//1000
    print('beta=5 and u>=10, fourth layer alone at least',Fraction(z5[2],H))

