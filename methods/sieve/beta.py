"""Exact certificates for the two monotone beta-sieve step majorants.
No external packages. All inequality checks, including the tail, use integers.
Grid endpoints are numerator ticks / n. g(s)=lambda exp(-max(s,9)) + steps.
The displayed decimals are diagnostic. Output can be saved as JSON with --json.
"""
from bisect import bisect_left
from dataclasses import dataclass
from fractions import Fraction as F
from argparse import ArgumentParser
from json import dump

E, LO, HI = 10**6, 123, 124

def ceil(a,b):
    return -(-a//b)

@dataclass
class Bounds:
    n:int=128
    beta:F=F(39,8)
    c:F=F(10001,10000)
    den:int=100000
    tail:int=10
    split:int=0
    order:int=1
    def __post_init__(self):
        assert self.c>=1 and self.c<=F(101,100)
        self.B=int(self.n*self.beta)
        assert self.B==self.n*self.beta
        self.A=self.B-self.n
        self.top=9*self.n
        self.bcap=ceil((E-self.tail*LO)*self.den,E)
        self.p,self.r=self.c.numerator,self.c.denominator
        self.ag=self.grid(self.A)
        self.bg=self.grid(self.B)

    def grid(self,lo):
        if not self.split:
            return list(range(lo,self.top+1))
        # Geometrically widen the late intervals. Align some levels with 6.
        out=[lo]
        for end,step in [(6*self.n,self.order),(7*self.n,2*self.order),
                         (8*self.n,4*self.order),(9*self.n,8*self.order)]:
            if out[-1]>=end: continue
            it=out[-1]
            while it<end:
                it=min(end,it+step)
                out.append(it)
        return out
    def coeffs(self,grid,a,low=False):
        assert len(a)+1==len(grid)
        vals=[(grid[i+1],v-(a[i+1] if i+1<len(a) else 0)) for i,v in enumerate(a)]
        if low: vals.insert(0,(grid[0],self.bcap-a[0]))
        return [(t,k) for t,k in vals if k]

    def update(self,grid,steps):
        p,r,n=self.p,self.r,self.n
        m0=m2=0
        j=len(steps)-1
        result=[]
        for s in reversed(grid[:-1]):
            while j>=0 and steps[j][0]+n>s:
                t,k=steps[j]
                m0+=k
                m2+=k*(t+n)**2
                j-=1
            rs2=r*s*s
            top=self.den*self.tail*(HI*(122*p*n*n-rs2)-LO*rs2)+E*(p*m2-rs2*m0)
            result.append(max(0,ceil(top,E*rs2)))
        return result[::-1]

    def eval_at(self,steps,s):
        # Independent direct summation; s rational, no grid assumption.
        P,R=self.p,self.r
        X,Y=s.numerator,s.denominator
        den=R*X**2*self.n**2
        num=self.den*self.tail*HI*(122*P*Y**2*self.n**2-den)
        for t,k in steps:
            if X*self.n < Y*(t+self.n):
                num+=E*k*(P*Y**2*(t+self.n)**2-den)
        return num,E*self.den*den

    def solve(self):
        a=[0]*(len(self.ag)-1)
        b=[0]*(len(self.bg)-1)
        for i in range(1000):
            aa=self.update(self.ag,self.coeffs(self.bg,b,True))
            bb=self.update(self.bg,self.coeffs(self.ag,aa))
            if bb[0]>self.bcap: return None
            if aa==a and bb==b:
                return a,b,i+1
            a,b=aa,bb
        raise ArithmeticError('iteration cap')
    def verify(self,a,b,full=True):
        sta=self.coeffs(self.ag,a)
        stb=self.coeffs(self.bg,b,True)
        assert sum(x for _,x in stb)==self.bcap
        assert self.bcap*E+self.tail*LO*self.den>=self.den*E
        tailmax=F(0)
        for grid,out,steps in ((self.ag,a,stb),(self.bg,b,sta)):
            assert all(k>0 and t<=self.top for t,k in steps)
            if full:
                for s,v in zip(grid,out):
                    num,den=self.eval_at(steps,F(s,self.n))
                    assert num*E*self.den<=den*(self.tail*LO*self.den+E*v),(s,v)
            for j in range(16):
                num,den=self.eval_at(steps,F(144+j,16))
                x=F(j+1,16)
                rhs=F(self.tail*LO,E)*(1-x+x*x/2-x*x*x/6)
                tailmax=max(tailmax,F(num,den)/rhs)
        return tailmax

    def summary(self,full=True):
        sol=self.solve()
        if sol is None: return None
        a,b,i=sol
        ratio=self.verify(a,b,full)
        C=(self.beta-1)**2*(1+F(a[0],self.den)+F(self.tail*HI,E))
        def fall(s):
            j=bisect_left(self.bg,s*self.n)-1
            return 1-F(b[j],self.den)-F(self.tail*HI,E)
        f=fall(F(5999,1000))
        return dict(A=a,B=b,na=len(self.coeffs(self.ag,a)),nb=len(self.coeffs(self.bg,b,True)),
                    iter=i,C=C,f5999=f,f599=fall(F(599,100)),rel=f/C/self.c,tailmax=ratio)

def show(q,full=False,save=None):
    d=q.summary(full or bool(save))
    tag=(q.n,int(q.split),q.order,str(q.beta),str(q.c),q.tail,q.den)
    if d is None:
        print(tag,'no solution')
        return
    print(tag,' '.join(f'{k}={round(float(v),8)}' for k,v in d.items() if k not in ('A','B')))
    if save:
        assert d['tailmax']<=1
        data=dict(n=q.n, beta=str(q.beta), euler=str(q.c), den=q.den, tail=q.tail,
                  mgA=q.ag, mgB=q.bg, S_A=d['A'], S_B=d['B'],
                  stepsA=q.coeffs(q.ag,d['A']), stepsB=q.coeffs(q.bg,d['B'],True),
                  C=str(d['C']), lower_5999=str(d['f5999']), tailmax=str(d['tailmax']))
        with open(save,'w') as f: dump(data,f,separators=(',',':'))
    return d

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--n',type=int,default=128)
    p.add_argument('--beta',type=F,default=F(39,8))
    p.add_argument('--euler',type=F,default=F(10001,10000))
    p.add_argument('--den',type=int,default=100000)
    p.add_argument('--tail',type=int,default=10)
    p.add_argument('--split',action='store_true')
    p.add_argument('--order',type=int,default=1)
    p.add_argument('--json')
    args=p.parse_args()
    show(Bounds(args.n,args.beta,args.euler,args.den,args.tail,args.split,args.order),
         True,args.json)

