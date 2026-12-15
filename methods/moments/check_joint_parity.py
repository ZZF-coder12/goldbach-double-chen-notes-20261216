"""A,B,C are permutation spectra. Weight change 1-h(A) g(B,C).
h lies in [-1/2,1], g in [-2,1]. h=1 at A prime, g=1 at B,C of rank <=2.
All two-coordinate laws are unchanged, as are low mixed moments after
fixing any coordinate. Even conditioning on A, signed low mixed moments
of B,C with total marks less than 3 are preserved for both single parities
and their product. These statements concern the permutation model only.
"""
from check_obstruction import Counter,marks,partitions,N,permutation_count,Fraction,Path,json,math
P=list(partitions(N))
weights=[permutation_count(p) for p in P]
pairs=[(i,j) for i in range(len(P)) for j in range(i+1)]
pairweights=[weights[i]*weights[j]*(1+(i!=j)) for i,j in pairs]

def matrixA():
 rows={}
 cols=[]
 for p in P:
  col=Counter()
  for d in marks(p):
   k=rows.setdefault(d,len(rows))
   col[k]+=1
  cols.append(col)
 return rows,cols

def matrixBC(level):
 rows={}
 cols=[]
 for i,j in pairs:
  col=Counter()
  for a,b in [(i,j),(j,i)]:
   p,q=P[a],P[b]
   col[rows.setdefault(("marg",a),len(rows))]+=1
   ds=Counter(marks(p))
   es=Counter(marks(q))
   for d,x in ds.items():
    for e,y in es.items():
     if sum(d)+sum(e)>=N//2:continue
     if d and e and d<=e:col[rows.setdefault(("mixed",d,e),len(rows))]+=x*y
     if sum(d)+sum(e)<level:
      if d<=e:col[rows.setdefault(("product",d,e),len(rows))]+=x*y*(-1)**(len(p)+len(q))
      if e:col[rows.setdefault(("single",d,e),len(rows))]+=x*y*(-1)**len(p)
  cols.append(col)
 return rows,cols
def check(cert,bc):
 rows,cols=matrixBC(3) if bc else matrixA()
 y=[Fraction(0) for _ in rows]
 wts=pairweights if bc else weights
 target=[len(P[i])<=2 and len(P[j])<=2 for i,j in pairs] if bc else [len(p)==1 for p in P]
 v=[Fraction(x) if isinstance(x,str) else w if x==1 else -2*w if bc else Fraction(-w,2) for x,w in zip(cert,wts)]
 assert len(v)==len(wts)
 for x,w,t,col in zip(v,wts,target,cols):
  assert (-2*w if bc else Fraction(-w,2)) <= x <= w
  if t: assert x==w
  for k,c in col.items():y[k]+=c*x
 assert not any(y)
 print("Exact parity moment checks",len(rows),"rows,",len(v),"columns")
if __name__=='__main__':
 for bc,c in enumerate(json.loads(Path(__file__).with_name('joint_parity.json').read_text())):check(c,bool(bc))
