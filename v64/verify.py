from fractions import Fraction as F
from collections import Counter,deque
from itertools import product
from random import Random

def payment(t,b,k,R):
 z=F(k,R*R)/b
 y=min(z,t/2)
 return F(k,R*R)<=2*t*y-2*y*y

def capacity(t,b,M,R):
 if t<=0 or b<=0:return 0
 lo,hi=0,M+1
 while hi-lo>1:
  mid=(lo+hi)//2
  if payment(t,b,mid,R):lo=mid
  else:hi=mid
 return lo

def route(caps,options):
 n=len(caps);M=len(options);groups=list(Counter(options).items())
 s=n+len(groups);t=s+1;g=[[] for _ in range(t+1)]
 def add(u,v,c):
  g[u].append([v,c,len(g[v])]);g[v].append([u,0,len(g[u])-1])
 for j,k in enumerate(caps):add(j,t,k)
 for i,(js,k) in enumerate(groups,n):
  add(s,i,k)
  for j in js:add(i,j,M+1)
 flow=0
 while True:
  pred=[None]*(t+1);pred[s]=(-1,-1);q=deque([s])
  while q and pred[t] is None:
   u=q.popleft()
   for i,(v,c,rev) in enumerate(g[u]):
    if c and pred[v] is None:pred[v]=(u,i);q.append(v)
  if pred[t] is None:break
  v=t;f=M+1
  while v!=s:
   u,i=pred[v];f=min(f,g[u][i][1]);v=u
  v=t
  while v!=s:
   u,i=pred[v];_,_,rev=g[u][i];g[u][i][1]-=f;g[v][rev][1]+=f;v=u
  flow+=f
 I=frozenset(j for j in range(n) if pred[j] is not None)
 excess=sum(set(js)<=I for js in options)-sum(caps[j] for j in I)
 assert excess==M-flow>=0
 return flow,I,excess

rng=Random(61764)
for _ in range(600):
 n=rng.randint(1,8);M=rng.randint(0,40)
 caps=[rng.randint(0,9) for _ in range(n)]
 options=[tuple(sorted(rng.sample(range(n),rng.randint(1,min(2,n))))) for _ in range(M)]
 flow,I,excess=route(caps,options)
 brute=max(sum(set(js)<=J for js in options)-sum(caps[j] for j in J)
  for bits in product([0,1],repeat=n) for J in [frozenset(j for j in range(n) if bits[j])])
 assert excess==brute
for _ in range(500):
 R=rng.randint(2,40);t=F(rng.randint(0,80),100);b=F(rng.randint(1,100),100)
 M=rng.randint(0,300)
 cap=capacity(t,b,M,R)
 assert cap==max(k for k in range(M+1) if payment(t,b,k,R))
 # closed-form V49 capacity agrees with the direct corner test.
 bound=max(F(0),(t*t-max(F(0),b-t)**2)/2)
 assert cap==min(M,int(R*R*bound))
assert route([4,4],[(0,)]*3+[(1,)]*3+[(0,1)]*2)[0]==8
f,I,e=route([4,4,50],[(0,)]*7+[(1,)]*6+[(0,1)]*2)
assert (f,I,e)==(8,frozenset({0,1}),7)
print('PASS 600 exact maxflow vs exhaustive cut comparisons; 500 exact capacity comparisons; targeted flexibility and overloaded-subset controls')
