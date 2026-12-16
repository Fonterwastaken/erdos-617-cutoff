from fractions import Fraction as F
from collections import deque
from itertools import combinations
from random import Random

def group_check(r,a,b,w,sigma,p):
 K=(a-1)*(b-1)+r-1
 return (r-1-sigma)*w <= K-p+w*w//4
r=998
assert not group_check(r,46,46,47,120,2000)
assert group_check(r,46,46,1,120,2000)
assert all(not group_check(r,46,46,w,120,2000) for w in range(2,92))
assert (r-1-120)*47==41219 and 3022-2000+47*47//4==1574
# Exact interval bounds on the number of ambiguous parallel doubles at r=998.
for c in [5,10,20,30,40,46]:
 a=b=46;P=(a-1)*(b-1)+1
 if (c-1)**2>P:continue
 sigma=F(c+1)+F(P,c-1)
 den=r-1-sigma-F(a+b-1,4)
 if den>0:
  bound=F((a-1)*(b-1)+r-1-c*c)/den
  n=min(a+b-1,int(bound))
  assert all(not group_check(r,a,b,w,sigma,c*c) for w in range(n+1,a+b))
  print("PARALLEL",c,"max",n)

def mincut(weights,edges,mandatory,banned):
 n=len(weights);m=len(edges);s=n+m;t=s+1
 if mandatory & banned:return None
 g=[[] for _ in range(t+1)]
 total=sum(z for i,j,z in edges)
 inf=1+sum(weights)+total
 def add(u,v,c):
  g[u].append([v,c,len(g[v])]);g[v].append([u,0,len(g[u])-1])
 for i,w in enumerate(weights):
  add(i,t,w)
  if i in mandatory:add(s,i,inf)
  if i in banned:add(i,t,inf)
 for k,(i,j,z) in enumerate(edges,n):
  add(s,k,z);add(k,i,inf);add(k,j,inf)
 flow=0
 while True:
  pred=[None]*(t+1);pred[s]=(-1,-1);q=deque([s])
  while q and pred[t] is None:
   u=q.popleft()
   for k,(v,c,rev) in enumerate(g[u]):
    if c and pred[v] is None:pred[v]=(u,k);q.append(v)
  if pred[t] is None:break
  v=t;cap=inf
  while v!=s:
   u,k=pred[v];cap=min(cap,g[u][k][1]);v=u
  v=t
  while v!=s:
   u,k=pred[v];_,_,rev=g[u][k];g[u][k][1]-=cap;g[v][rev][1]+=cap;v=u
  flow+=cap
  if flow>=inf:return None
 J=frozenset(i for i in range(n) if pred[i] is not None)
 val=sum(weights[i] for i in J)-sum(z for i,j,z in edges if i in J and j in J)
 assert mandatory<=J and not banned&J and val==flow-total
 return val,J

def bounded(weights,edges,mandatory,k):
 mandatory=frozenset(mandatory);assert 0<len(mandatory)<=k
 best=(sum(weights[i] for i in mandatory)-sum(z for i,j,z in edges if i in mandatory and j in mandatory),mandatory)
 stack=[frozenset()];seen=set()
 while stack:
  banned=stack.pop()
  if banned in seen:continue
  seen.add(banned)
  res=mincut(weights,edges,mandatory,banned)
  if res is None or res[0]>=best[0]:continue
  val,J=res
  if len(J)<=k:best=res;continue
  for i in J-mandatory:stack.append(banned|{i})
 return best,len(seen)

def brute(weights,edges,F,k):
 n=len(weights);return min(sum(weights[i] for i in J)-sum(z for i,j,z in edges if i in J and j in J)
  for m in range(len(F),k+1) for comb in combinations(range(n),m)
  if F<=(J:=frozenset(comb)))
rng=Random(617);count=0;branched=0;improved=0;max_nodes=0
for n in range(2,11):
 for case in range(100):
  weights=[rng.randint(1,16) for _ in range(n)]
  edges=[(i,j,rng.randint(1,9)) for i in range(n) for j in range(i+1,n) if rng.random()<.42]
  mandatory=frozenset(rng.sample(range(n),rng.randint(1,min(2,n))))
  k=rng.randint(len(mandatory),n)
  (value,J),nodes=bounded(weights,edges,mandatory,k)
  assert mandatory<=J and len(J)<=k and value==brute(weights,edges,mandatory,k)
  count+=1;branched+=nodes>1;max_nodes=max(max_nodes,nodes)
  initial=sum(weights[i] for i in mandatory)-sum(z for i,j,z in edges if i in mandatory and j in mandatory)
  improved+=value<initial
# Explicit augmentation example: strict Hall on all subsets; F={0,1} is blocked
# by private-neighbour charges but a third label restores an eligible pool.
weights=[501,500,3]
edges=[(0,2,2),(1,2,3)]
deficit=[46,46,3]
assert all(w>=b for w,b in zip(weights,deficit))
for k in range(1,4):
 for J0 in combinations(range(3),k):
  J=set(J0);assert sum(z for i,j,z in edges if i in J and j in J)<sum(deficit[i] for i in J)
assert brute(weights,edges,{0,1},2)==1001
assert brute(weights,edges,{0,1},3)==999
# Use a slightly smaller private-neighbour count to hit the exact rigidity threshold.
weights[0]=500
assert brute(weights,edges,{0,1},2)==1000
assert brute(weights,edges,{0,1},3)==998
print("PASS",count,"bounded min-cut vs exhaustive tests;",branched,"required branching;",improved,"improved mandatory-only pool; max nodes",max_nodes)
print("PASS parallel-group quota, strict Hall fixture and augmentation at balanced threshold")
