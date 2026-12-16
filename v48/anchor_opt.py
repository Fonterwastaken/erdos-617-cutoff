from itertools import product
from collections import deque
def cut(A,B,arcs,units):
 n=len(A);s=n;t=n+1;adj=[[] for _ in range(n+2)];inf=sum(map(max,zip(A,B)))+1
 def edge(u,v,c):
  adj[u].append([v,c,len(adj[v])]);adj[v].append([u,0,len(adj[u])-1])
 for i,(a,b) in enumerate(zip(A,B)):edge(s,i,b);edge(i,t,a)
 for i,j in arcs:edge(i,j,inf)
 for i,z in units:edge(s,i,inf) if z else edge(i,t,inf)
 flow=0
 while True:
  prev=[None]*(n+2);prev[s]=(-1,-1);q=deque([s])
  while q and prev[t] is None:
   u=q.popleft()
   for k,(v,c,rev) in enumerate(adj[u]):
    if c and prev[v] is None:prev[v]=(u,k);q.append(v)
  if prev[t] is None:break
  v=t;c=inf
  while v!=s:
   u,k=prev[v];c=min(c,adj[u][k][1]);v=u
  v=t
  while v!=s:
   u,k=prev[v];_,_,rev=adj[u][k];adj[u][k][1]-=c;adj[v][rev][1]+=c;v=u
  flow+=c
  if flow>=inf:return None
 return flow,[int(prev[i] is not None) for i in range(n)]
def optimize(G,A,B):
 h=len(A);assert len(B)==h and len(set(A+B))==2*h
 assert all(B[i] in G[A[i]] for i in range(h))
 assert all(not(set(A)&G[a]) for a in A) and all(not(set(B)&G[b]) for b in B)
 extra=[(i,j) for i,a in enumerate(A) for j,b in enumerate(B) if i!=j and b in G[a]]
 touched=sorted({i for e in extra for i in e});T=set(touched);outside=set(G)-set(A)-set(B);best=None
 for bits in product((0,1),repeat=len(touched)):
  fixed=dict(zip(touched,bits))
  if any(fixed[i] and not fixed[j] for i,j in extra):continue
  chosen={A[i] if z else B[i] for i,z in fixed.items()}
  if any(not 1<=len(G[x]&chosen)<=2 for i,z in fixed.items() for x in [B[i] if z else A[i]]):continue
  arcs=[];units=list(fixed.items());ok=True
  for x in outside:
   sa={i for i in range(h) if A[i] in G[x]};sb={i for i in range(h) if B[i] in G[x]}
   assert 1<=len(sa)<=2 and 1<=len(sb)<=2
   forced=(sa&sb)-T;aa=(sa-T)-forced;bb=(sb-T)-forced;base=len(G[x]&chosen)+len(forced)
   assert base>=1 and len(aa)<=1 and len(bb)<=1
   if base>2:ok=False;break
   if base==2:units += [(i,0) for i in aa]+[(j,1) for j in bb]
   elif aa and bb:arcs.append((next(iter(aa)),next(iter(bb))))
  if not ok:continue
  res=cut([len(G[a]) for a in A],[len(G[b]) for b in B],arcs,units)
  if res is None:continue
  degsum,z=res;I={A[i] if z[i] else B[i] for i in range(h)}
  assert all(not(G[x]&I) for x in I)
  counts=[len(G[x]&I) for x in G if x not in I];assert all(1<=n<=2 for n in counts)
  D=sum(n==2 for n in counts);assert D==degsum-(len(G)-h)
  if best is None or D<best[0]:best=(D,z)
 assert best is not None
 return best
def brute(G,A,B):
 h=len(A);best=None
 for bits in product((0,1),repeat=h):
  I={A[i] if z else B[i] for i,z in enumerate(bits)}
  if any(G[x]&I for x in I):continue
  counts=[len(G[x]&I) for x in G if x not in I]
  if all(1<=n<=2 for n in counts):
   D=sum(n==2 for n in counts);best=D if best is None else min(best,D)
 return best
def graph(h,rows,extra):
 A=list(range(h));B=list(range(h,2*h));G={i:set() for i in range(2*h+len(rows))}
 def add(a,b):G[a].add(b);G[b].add(a)
 for a,b in zip(A,B):add(a,b)
 for i,j in extra:add(A[i],B[j])
 cliques=[[a,b] for a,b in zip(A,B)]
 for x,(forced,sa,sb) in enumerate(rows,2*h):
  for i in sa:add(x,A[i])
  for i in sb:add(x,B[i])
  for y in cliques[forced]:add(x,y)
  cliques[forced].append(x)
 return G,A,B
if __name__=='__main__':
 from random import Random
 rng=Random(617)
 G,A,B=graph(3,[(2,{0,2},{2}),(2,{2},{1,2}),(0,{0,1},{0,1})],[])
 assert optimize(G,A,B)[0]==1 and brute(G,A,B)==1
 ntest=0;improvements=0
 for h in range(2,9):
  for _ in range(100):
   rows=[]
   for x in range(rng.randrange(1,18)):
    i=rng.randrange(h);sa={i};sb={i}
    if rng.randrange(2):sa.add(rng.randrange(h))
    if rng.randrange(2):sb.add(rng.randrange(h))
    rows.append((i,sa,sb))
   l=list(range(h));rr=l.copy();rng.shuffle(l);rng.shuffle(rr)
   extra=[(i,j) for i,j in zip(l,rr) if i!=j][:rng.randrange(4)]
   G,A,B=graph(h,rows,extra);D,z=optimize(G,A,B);assert D==brute(G,A,B)
   orig=min(sum(len(G[x]&set(I))==2 for x in G if x not in I) for I in (A,B))
   assert D<=orig;improvements+=D<orig;ntest+=1
 G,A,B=graph(2,[],[(0,1)]);G[4]={B[0],A[1]};G[B[0]].add(4);G[A[1]].add(4)
 assert optimize(G,A,B)[0]==brute(G,A,B)
 print("PASS",ntest+2,"exact brute comparisons;",improvements,"strict improvements; includes C5 non-forced case")
 r=998;delta=r*(r-1)//2
 assert delta==497503 and 706*705>delta
 assert 2*489526<980*999+2*17 and 497503-489526==7977
 print("PASS integer anchor packing thresholds")
