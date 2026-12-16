"""Exact cheap-subfamily Hall certificate. Uses the V75 actual-colour
anchor tangent and V84 group quantiles. Not an exhaustive proof.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v84"))
import group_quantiles as g
import receiver
from collections import Counter,deque
from math import comb
import json

def ceildiv(a,b):return -((-a)//b)
def anchor_lower(r,h):
    assert 1<=h<r
    H=h*(h-1);d=r-h
    return max(1,ceildiv(r,h)-1,ceildiv(d*d,H+d),
               max(ceildiv(2*a*d-H,a*(a+1)) for a in range(1,r+1)))

def cheap_cut(b, supports, caps):
    # Unit-capacity left vertices, arbitrary support sets on right.
    n=len(supports);h=len(b);s=n+h;t=s+1
    G=[[] for _ in range(t+1)]
    def edge(u,v,c):
        G[u].append([v,c,len(G[v])])
        G[v].append([u,0,len(G[u])-1])
    for v,T in enumerate(supports):
        edge(s,v,1)
        for i in T:edge(v,n+i,n+1)
    for i,c in enumerate(caps):edge(n+i,t,c)
    flow=0
    sys.setrecursionlimit(max(10000,2*(t+1)))
    while True:
        level=[-1]*(t+1);level[s]=0;Q=deque([s])
        while Q:
            u=Q.popleft()
            for v,c,_ in G[u]:
                if c>0 and level[v]<0:level[v]=level[u]+1;Q.append(v)
        if level[t]<0:break
        it=[0]*(t+1)
        def dfs(u,c):
            if u==t:return c
            while it[u]<len(G[u]):
                e=G[u][it[u]];v,f,k=e
                if f and level[v]==level[u]+1:
                    a=dfs(v,min(c,f))
                    if a:e[1]-=a;G[v][k][1]+=a;return a
                it[u]+=1
            return 0
        while True:
            a=dfs(s,n+1)
            if not a:break
            flow+=a
    J=[i for i in range(h) if level[n+i]>=0];Jset=set(J)
    internal=sum(set(T)<=Jset for T in supports)
    capacity=sum(caps[i] for i in J)
    assert internal-capacity==n-flow
    return dict(cheap=n,flow=flow,labels=J,internal=internal,capacity=capacity,
                excess=internal-capacity)

def quantiles(r,b,S):
    out={}
    for T,n in Counter(tuple(sorted(set(x))) for x in S).items():
        K,ell,X=g.params(r,b,T)
        c=[g.quantile(r,K,ell,len(T),k,X) for k in range(1,n+1)]
        for k in range(1,n):c[k]=min(c[k-1],c[k])
        out[T]=c
    return out

def check(r,b,S):
    h=len(b);Q=anchor_lower(r,h);R=r-1
    C=quantiles(r,b,S)
    # A row capacity c=b-1 comes from the r-anchor bound; c=b comes
    # from the original r+1 quota. The labels of every cheap vertex
    # must all meet the chosen threshold, so its min-miss owner does.
    strict=[(Q-1-comb(bi,2))//bi for bi in b]
    ordinary=[(R-1-comb(bi+1,2))//(bi+1) for bi in b]
    tests=[]
    for policy in ("strict","ordinary","mixed"):
        cap=[];theta=[]
        for i,bi in enumerate(b):
            st=policy=="strict" or (policy=="mixed" and strict[i]>=0)
            cap.append(bi-1 if st else bi)
            theta.append(strict[i] if st else ordinary[i])
        cheap=[T for T,cs in C.items() for x in cs if x<=min(theta[i] for i in T)]
        result=cheap_cut(b,cheap,cap)
        result["policy"]=policy;tests.append(result)
    return dict(r=r,h=h,Q=Q,D=len(S),E=sum(len(set(s))-1 for s in S),
                tests=tests,excluded=any(x["excess"]>0 for x in tests))

def regression():
    b=[250,200,100]+[13]*3+[12]*34;S=receiver.heavy(b)
    J=set(range(3,len(b)));DJ=sum(set(T)<=J for T in S)
    Q=anchor_lower(998,len(b))
    assert Q==379 and DJ==418 and sum(b[i]-1 for i in J)==410
    assert 13*13+comb(13,2)<Q
    a=check(998,b,S)
    assert a["excluded"]
    print("V84_RESIDUAL",json.dumps(a),flush=True)
    b=[250,200,100]+[13]*3+[12]*34
    S=[];h=len(b)
    for i,bi in enumerate(b):
        for k in range(bi+(i==0)):
            j=(i+1+max(0,k-2)%(h-1))%h
            if i<3 and k>=max(2,bi//2):j=(i+1+k%2)%3
            if i>=3 and k==bi-1:j=0
            S.append((i,j))
    # Every light owner sends at least one edge to a heavy label;
    # every label retains its two successor edges. Thus strict
    # proper-subset capacity and the cheap internal light cuts pass.
    a=check(998,b,S)
    assert not a["excluded"]
    t=g.check(998,b,S)
    assert [x["j"] for x in t["bad"]]==[0,1]
    assert [x["worst"][0] for x in t["first3"][:2]]==["-1693452/13","-2444606/27"]
    assert sum(i>=3 and j>=3 for i,j in S)==384
    print("NEW_RESIDUAL",json.dumps(a),flush=True)
    print("NEW_RESIDUAL_PAYMENT",json.dumps(t),flush=True)
    print("NEW_RESIDUAL_BUDGETS",json.dumps(receiver.residual_budgets(998,b,S)),flush=True)
    b=[180,95,90]+[18]*3+[17]*34
    print("CYCLIC",json.dumps(check(998,b,receiver.cyclic(b))),flush=True)
    b=[10]*29+[9];S=receiver.cyclic(b)
    S=[(*s,(s[1]+1)%len(b)) if i<200 else s for i,s in enumerate(S)]
    print("TRIPLE",json.dumps(check(998,b,S)),flush=True)

if __name__=="__main__":regression()
