"""V84: exact order-statistic caps using a common private cross-edge budget.
This is a sufficient exclusion checker, not a graph-realizability test.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v82"))
import receiver
from collections import Counter
from itertools import combinations
from math import isqrt
from fractions import Fraction as F
import json

def turan(k,q):
    a,b=divmod(k,q)
    return (k*k-(q-b)*a*a-b*(a+1)**2)//2

def params(r,b,T):
    R=r-1;q=len(T)
    K=sum(R+(b[i]-1)*(b[j]-1) for i,j in combinations(T,2))
    L=R if q==2 else (q-1)*r*R//(r-q+1)
    ell=L-(q-1)*R
    assert ell>=0
    if q==2:
        i,j=T
        X=1+isqrt((b[i]-1)*(b[j]-1)+1)
    else:
        X=min(isqrt(K),isqrt(4*max(sum(R+(b[i]-1)*(b[j]-1)
                    for j in T if j!=i) for i in T)))
    return K,ell,min(X,r-max(b[i] for i in T))

def quantile(r,K,ell,q,k,X):
    R=r-1;H=K+ell*k;M=turan(k,q)
    # Exact maximum of the concave piecewise-affine expression over
    # e in [z*z,K]. A maximum occurs at an endpoint or its sole kink.
    for z in range(X,0,-1):
        if z*z>K:continue
        ee=[z*z,K,min(K,max(z*z,H-M))]
        if any(z*k*(R-z)<=z*K+z*min(M,H-e)+(k-z)*e for e in ee):
            return z
    return 0

def check(r,b,S):
    R=r-1;h=len(b)
    prior=receiver.check(r,b,S)
    P=prior["P"]
    counts=Counter(tuple(sorted(set(s))) for s in S)
    X={};caps={}
    for T,n in counts.items():
        K,ell,x=params(r,b,T);X[T]=x
        caps[T]=[quantile(r,K,ell,len(T),k,x) for k in range(1,n+1)]
        # Actual kth largest minimum miss is bounded by each earlier
        # quantile, so enforce monotonicity conservatively.
        for k in range(1,n):caps[T][k]=min(caps[T][k],caps[T][k-1])
    a=[sum(n for T,n in counts.items() if i in T) for i in range(h)]
    U=[]
    for i,bi in enumerate(b):
        margins=sorted((x-k//len(T) for T,cs in caps.items() if i in T
                        for k,x in enumerate(cs)),reverse=True)
        s=u=0
        for o,x in enumerate(margins,1):
            s+=x
            if R*(o-bi)<=s+o*(o-1)//2:u=o
        U.append(u)
    results=[]
    for j in range(h):
        groups=[]
        for i in range(h):
            if i==j:continue
            ts=[T for T in counts if i in T and j in T]
            if not ts or not U[i]:continue
            beta=U[i]+max(X[T] for T in ts)
            top=sorted((x for T in ts for x in caps[T]),reverse=True)
            q=min(U[i],len(top));sm=raw=0
            exact=all(len(T)==2 for T in ts)
            for k,x in enumerate(top[:q],1):
                sm+=x
                internal=k*k//4 if exact else k*(k-1)//2
                raw=max(raw,k*(U[i]-k)+sm+internal)
            groups.append((beta,F(raw,beta)))
        worst=None;bad=prefixes=0
        for o in range(U[j]+1):
            T=R-1+b[j]-P[j]-2*o
            remaining=a[j]-o
            if remaining==0 or not groups:continue
            if T<0:bad+=1;continue
            z=cost=F(0);local=None
            for beta,cap in sorted(groups,reverse=True):
                cap=min(cap,max(0,remaining-z))
                if cap==0:continue
                z+=cap;cost+=beta*cap
                margin=T*T-max(0,T-4*z)**2-8*cost
                prefixes+=1
                if local is None or margin<local:local=margin
                if worst is None or margin<worst[0]:worst=(margin,o,z,cost)
                if z>=remaining:break
            if local is not None and local<0:bad+=1
        results.append(dict(j=j,a=a[j],U=U[j],bad_owners=bad,prefixes=prefixes,
            worst=None if worst is None else [str(x) for x in worst]))
    return dict(passed=not any(x["bad_owners"] for x in results),
        bad=[x for x in results if x["bad_owners"]],
        prefixes=sum(x["prefixes"] for x in results),
        first3=results[:3],groups=[dict(support=list(T),n=counts[T],
            old=X[T],last=cs[-1],sum=sum(cs)) for T,cs in caps.items()
            if T in ((0,1),(0,2),(1,2))])

if __name__=="__main__":
    b=[180,95,90]+[18]*3+[17]*34
    a=check(998,b,receiver.cyclic(b))
    assert a["passed"]
    print("CYCLIC",json.dumps(a),flush=True)
    b=[250,200,100]+[13]*3+[12]*34
    a=check(998,b,receiver.heavy(b))
    assert [x["j"] for x in a["bad"]]==[0,1]
    assert [x["U"] for x in a["first3"]]==[317,245,112]
    assert [x["bad_owners"] for x in a["first3"]]==[122,93,0]
    assert a["first3"][0]["worst"][0]=="-1087756/13"
    assert a["first3"][1]["worst"][0]=="-2477006/27"
    print("RESIDUAL",json.dumps(a),flush=True)
    b=[10]*29+[9];S=receiver.cyclic(b)
    S=[(*s,(s[1]+1)%len(b)) if i<200 else s for i,s in enumerate(S)]
    a=check(998,b,S)
    assert a["passed"]
    print("TRIPLE",json.dumps(a),flush=True)
