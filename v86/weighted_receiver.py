"""Exact rank-sensitive receiver reserve and actual-colour mass cap.
Not a graph solver or a proof of cutoff 998. Fractions only.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v85"))
import cheap_hall as ch
from fractions import Fraction as F
import json

g=ch.g
receiver=ch.receiver

def moment_cap(r,h,b,P):
    R=r-1
    A=R+b-1-P
    d=A*A-F(4*b*R*(h-1),h)
    if A<=0 or d<=0:return None
    return F(b*R*A)/d

def reserve(T,Z,c):
    if Z<=0 or T<=0:return F(0)
    w=min(Z,F(T)/(2*c))
    return T*w-c*w*w

def check(r,b,S):
    R=r-1;h=len(b)
    prior=receiver.check(r,b,S)
    P=prior["P"]
    C=ch.quantiles(r,b,S)
    X={T:g.params(r,b,T)[2] for T in C}
    a=[sum(len(cs) for T,cs in C.items() if i in T) for i in range(h)]
    U=[]
    for i,bi in enumerate(b):
        margins=sorted((x-k//len(T) for T,cs in C.items() if i in T
                        for k,x in enumerate(cs)),reverse=True)
        s=u=0
        for o,x in enumerate(margins,1):
            s+=x
            if R*(o-bi)<=s+o*(o-1)//2:u=o
        U.append(u)
    out=[]
    c=F(2*(h-1),h)
    for j in range(h):
        groups=[]
        for i in range(h):
            if i==j:continue
            ts=[T for T in C if i in T and j in T]
            if not ts or not U[i]:continue
            beta=U[i]+max(X[T] for T in ts)
            top=sorted((x for T in ts for x in C[T]),reverse=True)
            q=min(U[i],len(top));sm=raw=0
            exact=all(len(T)==2 for T in ts)
            for k,x in enumerate(top[:q],1):
                sm+=x
                internal=k*k//4 if exact else k*(k-1)//2
                raw=max(raw,k*(U[i]-k)+sm+internal)
            groups.append((beta,F(raw,beta)))
        cap=moment_cap(r,h,b[j],P[j])
        worst=None;bad=prefixes=0
        for o in range(U[j]+1):
            T=R-1+b[j]-P[j]-2*o
            remaining=F(a[j]-o)
            if cap is not None:remaining=min(remaining,cap)
            if remaining<=0 or not groups:continue
            if T<0:bad+=1;continue
            z=cost=F(0);local=None
            for beta,bound in sorted(groups,reverse=True):
                bound=min(bound,max(0,remaining-z))
                if bound==0:continue
                z+=bound;cost+=beta*bound
                margin=8*(reserve(T,z,c)-cost)
                prefixes+=1
                if local is None or margin<local:local=margin
                if worst is None or margin<worst[0]:worst=(margin,o,z,cost)
                if z>=remaining:break
            if local is not None and local<0:bad+=1
        out.append(dict(j=j,a=a[j],U=U[j],bad_owners=bad,prefixes=prefixes,
            moment_cap=None if cap is None else str(cap),
            worst=None if worst is None else [str(x) for x in worst]))
    return dict(passed=not any(x["bad_owners"] for x in out),
        bad=[x for x in out if x["bad_owners"]],
        prefixes=sum(x["prefixes"] for x in out),first3=out[:3],
        improved_caps=sum(x["moment_cap"] is not None and F(x["moment_cap"])<x["a"] for x in out))

def residual():
    b=[250,200,100]+[13]*3+[12]*34
    S=[];h=len(b)
    for i,bi in enumerate(b):
        for k in range(bi+(i==0)):
            j=(i+1+max(0,k-2)%(h-1))%h
            if i<3 and k>=max(2,bi//2):j=(i+1+k%2)%3
            if i>=3 and k==bi-1:j=0
            S.append((i,j))
    return b,S

if __name__=="__main__":
    b=[180,95,90]+[18]*3+[17]*34
    a=check(998,b,receiver.cyclic(b))
    assert a["passed"]
    print("CYCLIC",json.dumps(a),flush=True)
    b,S=residual()
    a=check(998,b,S)
    assert [x["j"] for x in a["bad"]]==[0,1]
    assert [x["bad_owners"] for x in a["first3"]]==[120,91,0]
    print("RESIDUAL",json.dumps(a),flush=True)
    b=[10]*29+[9];S=receiver.cyclic(b)
    S=[(*s,(s[1]+1)%len(b)) if i<200 else s for i,s in enumerate(S)]
    a=check(998,b,S)
    assert a["passed"]
    print("TRIPLE",json.dumps(a),flush=True)
