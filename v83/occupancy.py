"""Exact owner-sensitive receiver envelope; V82's graph deductions apply.
Does not assert that every support profile passes.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v82"))
import receiver
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, comb
import json

def occupancy(r,b,S):
    R=r-1;h=len(b)
    prior=receiver.check(r,b,S)
    U=prior["U"];P=prior["P"]
    S=[tuple(sorted(set(s))) for s in S]
    rows=[[v for v,s in enumerate(S) if i in s] for i in range(h)]
    K=lambda i,j:R+(b[i]-1)*(b[j]-1)
    def bound(s):
        if len(s)==2:x=1+isqrt((b[s[0]]-1)*(b[s[1]]-1)+1)
        else:x=min(isqrt(sum(K(i,j) for i,j in combinations(s,2))),
                   isqrt(4*max(sum(K(i,j) for j in s if j!=i) for i in s)))
        return min(x,r-max(b[i] for i in s))
    X=list(map(bound,S))
    results=[]
    for j in range(h):
        groups=[]
        for i in range(h):
            if i==j:continue
            v=[v for v in rows[i] if j in S[v]]
            if not v or not U[i]:continue
            beta=U[i]+max(X[x] for x in v)
            q=min(U[i],len(v))
            raw=q*beta-q*(q+1)//2
            if all(len(S[x])==2 for x in v):
                raw=max(k*beta-k*k+k*k//4 for k in range(q+1))
            groups.append((beta,F(raw,beta)))
        groups.sort(reverse=True)
        worst=None;bad_owners=0;prefixes=0
        # Owners are supported on j, hence exactly o_j vertices are
        # unavailable as exterior eligible owners for this receiver.
        for o in range(U[j]+1):
            T=R-1+b[j]-P[j]-2*o
            remaining=len(rows[j])-o
            if remaining==0 or not groups:continue
            if T<0:
                bad_owners+=1
                continue
            z=cost=F(0);local=None
            for beta,cap in groups:
                cap=min(cap,max(0,remaining-z))
                if cap==0:continue
                z+=cap;cost+=beta*cap
                margin=T*T-max(0,T-4*z)**2-8*cost
                prefixes+=1
                if local is None or margin<local:local=margin
                if worst is None or margin<worst[0]:worst=(margin,o,z,cost)
                if z==remaining:break
            if local is not None and local<0:bad_owners+=1
        results.append(dict(j=j,a=len(rows[j]),U=U[j],bad_owners=bad_owners,
            prefixes=prefixes,worst=None if worst is None else [str(x) for x in worst]))
    return dict(passed=not any(x["bad_owners"] for x in results),
                bad=[x for x in results if x["bad_owners"]],
                prefixes=sum(x["prefixes"] for x in results),
                first3=results[:3])

def uniform_table():
    E=F(1,997)
    def rup(x):
        a=x.numerator*10**12;b=x.denominator;v=isqrt(a//b)
        return F(v+(v*v*b<a),10**6)
    def threshold(k,c):
        K=c*c+E
        return rup(min(comb(k,2)*K,4*min((k-1)*K,c+(k-1)*E)))
    out=[]
    for q in range(3,41):
        good=[]
        for j in range(1,334):
            c=F(j,1000);X=threshold(q,c);P=threshold(2*q-2,c)
            if 3*c+X+P+E<1:good.append((c,X,P))
        if good:
            c,X,P=good[-1];out.append(dict(q=q,c=str(c),X=str(X),P=str(P),
                incidence998=int(c*997)+1))
    return out

if __name__=="__main__":
    b=[180,95,90]+[18]*3+[17]*34
    base=occupancy(998,b,receiver.cyclic(b))
    assert base["passed"]
    print("CYCLIC",json.dumps(base),flush=True)
    b=[250,200,100]+[13]*3+[12]*34
    residual=occupancy(998,b,receiver.heavy(b))
    assert [x["j"] for x in residual["bad"]]==[0,1]
    assert residual["first3"][2]["bad_owners"]==0
    print("RESIDUAL",json.dumps(residual),flush=True)
    tab=uniform_table()
    assert [x["incidence998"] for x in tab if x["q"] in (3,4,5,10,20,40)]==[137,103,82,50,30,7]
    assert 4*F(241,1000)+F(1,30)+2*F(1,997)<1
    print("UNIFORM",json.dumps(tab),flush=True)
