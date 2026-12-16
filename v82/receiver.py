"""Exact incidence-based receiver certificate (V82).
Sufficient graph exclusion, NOT a graph solver or a proof of cutoff 998.
All acceptance comparisons use integers or fractions.
"""
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from math import isqrt, comb
import json

def root_up(n):
    z=isqrt(n)
    return z+(z*z<n)

def check(r,b,supports,enhanced=True):
    R=r-1;h=len(b);D=len(supports)
    assert sum(b)==D-1 and all(1<=x<r for x in b)
    S=[tuple(sorted(set(s))) for s in supports]
    assert all(2<=len(s)<=h and all(0<=i<h for i in s) for s in S)
    E=sum(len(s)-1 for s in S)
    assert E<=r
    K=lambda i,j: R+(b[i]-1)*(b[j]-1)
    def trans_bound(J):
        if len(J)<=1: return 0
        return min(isqrt(sum(K(i,j) for i,j in combinations(J,2))),
                   isqrt(4*max(sum(K(i,j) for j in J if j!=i) for i in J)))
    X=[min(r-max(b[i] for i in s),1+isqrt((b[s[0]]-1)*(b[s[1]]-1)+1)
           if len(s)==2 else trans_bound(s)) for s in S]
    rows=[[v for v,s in enumerate(S) if i in s] for i in range(h)]
    U=[]
    for i,vs in enumerate(rows):
        bound=0;mass=0
        if enhanced:
            # Inside an identical-support group of size q, the complement
            # is K_(q+1)-free. The saved-pair marginal is floor(k/q).
            groups=Counter(S[v] for v in vs)
            xs={S[v]:X[v] for v in vs}
            marginals=[xs[t]-k//len(t) for t,n in groups.items() for k in range(n)]
        else:
            marginals=[X[v] for v in vs]
        for o,x in enumerate(sorted(marginals,reverse=True),1):
            mass+=x
            if R*(o-b[i])<=mass+o*(o-1)//2: bound=o
        U.append(bound)
    # All potential alternate sets, no assumption about ownership or
    # which pairs within an owner row are actually missing.
    P=[root_up(R+(bi-1)**2) for bi in b]
    sets=set()
    for i,vs in enumerate(rows):
        alts=sorted(set([()] + [tuple(j for j in S[v] if j!=i) for v in vs]))
        for k,a in enumerate(alts):
            for c in alts[k:]:
                J=tuple(sorted(set(a)|set(c)))
                if len(J)>=3:sets.add(J)
    # Uniform common-list bound for large unions. For two labels the
    # initial thresholds have product >= K by Cauchy-Schwarz.
    for J in sorted(sets):
        z=trans_bound(J)
        for j in J:P[j]=max(P[j],z)
    receiver=[]
    for j in range(h):
        T=R-1+b[j]-P[j]-2*U[j]
        if T<0:
            receiver.append(dict(j=j,T=T,passed=False,margin=None,groups=0));continue
        groups=[]
        for i in range(h):
            if i==j:continue
            v=[v for v in rows[i] if j in S[v]]
            if not v or not U[i]:continue
            beta=U[i]+max(X[x] for x in v)
            q=min(U[i],len(v))
            cap=F(q)
            if enhanced:
                raw=q*beta-q*(q+1)//2
                if all(len(S[x])==2 for x in v):
                    # The Mantel correction need NOT be monotone in q.
                    # Take its exact maximum over every possible count.
                    raw=max(k*beta-k*k+k*k//4 for k in range(q+1))
                cap=F(raw,beta)
            groups.append((beta,cap,i))
        z=cost=0;margins=[]
        for beta,cap,i in sorted(groups,reverse=True):
            if enhanced:
                # A nonprivate vertex has exactly one owner, even when
                # it is available to several of these senders.
                cap=min(cap,max(0,len(rows[j])-z))
            z+=cap;cost+=beta*cap
            margins.append(T*T-max(0,T-4*z)**2-8*cost)
            if enhanced and z==len(rows[j]):break
        margin=min(margins,default=0)
        receiver.append(dict(j=j,T=T,passed=margin>=0,margin=margin,groups=len(margins)))
    return dict(r=r,h=h,D=D,E=E,passed=all(x['passed'] for x in receiver),U=U,P=P,
                prefixes=sum(x['groups'] for x in receiver),receiver=receiver)

def cyclic(b):
    h=len(b)
    return [(i,(i+1+k%(h-1))%h) for i,bi in enumerate(b) for k in range(bi+(i==0))]

def heavy(b):
    h=len(b);S=[]
    # Every proper nonempty label subset loses at least two outgoing
    # units (two directed successor cycles). Thus strict Hall capacity
    # holds on every proper subset even with one extra owner at label 0.
    # Pack half the heavy units into the other heavy labels.
    for i,bi in enumerate(b):
        for k in range(bi+(i==0)):
            j=(i+1+max(0,k-2)%(h-1))%h
            if i<3 and k>=max(2,bi//2):j=(i+1+k%2)%3
            S.append((i,j))
    return S

def summarize(a):
    return {k:v for k,v in a.items() if k not in ('U','P','receiver')} | {
       'min_margin':str(min((x['margin'] for x in a['receiver'] if x['margin'] is not None),default=None)),
       'bad':[(x['j'],str(x['margin'])) for x in a['receiver'] if not x['passed']],
       'U_max':max(a['U'])}

def residual_budgets(r,b,S):
    h=len(b);D=len(S);assert all(len(s)==2 for s in S)
    a=[sum(i in v for v in S) for i in range(h)]
    assert sum(b)==D-1 and all(bi+1<=ai<=D for bi,ai in zip(b,a))
    Q=sum(x*x for x in b);P=sum(x*y for x,y in zip(b,a))
    U=h*r*(r-1)+r*h*(h-1)+2*h
    L0=h*r*(r-1)+r*D+D+2*r-1+Q-2*P+D
    C0=r*D+D+2*r-1-r*h*(h-1)-2*h
    m=Counter(tuple(sorted(v)) for v in S)
    v78=[];v81=[]
    for i,j in combinations(range(h),2):
        t=b[i]+b[j];s=t-m[i,j]
        assert s>0
        u=max(0,a[i]+a[j]-D);Z=max(0,D-r+t);g=max(0,u-max(b[i],b[j])-1)
        wi=r-b[i]-1+a[i];wj=r-b[j]-1+a[j]
        v78.append(4*D*(C0+Q)-(4*D+Z)*P+u*g*(4*D-2*Z-g))
        v81.append((wi+wj+s)*(r-s)-((r-b[i])*wi+(r-b[j])*wj+m[i,j]*(r+1-t)))
    assert max(v78)<0 and sum(max(0,x) for x in v81)<=U-L0
    return dict(top3=sum(b[:3]),P=P,Q=Q,reserve=U-L0,max_V78=max(v78),
                all_positive_pair_corrections=sum(max(0,x) for x in v81))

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
        for j in range(1,201):
            c=F(j,1000);X=threshold(q,c);P=threshold(2*q-2,c)
            if 5*c+X+P+E<1:good.append((c,X,P))
        if good:
            c,X,P=good[-1];out.append(dict(q=q,c=str(c),X=str(X),P=str(P)))
    return out

if __name__=='__main__':
    b=[180,95,90]+[18]*3+[17]*34
    base=check(998,b,cyclic(b),False);plus=check(998,b,cyclic(b))
    assert base['passed'] and base['prefixes']==1396
    assert min(x['margin'] for x in base['receiver'])==19096
    assert plus['passed'] and plus['prefixes']==1396
    assert min(x['margin'] for x in plus['receiver'])==F(1031808576,55225)
    print('V81_BASE',json.dumps(summarize(base)))
    print('V81_PLUS',json.dumps(summarize(plus)))
    b=[10]*29+[9];S=cyclic(b)
    S=[(*s,(s[1]+1)%len(b)) if i<200 else s for i,s in enumerate(S)]
    a=check(998,b,S)
    assert a['passed'] and a['E']==500
    print('TRIPLE',json.dumps(summarize(a)))
    b=[250,200,100]+[13]*3+[12]*34;S=heavy(b)
    a=check(998,b,S)
    assert not a['passed'] and [x['j'] for x in a['receiver'] if not x['passed']]==[0,1,2]
    print('RESIDUAL',json.dumps(summarize(a)))
    print('RESIDUAL_BUDGETS',json.dumps(residual_budgets(998,b,S)))
    print('UNIFORM',json.dumps(uniform_table()))
