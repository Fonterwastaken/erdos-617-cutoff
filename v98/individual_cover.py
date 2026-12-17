"""V98: outward-rounded exact certificate with per-owner quantile denominators.
Only exact-double support multisets. A passing test excludes all actual graphs
realizing that multiset in the written weighted-core class. Not exhaustive."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"v86"))
import weighted_receiver as prior
from collections import Counter
from fractions import Fraction as F
from math import comb,isqrt
import json

SCALE=10000

def key(i,j):return tuple(sorted((i,j)))

def prefix(xs):
    a=[0]
    for x in xs:a.append(a[-1]+x)
    return a

def ceil_sqrt(n):
    k=isqrt(n)
    return k+(k*k<n)

def check(r,b,S):
    R=r-1;h=len(b)
    assert all(len(set(T))==2 for T in S)
    assert all(x>=1 for x in b)
    assert len(S)==sum(b)+1
    cnt=Counter(tuple(sorted(T)) for T in S)
    C=prior.ch.quantiles(r,b,S)
    a=[sum(n for T,n in cnt.items() if i in T) for i in range(h)]
    def margins(i,j=None):
        return sorted([x-k//2 for T,cs in C.items()
                       if i in T and (j is None or j not in T)
                       for k,x in enumerate(cs)],reverse=True)
    U=[max([0]+[k for k,s in enumerate(prefix(margins(i)))
                 if R*(k-bi)<=s+comb(k,2)]) for i,bi in enumerate(b)]
    cond={}
    for (i,j),cs in C.items():
        for s,t in [(i,j),(j,i)]:
            other=prefix(margins(s,t))
            grp=prefix([x-k//2 for k,x in enumerate(cs)])
            caps=[]
            for q in range(1,len(cs)+1):
                caps.append(max([0]+[q+n for n,p in enumerate(other)
                    if R*(q+n-b[s])<=grp[q]+p+comb(q+n,2)]))
            cond[s,t]=caps
    Ps=[ceil_sqrt(R+(bi-1)**2) for bi in b]

    def segments(i,j,o):
        T=key(i,j)
        if T not in cnt:return []
        qlo=max(1,cnt[T]-o)
        qhi=min(cnt[T],a[j]-o)
        qs=[(q,cond[i,j][q-1]) for q in range(qlo,qhi+1)
            if cond[i,j][q-1]>=q]
        if not qs:return []
        upper=max(v for q,v in qs)
        out=[]
        # Receiver of smaller (deficit,index) is preferred.
        others=sorted([(cnt[key(i,k)],
             Ps[j] if (b[j],j)<(b[k],k) else
             min(Ps[j],(R+(b[j]-1)*(b[k]-1))//(Ps[k]+1)))
             for k in range(h) if k not in (i,j) and key(i,k) in cnt],
             key=lambda x:x[1],reverse=True)
        mq=max(q for q,v in qs)
        def add(slope,n,beta):
            if n>0:
                assert beta>0
                # Outward rounding: cap n/beta <= ceil(SCALE*n/beta)/SCALE.
                out.append((slope,(SCALE*n+beta-1)//beta))
        wm=[-1]*(mq+2)
        for q,v in qs:wm[q]=v-q
        for k in range(mq-1,0,-1):wm[k]=max(wm[k],wm[k+1])
        for k in range(1,mq+1):
            x=C[T][k-1]
            beta=upper+x
            weak=wm[k]
            strong=x+mq-k
            total=min(beta,weak+strong)
            assert 0<=weak<=total<=beta
            used=0
            for n,p in others:
                z=min(n,weak-used)
                if z<=0:break
                add(beta+p,z,beta);used+=z
            add(beta,total-used,beta)
        return out

    def receiver(j):
        bad=0;worst=0;info=None;prefixes=0
        for o in range(U[j]+1):
            cap=(a[j]-o)*SCALE
            seg=[x for i in range(h) if i!=j for x in segments(i,j,o)]
            Z=cost=local=0
            for slope,bound in sorted(seg,reverse=True):
                z=min(bound,cap-Z)
                if z<=0:continue
                Z+=z;cost+=slope*z
                # Exact scaled reserve minus effective incoming cost.
                # Reserve T0*Z-2*(1-1/h)*Z^2 in unscaled mass units.
                m=h*SCALE*((R-1+b[j]-2*o)*Z-cost)-2*(h-1)*Z*Z
                prefixes+=1
                local=min(local,m)
                if m<worst:worst=m;info=(o,Z,cost)
                if Z>=cap:break
            if local<0:bad+=1
        return dict(j=j,bad=bad,worst=worst,info=info,prefixes=prefixes)

    rows=[receiver(j) for j in range(h)]
    unit=h*SCALE*SCALE
    loss=F(-sum(x["worst"] for x in rows),unit)
    return dict(excluded=loss<R,loss=str(loss),margin=str(R-loss),
      prefixes=sum(x["prefixes"] for x in rows),owner_caps=U[:3],
      bad=[dict(j=x["j"],bad=x["bad"],worst=str(F(x["worst"],unit)),
                prefixes=x["prefixes"],info=x["info"]) for x in rows if x["bad"]])

if __name__=="__main__":
    b,S=prior.residual()
    result=check(998,b,S)
    assert result["excluded"]
    assert result["owner_caps"]==[317,245,112]
    assert result["prefixes"]==3331619
    assert result["loss"]=="1567699053579/2000000000"
    assert result["margin"]=="426300946421/2000000000"
    assert result["bad"]==[
      dict(j=0,bad=51,worst="-13806412239/20000000",
           prefixes=1504690,info=(317,109010,71300106)),
      dict(j=1,bad=16,worst="-187057829679/2000000000",
           prefixes=1106832,info=(245,57931,41180155))]
    print("V85_RESIDUAL_EXCLUDED",json.dumps(result),flush=True)
