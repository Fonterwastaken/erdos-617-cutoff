"""Exact arithmetic diagnostics for V77, not graph feasibility tests."""
from collections import Counter
import json

def sqmin(total,n):
    assert n>0 and total>=0
    q,u=divmod(total,n)
    return (n-u)*q*q+u*(q+1)**2

def concentration(r,h,D):
    # For D=E=r all nonprivate vertices are doubles.
    # For general D this uses the topTwoBudget coefficient premise.
    B=D-1
    rhs=r*h*(h-1)+2*h
    for t in range(B+1):
        Q=sqmin(t,2)+sqmin(B-t,h-2)
        if (r+2-2*t)*D+2*r-1+Q<=rhs:
            return dict(r=r,h=h,D=D,top2=t,
                        top3=t+(B-t+h-3)//(h-2),square_lower=Q)
    return None

def profile(r,b):
    b=sorted(b,reverse=True)
    h=len(b);D=sum(b)+1;Q=sum(x*x for x in b)
    assert D==r
    rhs=r*h*(h-1)+2*h
    t=sum(b[:2])
    lhs=(r+2-2*t)*D+2*r-1+Q
    return dict(r=r,h=h,D=D,counts=sorted(Counter(b).items(),reverse=True),
                top2=t,top3=sum(b[:3]),square_sum=Q,lhs=lhs,rhs=rhs,
                violation=lhs-rhs,
                needed_top2=( (r+2)*D+2*r-1+Q-rhs+2*D-1)//(2*D))

def old_support_distribution():
    r=998;R=r-1
    b=[180,95,90]+[37]*16+[40]
    h=len(b);D=sum(b)+1
    w=[[0]*h for _ in range(h)]
    for i,bi in enumerate(b):
        js=[j for j in range(h) if i!=j]
        for t in range(bi+(i==0)):
            j=js[t%(h-1)]
            w[i][j]+=1;w[j][i]+=1
    n=h*r+1
    total_upper=n*(n-1)-2*R*(r*h*(h-1)//2+h)
    priv_min=sum((r-bi)*(r-bi-1+sum(w[i])) for i,bi in enumerate(b))
    nonprivate_min=sum(w[i][j]*(r+1-b[i]-b[j])
                       for i in range(h) for j in range(i+1,h))
    deficit=priv_min+nonprivate_min-total_upper
    priv_count=h*r-sum(b)
    swap=(deficit+priv_count-1)//priv_count
    assert (total_upper,priv_min,nonprivate_min,deficit,swap)==(
        20279400,19853973,874833,449406,24)
    return dict(total_degree_upper=total_upper,private_if_minimal=priv_min,
                nonprivate_lower=nonprivate_min,gap=deficit,
                private_count=priv_count,forced_degree_decrease=swap,
                new_weighted_excess_at_most=D-swap)

def main():
    for h in [18,19,20,21,22,25,30,40]:
        print("CONCENTRATION",json.dumps(concentration(998,h,998)))
    a=profile(998,[180,95,90]+[37]*16+[40])
    b=profile(998,[362,36,36,36]+[33]*15+[32])
    assert a["violation"]==144844 and b["violation"]==-21402
    assert concentration(998,20,998)["top3"]==390
    print("PROFILE",json.dumps(a))
    print("PROFILE",json.dumps(b))
    print("SWAP",json.dumps(old_support_distribution()))
    # Weighted support star bound: D<=E<=r.
    print("RANK",json.dumps({"r":998,"hmax":(7*998-4)//8}))

if __name__=="__main__":
    main()
