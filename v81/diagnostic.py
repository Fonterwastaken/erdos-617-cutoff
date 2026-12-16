"""Exact V81 arithmetic diagnostics. No graph realizability assertion."""
import json

def pair_diagnostic():
    r,h,D=998,22,998
    B,t,s,q=997,977,19,2973
    block=(q+s)*(r-s)
    outside=r*((h-2)*r-(B-t))
    upper=h*r*(r-1)+r*h*(h-1)+2*h
    assert (block,outside,upper,block+outside-upper)==(2929168,19900120,22351252,478036)
    return dict(block_lower=block,outside_lower=outside,total_lower=block+outside,
                upper=upper,contradiction=block+outside-upper)

def low_budget():
    cases=[]
    for D in range(4,24):
        for h in range(3,D):
            m=D-h
            c=m*(m+1)//2
            k=(m-1)**2//4
            N=((D-1+h)**2-4*h)//2
            margin=(997-c)**2-(997+k)*N
            slope=2*(997-c)-N
            assert margin>0 and slope>=0
            cases.append((margin,slope,D,h))
    assert len(cases)==210
    assert min(x[0] for x in cases)==70788
    assert min(x[1] for x in cases)==1068
    return dict(cases=len(cases),minimum_margin=min(x[0] for x in cases),
                minimum_monotonicity_slope=min(x[1] for x in cases))

def residual():
    # 40 labels with top-three deficit sum 365. A support multigraph,
    # not a realization satisfying all inherited graph restrictions.
    r,h,D,E=998,40,998,998
    B=D-1
    b=[180,95,90]+[18]*3+[17]*34
    assert len(b)==h and sum(b)==B
    w=[[0]*h for _ in range(h)]
    for i,bi in enumerate(b):
        for k in range(bi+(i==0)):
            j=(i+1+k%(h-1))%h
            w[i][j]+=1
            w[j][i]+=1
    a=[sum(row) for row in w]
    assert sum(a)==2*D and all(bi+1<=ai<=D for bi,ai in zip(b,a))
    # Every owner sends an edge to its cyclic successor. Hence every
    # nonempty proper label set has at least one outgoing crossing edge.
    # Since at most one label has an extra outgoing unit, D_J<=B_J.
    Q=sum(bi*bi for bi in b);P=sum(bi*ai for bi,ai in zip(b,a))
    C0=r*D+D+2*r-1-r*h*(h-1)-2*h
    upper=h*r*(r-1)+r*h*(h-1)+2*h
    baseline=h*r*(r-1)+r*E+D+2*r-1+Q-2*P+D
    margins=[]; corrections=[]; old_margins=[]
    for i in range(h):
        for j in range(i+1,h):
            t=b[i]+b[j];s=t-w[i][j]
            wi=r-b[i]-1+a[i];wj=r-b[j]-1+a[j]
            block=(wi+wj+s)*(r-s)
            delta=block-((r-b[i])*wi+(r-b[j])*wj+w[i][j]*(r+1-t))
            corrections.append(delta)
            margins.append(baseline+delta-upper)
            Z=max(0,D-r+t);u=max(0,a[i]+a[j]-D);g=max(0,u-max(b[i],b[j])-1)
            old_margins.append(4*D*(C0+Q)-(4*D+Z)*P+u*g*(4*D-2*Z-g))
    assert len(margins)==780
    assert (P,Q,upper,baseline,max(corrections),max(old_margins))==(
        84440,60323,41357200,40691678,-1792,-2326534320)
    # No positive correction, so every label-matching budget passes.
    assert max(corrections)<0 and max(old_margins)<0
    return dict(r=r,h=h,D=D,E=E,top3=sum(b[:3]),P=P,Q=Q,
                incidence_min=min(a),incidence_max=max(a),pairs=len(margins),
                global_reserve=upper-baseline,max_pair_correction=max(corrections),
                max_V78_left_minus_right=max(old_margins))

if __name__=="__main__":
    print("PAIR",json.dumps(pair_diagnostic()))
    print("LOW_BUDGET",json.dumps(low_budget()))
    print("RESIDUAL",json.dumps(residual()))
