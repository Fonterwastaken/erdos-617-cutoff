"""Exact rank-gate coverage, separate from validity of arithmetic rows.

Reads the upstream schedule at the pinned revision in V75. No floats are
used in acceptance. A profile is a sorted nonnegative integer list of
length at most r with sum <= r-1. It is not necessarily a realizable graph.
"""
import csv
import json
import sys
from fractions import Fraction
from pathlib import Path

def read_schedule(path):
    with open(path) as src:
        return [(int(row["N"]), Fraction(row["B"]), Fraction(row["a"]))
                for row in csv.DictReader(src, delimiter="\t")]

def applies(tests, r, b):
    b = b + [0]*(r-len(b))
    return [(n, cap, price) for n,cap,price in tests
            if sum(b[n:])*cap.denominator < r*cap.numerator
            and b[n]*price.denominator <= r*price.numerator]

def solve(tests, r, h=None):
    """Minimum tail at rank 3 among all profiles avoiding every gate.

    dp[n][t] is the minimum allowable preceding deficit required to
    complete the nonincreasing remaining sequence with sum t, avoiding
    all gates at ranks >= n. Infinity means impossible.
    """
    h = r if h is None else h
    assert 14 < h <= r
    inf = r+1
    dp = [[inf]*r for _ in range(15)]
    choices = [[-1]*r for _ in range(14)]
    dp[14] = [(t+h-15)//(h-14) for t in range(r)]
    by_rank = {n: [(cap,price) for k,cap,price in tests if k == n]
               for n in range(3,14)}
    for n in range(13,2,-1):
        for t in range(r):
            lower = max([0] + [r*price.numerator//price.denominator+1
                       for cap,price in by_rank[n]
                       if t*cap.denominator < r*cap.numerator])
            for d in range(lower,t+1):
                if dp[n+1][t-d] <= d:
                    dp[n][t] = d
                    choices[n][t] = d
                    break
    t3 = next((t for t in range(r) if 3*dp[3][t]+t <= r-1), None)
    if t3 is None:
        return {"r":r,"h":h,"all_profiles_hit":True}
    t = t3
    tail = []
    for n in range(3,14):
        d = choices[n][t]
        tail.append(d)
        t -= d
    while t:
        d = min(t,tail[-1])
        assert d>0
        tail.append(d)
        t -= d
    top = r-1-t3
    d = dp[3][t3]
    b = [top-2*d,d,d]+tail
    assert len(b)<=h and sum(b)==r-1 and b==sorted(b,reverse=True)
    assert not applies(tests,r,b)
    from collections import Counter
    return {"r":r,"h":h,"min_avoiding_tail3":t3,
            "max_avoiding_top3":top,"sufficient_top3":top+1,
            "witness_counts":sorted(Counter(x for x in b if x).items(),reverse=True)}

def main():
    root=Path(sys.argv[1])
    tests=read_schedule(root/"tables/schedule.tsv")
    assert len(tests)==40
    profile=[180,95,90,40]+[37]*16
    assert sum(profile)==997 and not applies(tests,998,profile)
    assert all(sum(profile[n:])*cap.denominator>=998*cap.numerator
               for n,cap,_ in tests)
    for r in [998,1200,1500,1750,1760]:
        result=solve(tests,r)
        print("COVER",json.dumps(result))
        if r==998:
            assert result["min_avoiding_tail3"]==563
            assert result["max_avoiding_top3"]==434
    for h in [18,20,25,30,40,50,100,300]:
        print("RANK_LIMIT",json.dumps(solve(tests,998,h)))
    with open(root/"tables/rows.tsv") as src:
        rows=list(csv.reader(src,delimiter="\t"))[1:]
    scales=[]
    for row in rows:
        a,w=Fraction(row[6]),Fraction(row[8])
        gap=w*w-a*a
        assert gap>0
        scales.append(gap.denominator//gap.numerator+1)
    assert len(scales)==279 and sum(x>998 for x in scales)==39
    print("SQUARE_GUARD",json.dumps({"rows":len(scales),
          "fail_998":sum(x>998 for x in scales),
          "fail_1500":sum(x>1500 for x in scales),
          "first_block_min_scales":scales[:5]}))

if __name__=="__main__":
    main()
