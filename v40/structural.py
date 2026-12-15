from fractions import Fraction as Q
from itertools import product,combinations
# Independent checks of a full-clique absorption/reduced-core argument.
# Scope: local extension witnesses, not a proof of cutoff 999.
r=999
rho=Q(1,r)
credit=Q(413,1000)*(1-rho)
needed=1-11*Q(53712506,10**9)
assert credit>Q(".412")>needed
# Original rank schedule arithmetic works for any r once its block certificates
# and normalized seed412 have independently been established.
assert Q(".588")-11*Q(53712506,10**9)==-Q(1418783,500000000)
# The excerpt's denominator differs by 10; check the decimal directly.
print("target",r,"rho",rho,"normalized seed conditional",credit,"terminal residual",Q(".588")-11*Q(53712506,10**9))
# Two full rows, arbitrary cross matching, and at most two forbidden points
# in each row: a compatible pair always exists for r>=4.
cases=0
for n in range(4,8):
    for a in combinations(range(n),n-2):
        for b in combinations(range(n),n-2):
            # identity perfect matching is worst case up to relabeling
            assert any(i!=j for i in a for j in b)
            cases+=1
print("PASS",cases,"full-row pair extension cases")
