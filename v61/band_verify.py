from fractions import Fraction as F
def W(b):return (119*b-1)//100
def lo(b):return max(997,(1000*b+46)//47)
def margin(R,b):return 100*R*(b+14)-100*W(b)*(R-25)-3094
assert 47*1808//1000==84
assert F('.02221')*1808==F('40.15568')
assert F('.02221')*1808<F('59.5') and F(997)>F('1.19')*25**2
m=[]
for b in range(1,85):
 assert lo(b)<=1808
 for R in [lo(b),1808]:
  v=margin(R,b);assert v>0;(m.append((v,R,b,W(b))))
assert min(m)==(51106,1808,79,94)
print('PASS 168 exact affine endpoint tests; min margin',min(m))
# Independently replay the whole integer band, not needed by affine proof.
count=0
for R in range(997,1809):
 for b in range(1,47*R//1000+1):
  assert margin(R,b)>0
  count+=1
print('PASS exhaustive independent integer replay',count,'allowed (R,b) pairs; excludes all-high .90 family under graph hypotheses')
