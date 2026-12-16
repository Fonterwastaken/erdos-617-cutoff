from fractions import Fraction as F
E=F(1,997);B=F('1.002');a=F('.047');p=F('.057');q=F('.448');l=F('2.28')
assert p*p>a*a+E
assert (l*q-1+min(F(0),l-l*l/2)*a)*997>l/2
assert (q-(l-1)*a)*997>1
assert 2*a*F('.01')+F('.01')**2>=E
assert F('.494')<(1-E-F('.01'))/2
rows=[('.2','.098','.054','.23','.2','.022'),('.25','.110','.055','.235','.2','.012'),('.3','.120','.056','.2','.2','.027'),('.35','.130','.056','.18','.2','.031'),('.4','.139','.057','.17','.2','.032'),('.45','.147','.058','.14','.2','.035'),('.5','.155','.058','.12','.2','.037')]
def pay(t,z):
 y=min(z,t/2)
 return 2*t*y-2*y*y
for vals in rows:
 A,X,O,U,L,Q=map(F,vals);Y=A+F('.00001');den=1-X-O/2;c0=(X+O/2)/den;K=q-a*(c0+l/2)-E/2
 assert (X-E)**2>=a*A and X>E
 assert (Y-E)**2>=(A-E)**2+E*E
 assert O*(1-X-O/2)>a and B*(1-X-B/2)>a and den>0
 assert U>=O and U+X<K
 t=F('.494')-U;bl=O+X;bh=U+Y;CL=(X+O/2)*L;CH=bh*Q
 assert min(t,bl,bh,CL,CH)>0
 vals2=[pay(t,z)-c for c,z in [(CL,CL/bl),(CH,Q),(CL+CH,CL/bl+Q)]]
 assert min(vals2)>0
 print('EXACT',*vals,'light margin',float(K-U-X),'heavy margin',float(min(vals2)),
       'mixed incoming cap',CL/bl,'exact heavy margin',min(vals2))
R=997
assert F('.25')*R<250 and F('.235')*R<235
assert F('.012')*R<12 and F('.2')*R<200 and F(1,6)*R<167
assert F('.25')*R>=249 and F('.235')*R>=234
assert F('.012')*R>=11 and F('.2')*R>=199 and F(1,6)*R>=166
assert (F('.110')+F('.055')/2)*F('.2')/(F('.110')+F('.055'))==F(1,6)
print('PASS 7 exact all-support-type exclusion families, 21 heavy rectangle corners and integer disjunction at r=998')
