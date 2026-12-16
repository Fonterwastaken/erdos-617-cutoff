from fractions import Fraction as F
E=F(1,997);B=F('1.002');a=F('.047');P=F('.057');x0=F('.047012');Sr=F('.00358')
A0=1-a-E-P;Z0=1-a
assert P*P>a*a+E and A0>0
assert Sr*Sr>=E*E+a*E/4
assert (x0-E)**2>=(a-E)**2+E*E
assert F('.4709')<(1-E-P)/2
assert 2*a*F('.01')+F('.01')**2>=E
assert F('.494')<(1-E-F('.01'))/2
def pay(t,z):
 y=min(z,t/2)
 return 2*t*y-2*y*y
def corners(t,bl,bh,C,Q):
 assert min(t,bl,bh,C,Q)>0
 return [pay(t,C/bl)-C,pay(t,Q)-bh*Q,pay(t,C/bl+Q)-C-bh*Q]
def light(A,X,O,U,QL):
 den=1-X-O/2;c0=(X+O/2)/den
 assert E<X and (X-E)**2>=a*A and 0<O<=U<=B
 assert 0<den and a<=X+O/2
 assert O*den>a and B*(1-X-B/2)>a
 C=min(c0*B,(O/A0+x0/Z0)*c0*B+(1+O+E)*B*(E/A0+(E+Sr)/Z0))
 margins=corners(F('.4709')-O,O+x0,U+X,C,QL)
 assert min(margins)>0,(A,U,QL,margins)
 return margins
rows=[('.2','.098','.054','.55','.22','.22','.2','.025','.08'),
('.25','.110','.055','.55','.22','.22','.2','.02','.075'),
('.3','.120','.056','.50','.20','.20','.20','.027','.09'),
('.35','.130','.056','.50','.18','.18','.20','.031','.085'),
('.4','.139','.057','.55','.17','.17','.20','.032','.06'),
('.45','.147','.058','.55','.14','.14','.20','.035','.055'),
('.5','.155','.058','.60','.12','.12','.20','.037','.03'),
('.6','.170','.060','.60','.10','.10','.15','.02','.02')]
all_margins=[]
for row in rows:
 A,X,O,U,Vr,Vs,L,QH,QL=map(F,row);Y=A+F('.00001')
 assert (Y-E)**2>=(A-E)**2+E*E and E<A<=Y
 assert 0<Vr<=U and 0<Vs<=U
 lm=light(A,X,O,U,QL)
 hm=corners(F('.494')-Vr,O+X,Vs+Y,(X+O/2)*L,QH)
 assert min(hm)>0
 all_margins+=lm+hm
 print('EXACT general',*row,'light min',float(min(lm)),'heavy min',float(min(hm)))
auto=[('.2','.098','.054','.270','.460'),('.25','.110','.055','.360','.320'),
('.3','.120','.056','.465','.160'),('.32','.124','.056','.530','.080')]
for row in auto:
 A,X,O,U,z=map(F,row)
 assert U*(1-X-U/2)>A and B*(1-X-B/2)>A
 delta=1-z-min(X,z)-(A+a)/4
 assert delta>0
 QL=(a+17*E)/delta
 lm=light(A,X,O,U,QL);all_margins+=lm
 print('EXACT low-cost',*row,'derived group cap',QL,float(QL),'min margin',float(min(lm)))
assert len(all_margins)==60
print('PASS 8 general and 4 automatic low-cost families, 60 exact corner comparisons; min',float(min(all_margins)))
