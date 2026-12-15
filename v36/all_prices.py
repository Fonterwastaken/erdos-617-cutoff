from fractions import Fraction as F
q=F(".945");z=F(".292");m=F(".54");price=F(".05")
for U,expected in [(F(".066"),F(78892813819530763164,144937690413904322275)),(F("0.065529998218"),F(9467137658343691579680000000,17268666535534883492914995829))]:
    x=z*z/U;c=1-z*z/q**2;w=z/(q*c);alpha=2*x*x*U/q**2
    assert m+price/U-x>0 and 0<alpha/c**2<x
    bound=w*x+alpha*w/c**2
    assert bound==expected and bound>m
    print("ALL-PRICE ARCHITECTURE BARRIER",U,bound,float(bound))
# initial-credit template ceiling at r=3800
eps=F(1,3800)
ceiling=(1-2*eps)**2/4
assert ceiling<F(".25")<1-F(".001")-11*F(".065")
print("PAIR TEMPLATE CEILING",ceiling,float(ceiling))
