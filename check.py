"""Check the product bounds against exact cylinder lengths independently."""
from itertools import product
from fractions import Fraction as F
from math import prod

def prob(k,r):
    return F(k,k+1+r)

def beta(a,b,r):
    return sum(F(1+r,(d+r)*(d+r+1))*prob(b,F(1,d+r))
               for d in range(1,a+1))/prob(a,r)

def cylinder(w):
    p,q=0,1
    for d in w:
        p,q=q,d*q+p
    return F(1,q*(q+p))

def check(caps):
    exact=sum(cylinder(w) for w in product(*(range(1,a+1) for a in caps)))
    def bound(r):
        return prob(caps[0],0)*prod(beta(a,b,r) for a,b in zip(caps,caps[1:]))
    sharp=bound(1) if len(caps)==1 else bound(1)*beta(*caps[:2],0)/beta(*caps[:2],1)
    old=prod(prob(a,0) for a in caps)
    if not bound(0)<=exact<=sharp<=bound(1)<=old:
        raise ArithmeticError(caps)
    return [bound(0),exact,sharp,bound(1),old]

for n in range(1,6):
    for caps in product(range(1,5),repeat=n):
        check(caps)
print("All 1364 schedules passed.")
for n in (2,5,10):
    print(n, *(f"{float(q):.8f}" for q in check([2]*n)))
