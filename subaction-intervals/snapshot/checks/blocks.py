"""Exact rational and integer diagnostics for the six-letter blocks
and the signed-moment identity.
These do not address the infinite recursion or asymptotic statements.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter

A=[1]+[3]*8
C=[2]*5+[4]*4
assert Counter(A)-Counter(C)==Counter({1:1,3:8})
for k in range(1,100):
    z=F(k,100)
    b=sum(z**i-z**j for i,j in zip(A,C))
    assert b==z*(1-z)*(1-2*z)**2
    assert (b==0)==(k==50)
    for m in range(7):
        def D(n):
            return sum(z**(i*n)-z**(j*n) for i,j in zip(A,C))
        assert D(m)-D(m+1)==sum((1-z**i)*z**(i*m)-(1-z**j)*z**(j*m)
                                  for i,j in zip(A,C))
print("99 rational block tests and 693 signed moment identities passed")

def cost_units(word):
    # beta=4096 log 2, T_1=4096, no tuning at the first nine distances.
    # Marker costs 1 (neutral), 2 (active), switch cost 6.
    price=0
    previous=None
    for t,letter in enumerate(word):
        phase,kind=divmod(letter,3)
        if t and phase!=word[t-1]//3:
            previous=None
            price+=4096*6
        if kind:
            price+=kind*4096
            if kind==2 and previous is not None and word[previous]%3==2:
                price+=(C if phase else A)[t-previous-1]
            previous=t
    return price

# Work in the polynomial semiring of the formal variable 2^(-1).
# Integer exponents are total costs in the chosen units.
def add(to,other,extra=0):
    for cost,n in other.items():
        to[cost+extra]+=n
terms={(phase,0,0):Counter({0:1}) for phase in range(2)}
for length in range(1,7):
    result=Counter()
    for w in product(range(6),repeat=length):
        result[cost_units(w)]+=1
    follow={}
    for (s,last,gap),poly in terms.items():
        for t,i in product(range(2),range(3)):
            if length==1 and t!=s: continue
            extra=4096*(6*(t!=s)+i)
            if last==2 and t==s and i==2:
                extra+=(A if s==0 else C)[gap]
            if i: state=(t,i,0)
            elif t!=s or not last: state=(t,0,0)
            else: state=(t,last,gap+1)
            add(follow.setdefault(state,Counter()),poly,extra)
    terms=follow
    combined=Counter()
    for values in terms.values(): add(combined,values)
    assert result==combined and sum(result.values())==6**length
print("Six letters, direct and finite-state cost counts agree on",sum(6**i for i in range(1,7)),"words")
