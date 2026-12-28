"""Exact finite-word check. Python standard library only.

Checks the unrestricted renewal identity through z^9 as a polynomial
identity in X=exp(-beta/128) and Y=exp(-beta*M). Up to this length
all possible additional gap costs are multiples of 1/128.
"""
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O so the bounds are checked.")

L = 9

# A monomial is indexed by the powers of z, X, Y.
def term(degree=0, cost=0, jumps=0, value=1):
    return {(degree,cost,jumps):value}

def plus(*fs):
    c = Counter()
    for f in fs:
        c.update(f)
    return {m:v for m,v in c.items() if v}

def times(f,g):
    c=Counter()
    for (d,e,w),a in f.items():
        for (i,j,k),b in g.items():
            if i+d <= L:
                c[d+i,e+j,w+k]+=a*b
    return {m:v for m,v in c.items() if v}

def neg(f):
    return {m:-a for m,a in f.items()}

def by_words():
    out=Counter()
    alphabet=list(product((0,1),repeat=2))
    for size in range(L+1):
        for word in product(alphabet,repeat=size):
            cost=changes=0
            for i,(phase,bit) in enumerate(word):
                if i and phase!=word[i-1][0]:
                    changes+=1
                if not bit:
                    continue
                cost+=128
                for j in range(i+1,size):
                    if word[j][0]!=phase:
                        break
                    if word[j][1]:
                        cost+={(0,1):64,(1,3):16,(1,4):16,(0,7):1,(0,8):1}.get((phase,j-i),0)
                        break
            out[size,cost,changes]+=1
    return out

def numerator_denominator(s):
    gaps={1:64} if s==0 else {}
    for j in (1,2):
        n=2**(j+1)-1
        if j%2==s:
            for m in (n,n+1):
                gaps[m]=128//(2**n)
    R=plus(*(plus(term(i,j),term(i,value=-1)) for i,j in gaps.items()))
    z,x=term(1),term(cost=128)
    A=plus(term(),neg(times(x,R)))
    return times(z,plus(A,x)),plus(times(plus(term(),neg(z)),A),neg(times(z,x)))

if __name__=='__main__':
    words=by_words()
    assert sum(words.values()) == sum(4**k for k in range(L+1))
    n0,h0=numerator_denominator(0)
    n1,h1=numerator_denominator(1)
    nn=times(n0,n1)
    denom=plus(times(h0,h1),neg(times(term(jumps=2),nn)))
    lhs=times(denom,plus(words,neg(term())))
    rhs=plus(times(n0,h1),times(n1,h0),times(term(jumps=1,value=2),nn))
    assert lhs==rhs
    print(sum(words.values()), "words (including empty) checked through length",L)
    print("All coefficients of the cleared two-phase identity agree.")
