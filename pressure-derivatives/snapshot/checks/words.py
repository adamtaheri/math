"""Direct four-letter sums vs. the renewal identity, then an atom test.
Python 3.9+ standard library only. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("Run without -O")
# beta = 128 log 2. All weights needed up to length 9 are exact binary fractions.
N = 9
M = 5
units = 128
x = F(1, 2**units)
eta = x**M

def scan(word):
    # Charge at the second marker of a completed gap and clear on a switch.
    cost = 0
    last = None
    for i, letter in enumerate(word):
        s, b = divmod(letter, 2)
        if i and word[i-1]//2 != s:
            cost += M*units
            last = None
        if b:
            cost += units
            if last is not None:
                if s == 0 and i-last == 1:
                    cost += 64
                if s == 1 and i-last in (3,4):
                    cost += 16
                if s == 0 and i-last in (7,8):
                    cost += 1
            last = i
    return cost

# Independently get 1+W = (1-xR)/((1-z)(1-xR)-xz) by formal division.
def single(s):
    a = [F(1)] + [F(0)]*N
    if s == 0:
        a[1] -= x*(F(1,2**64)-1)
    j = 1
    while (n := 2**(j+1)-1) <= N:
        if j%2 == s:
            for k in range(n,min(n+1,N)+1):
                a[k] -= x*(F(1,2**(units//(2**n)))-1)
        j += 1
    d = [a[k]-a[k-1]-(x if k==1 else 0) for k in range(1,N+1)]
    w = [F(1)]
    for k in range(1,N+1):
        w.append(a[k] - sum(w[k-i]*d[i-1] for i in range(1,k+1)))
    return w

W = [single(0),single(1)]
joined = [[F(0)],[F(0)]]
for n in range(1,N+1):
    counts = [Counter(),Counter()]
    for word in product(range(4),repeat=n):
        counts[word[0]//2][scan(word)] += 1
    for s in range(2):
        rhs = W[s][n]+eta*sum(W[s][k]*joined[1-s][n-k] for k in range(1,n))
        joined[s].append(rhs)
        assert rhs == sum(F(count,2**price) for price,count in counts[s].items())
print("Exact four-letter renewal test:",sum(4**n for n in range(1,N+1)),"words, both starting phases")

scores = (-1,0,0,0,0,1)
def moment(k):
    return F(sum(z**k for z in scores),6)
assert moment(2)==F(1,3)
assert moment(1)==moment(3)==moment(4)-3*moment(2)**2==0
walk = Counter({0:1})
for n in range(1,61):
    nxt = Counter()
    for y,count in walk.items():
        for z in scores:
            nxt[y+z] += count
    walk = nxt
    atom = sum(comb(n,2*i)*comb(2*i,i)*4**(n-2*i) for i in range(n//2+1))
    assert atom == walk[0] and atom > 0
    assert 2*sum(c for y,c in walk.items() if y<0) == 6**n-atom
print("Six-symbol product test: cumulants and strict-CDF atom counts through length 60")
