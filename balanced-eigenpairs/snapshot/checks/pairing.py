"""Exact finite diagnostics for Sections 6–8 of selection.tex.
Enumerate all integer potentials on small directed networks, recover
a unique pair by all cuts and independently by rooted trees. Then test
the positive-sum perturbation identity on rational transfer matrices.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from balance import trees

def cuts(v,j,g):
    n=len(g)
    for mask in range(1,(1<<n)-1):
        a=[i for i in range(n) if mask>>i&1]
        b=[i for i in range(n) if not mask>>i&1]
        def cost(A,B):
            return min(g[x][y]-v[x]+j[y] for x in A for y in B)
        if cost(a,b)!=cost(b,a):
            return False
    return True

def matcheck(g,rng):
    n=len(g)
    R=range(n)
    # Each V and J must be dominated by the barrier. Pin their first value at zero.
    dom=[v for v in product(*[range(-g[0][i], g[i][0]+1) for i in R])
         if all(v[i]-v[j]<=g[i][j] for i,j in product(R,repeat=2))]
    images=set()
    for j in dom:
        edges=[[g[i][k]+j[k]-j[i] for k in R] for i in R]
        u=[trees(edges,i) for i in R]
        v=tuple(j[i]-u[i]+u[0] for i in R)
        assert v in dom
        assert [w for w in dom if cuts(w,j,g)]==[v]
        images.add(v)
    assert images==set(dom)
    # L uses columns as predecessors. beta = log 2, m = 0.
    mat=[[F(1,2**g[i][k]) for i in R] for k in R]
    def apply(x):
        return [sum(mat[i][j]*x[j] for j in R) for i in R]
    def build(v,m):
        e=[F(2)**a for a in v]
        p=[e]
        for _ in range(m):
            p.append(apply(p[-1]))
        z=max(p[-1][j]/e[j] for j in R)
        # Rational upper surrogate for exp(c_n) retains the exact sum inequalities.
        c=next(F(l,32) for l in range(32,32*n+1) if F(l,32)**m>=z)
        s=[sum(p[k][j]/c**k for k in range(m)) for j in R]
        return c,s
    c,U=build(rng.choice(dom),4)
    d,W=build(rng.choice(dom),5)
    for k in range(6):
        S=[(k*u+(5-k)*w)/5 for u,w in zip(U,W)]
        h=apply(S)
        factors=[h[i]/S[i] for i in R]
        assert 1<=min(factors)<=max(factors)<=max(c,d)
        assert apply([h[i]/factors[i] for i in R])==h
    return len(dom)

def main():
    rng=Random(352)
    total=0
    count=0
    for n in (2,3,4):
        for _ in range(6):
            g=[[0 if i==j else rng.randint(1,3) for j in range(n)] for i in range(n)]
            for k,i,j in product(range(n),repeat=3):
                g[i][j]=min(g[i][j],g[i][k]+g[k][j])
            total+=matcheck(g,rng)
            count+=1
    print("Matched trees and all cuts on",count,"graphs and",total,"integer dual targets")
    print("Verified",6*count,"rational interpolations and eigenfunction identities")
    cases=0
    for p,A in product(range(2,8),range(2,8)):
        for t in range(1,A):
            for b in (1,2,4,8):
                ratio=(p+F(1,2**(b*(A-t))))/(1+p*F(1,2**(b*(A+t))))
                assert (ratio>p)==(2**(b*t)>p)
                cases+=1
    print("Checked",cases,"instances of the sharpness comparison")
if __name__=="__main__": main()
