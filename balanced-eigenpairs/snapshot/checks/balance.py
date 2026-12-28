"""Small finite analogue of the balance argument in selection.tex.
Each state has a cost-zero loop. The other transition weights are
exp(-beta c_ij), normalized by row. The tree formula for the invariant
law therefore gives the minimum in-tree cost at each root, up to an
additive constant. We compare direct cut costs, path costs, and the
same costs written using a coboundary. Python 3.9+ standard library.
"""
from itertools import product
from random import Random

def trees(a,r):
    V=range(len(a))
    js=[i for i in V if i!=r]
    w=[]
    for edges in product(V,repeat=len(js)):
        succ=dict(zip(js,edges))
        good={r}
        for _ in js:
            good.update(i for i in js if succ[i] in good)
        if len(good)==len(a):
            w.append(sum(a[i][succ[i]] for i in js))
    assert len(w)==len(a)**(len(a)-2)
    return min(w)

def verify(a,v):
    n=len(a)
    roots=[trees(a,i) for i in range(n)]
    I=[r-min(roots) for r in roots]
    J=[I[i]+v[i] for i in range(n)]
    # Use the forward shift orientation, reversed from the preimage chain.
    R=[[a[j][i] for j in range(n)] for i in range(n)]
    H=[row[:] for row in R]
    for k,i,j in product(range(n),repeat=3):
        H[i][j]=min(H[i][j],H[i][k]+H[k][j])
    def flux(A,B):
        direct=min(R[i][j]+I[j] for i in A for j in B)
        path=min(H[i][j]+I[j] for i in A for j in B)
        adjusted=min((H[i][j]+v[i]-v[j])-v[i]+J[j] for i in A for j in B)
        assert direct==path==adjusted
        return path
    for mask in range(1,2**n-1):
        A={i for i in range(n) if mask>>i&1}
        B=set(range(n))-A
        assert flux(A,B)==flux(B,A)
    return 2**n-2

if __name__=='__main__':
    rng=Random(19)
    cuts=0
    for n in (3,4,5):
        for _ in range(50):
            a=[[rng.randrange(1,50) if i!=j else 0 for j in range(n)] for i in range(n)]
            cuts+=verify(a,[rng.randrange(-20,21) for i in range(n)])
    print("Finite balance checked on 150 directed graphs and",cuts,"oriented cuts")
