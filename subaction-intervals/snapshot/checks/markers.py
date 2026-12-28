"""Exact checks of the ten-symbol model in intervals.tex. Python 3.9+.
With beta = 32 log 2 every weight needed here is a power of 1/2.
One path enumerates words with a single scan. A second path uses
coefficients of the matrix formal series. No floating point is used.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product

N=5
bits=32
switch=7
b=[1,1,3,1]
w=[F(1,2**(bits*cost)) for cost in b]
eta=F(1,2**(bits*switch))

def direct(word):
    """Each letter has phase letter//5 and type letter%5. Type 0 is blank."""
    total=0
    prev=-1
    for t,symbol in enumerate(word):
        s,i=divmod(symbol,5)
        if t and word[t-1]//5!=s:
            total+=7*32
            prev=-1
        if i:
            total+=96 if i==3 else 32
            if prev>=0:
                j=word[prev]%5
                gap=t-prev
                if j<=2 and i<=2:
                    v=(s==0 and j==i==2) or (s==1 and j==1 and i==2)
                    if v and gap in (3,4): total+=4
                    if not v and gap==1: total+=16
                elif s==1 and i==j==3:
                    total+=32>>gap
            prev=t
    return total

def phase(s):
    def R(i,j,n):
        if i==j==2 and s==1: return F(1,2**(bits//(2**n)))-1
        if i>=2 or j>=2: return 0
        # The first two matrix rows are ordered by earlier marker.
        block=(("UU","UV"),("UV","UU"))[s][i][j]
        surcharge={"U":{1:F(1,2)}, "V":{3:F(1,8),4:F(1,8)}}[block].get(n,0)
        k=bits*surcharge
        assert int(k)==k
        return F(1,2**int(k))-1
    # y_i=1+sum_j R_ij w_j y_j, G=sum_i w_i y_i.
    y=[[F(1)] for _ in w]
    for m in range(1,N):
        for i in range(4):
            y[i].append(sum(R(i,j,n)*w[j]*y[j][m-n]
                            for j in range(4) for n in range(1,m+1)))
    G=[sum(w[i]*y[i][m] for i in range(4)) for m in range(N)]
    Z=[F(1)]
    for m in range(1,N+1):
        Z.append(Z[m-1]+sum(G[d]*Z[m-1-d] for d in range(m)))
    Z[0]=0
    return Z

def squared(x,u,v):
    def g(a,b,c,d):
        return x*(2-x*(a+d)+x*(b+c))/((1-x*a)*(1-x*d)-x*x*b*c)
    L=g(u,u,u,v)-g(u,v,u,u)
    D=u-v
    H=(3*u+v)/2
    a=H+x*D**2/(4+2*x*D)
    b=H-x*D**2/(4-2*x*D)
    assert L==x**3*D**2/((1-x*x*D*D/4)*(1-x*a)*(1-x*b))
    assert (L==0)==(u==v)

def main():
    Z=[phase(0),phase(1)]
    A=[[F(0)],[F(0)]]
    for n in range(1,N+1):
        by_final=[Counter(),Counter()]
        for word in product(range(10),repeat=n):
            by_final[word[-1]//5][direct(word)]+=1
        for s in (0,1):
            term=Z[s][n]+eta*sum(Z[s][j]*A[1-s][n-j] for j in range(1,n))
            assert term==sum(F(count,2**k) for k,count in by_final[s].items())
            A[s].append(term)
        print("length",n,"words",10**n,"both final phases agree")
    for i,j,k in product(range(1,6),range(9),range(9)):
        squared(F(i,64),-F(j,7),-F(k,7))
    print("405 exact rational tests of the squared difference passed")
if __name__=="__main__": main()
