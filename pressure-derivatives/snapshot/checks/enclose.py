"""Pressure jets for the infinite table. Python 3.12, python-flint 0.8.0.
Run with assertions enabled. Finite Arb ball checks at three temperatures.
The proof of the asymptotic results in the paper is analytic.
"""
from flint import arb as A, arb_series as J, ctx
from math import factorial
if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec = 2800
ctx.cap = 5
# Exact decimal coordinates. Their precision as crossing estimates is immaterial.
B = A("89.4187679163906088803372716578128905371143218833698582460260575813248500066050135063662679444395939529154690378955253577650106452494235107815205723480559480184032356180975954470101726197505500799")
gaps = [[(1, A(1)/2)], []]
for j in range(1, 12):
    n = 2**(j+1)-1
    gaps[j%2].extend([(n,A(2)**(-n)), (n+1,A(2)**(-n))])

def rates(b,p):
    # On |t| <= 1, the two polynomial inputs satisfy |beta| <= 91,
    # Re beta >= 0 and |p| <= .01 by the checks below. The omitted terms
    # of each R are bounded by 182 exp(-.68 n), n >= 8191, using
    # a_n <= 2^(1-n). The sum is < 10^-2300. Cauchy gives that same
    # allowance per coefficient of the power series through degree 4.
    assert 89 < b[0] < 90 and sum(abs(b[i]) for i in range(1,5)) < 1
    assert sum(abs(p[i]) for i in range(5)) < A('0.01')
    values = []
    for table in gaps:
        r = J([A(0,"1e-2300") for _ in range(5)])
        for n,a in table:
            r += ((-a*b).exp()-1)*(-n*p).exp()
        values.append(1+1/(b.exp()-r))
    return values

def equation(b,p,M):
    u,v = rates(b,p)
    z = p.exp()
    return (z-u)*(z-v)-(-2*M*b).exp()*u*v, z-u, z-v

def evaluate(M,step,offset):
    b = B + offset*step
    # Locate a candidate via the larger quadratic root. No error estimate
    # for the iteration is needed. Check both bracket endpoints afterward.
    p = (-b).exp().mid()
    for _ in range(10):
        u,v = [a[0] for a in rates(J([b]), J([p]))]
        p = ((u+v)/2+(((u-v)/2)**2+(-2*M*b).exp()*u*v).sqrt()).log().mid()
    radius = A("1e-610")
    for sign in [-1,1]:
        F, U, V = equation(J([b]), J([p+sign*radius]), M)
        assert p > radius and U[0] > 0 and V[0] > 0 and sign*F[0] > 0
    # Both endpoints exceed both phase roots. The renewal equation has
    # a unique root there. Each next coefficient enters linearly via F_p.
    coefs = [p+A(0,radius)]
    h = A(1)/256
    slope = equation(J([b]), J(coefs+[h]), M)[0][1]/h
    assert slope > 0
    for k in range(1,5):
        residual = equation(J([b,step]), J(coefs), M)[0][k]
        coefs.append(-residual/slope)
    q,r,s = [factorial(k)*coefs[k]/step**k for k in (2,3,4)]
    assert q>0
    print("M",M.str(5),"offset",offset.str(5))
    for name,v in zip(["P''","P''' / P''","P^(4)"],[q,r/q,s]):
        print(" ", name,v.str(12))
    return q,r,s

if __name__=="__main__":
    assert 0 < A("8.165471240045196980130905750007721563032e-115")/50 < A("2e-116")
    for j in (49,51):
        q,r,s = evaluate(A(5), A("-8.165471240045196980130905750007721563032e-115"), A(j)/100)
        assert A("7e33") < q < A("8e33") and r > A("1e148") and r/q>A("1e114") and (j-50)*s > 0
    q,r,s = evaluate(A(11)/4, A("-1.943817975789191302219039389534278101008e-27"), A(1))
    assert q < A("1e-38") and abs(r) < A("1e-26") and abs(r/q)>A("1e11")
    print("All ball comparisons passed.")
