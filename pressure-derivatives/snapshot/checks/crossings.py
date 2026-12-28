"""Numerical diagnostic, not interval arithmetic. Python 3.9+, mpmath 1.3.0.
Use the second crossing for the first eleven pairs in the surcharge table.
Use a direct Newton solve and two finite difference stencils at each crossing.
"""
from mpmath import mp as m
def experiment(j, precision, switch, center):
    m.dps=precision
    L=m.mpf(2)**(2**(j+1)-1)
    M=m.mpf(switch)
    u0=m.mpf(center)
    data=[[(1,m.mpf(1)/2)],[]]
    for i in range(1,12):
        n=2**(i+1)-1
        data[i%2].extend([(n,m.mpf(2)**-n),(n+1,m.mpf(2)**-n)])
    def table(b,p,s):
        terms=[(n,a,m.expm1(-b*a),m.exp(-n*p)) for n,a in data[s]]
        R=sum(h*e for n,a,h,e in terms)
        Rp=-sum(n*h*e for n,a,h,e in terms)
        Rb=-sum(a*(h+1)*e for n,a,h,e in terms)
        x=m.exp(-b)
        v=x/(1-x*R)
        f=m.log1p(v)
        fp=v**2*Rp/(1+v)
        fb=(v*v*(Rb-R)-v)/(1+v)
        return R,Rb,Rp,f,fb,fp
    b=L*m.log(2)
    p=m.log1p(m.exp(-b))
    for _ in range(16):
        A,B=[table(b,p,s) for s in (0,1)]
        g,h=A[0]-B[0],p-A[3]
        gb,gp=A[1]-B[1],A[2]-B[2]
        hb,hp=-A[4],1-A[5]
        det=gb*hp-gp*hb
        tol=m.power(10,15-precision)
        if abs(g)+abs(h)<tol: break
        b,p=b-(g*hp-h*gp)/det,p-(h*gb-g*hb)/det
    else: raise ArithmeticError("crossing residual")
    assert .4 < b/L < 1
    D,E=[r[4]/(1-r[5]) for r in (A,B)]
    d,v=(D-E)/2,(D+E)/2
    w=m.exp(-M*b)
    assert tol/w < m.mpf("1e-45")
    def solve(u):
        b1=b+w*u/d
        # Center on the actual mean of two single-phase solutions, not a tangent.
        # Tangent centering alone is ill-conditioned at small switch costs.
        def phase(s):
            z=p+v*w*u/d
            for _ in range(7):
                r=table(b1,z,s)
                dz=(z-r[3])/(1-r[5])
                z-=dz
                if abs(dz)<tol: return z
            raise ArithmeticError("phase Newton")
        center=(phase(0)+phase(1))/2
        y=m.sqrt(1+u*u)
        for _ in range(9):
            p1=center+w*y
            A1,B1=[table(b1,p1,s) for s in (0,1)]
            g,h=[m.expm1(p1-r[3])/w for r in (A1,B1)]
            dy=g*h-m.exp(-2*M*w*u/d)
            if abs(dy)<m.mpf("1e-100"):
                assert min(g,h)>0
                return y+(center-p-v*w*u/d)/w
            y-=dy/(h*(1+w*g)*(1-A1[5])+g*(1+w*h)*(1-B1[5]))
        raise ArithmeticError("profile residual")
    def stencil(h):
        ns=range(-4,5)
        ys=m.matrix([solve(u0+h*n) for n in ns])
        coeff=m.lu_solve(m.matrix([[m.mpf(n)**i for i in range(9)] for n in ns]),ys)
        return [coeff[i]*m.factorial(i)/h**i for i in (2,3,4)]
    y=stencil(m.mpf("1e-5"))
    yy=stencil(m.mpf("2e-5"))
    assert max(abs(e-f) for e,f in zip(y,yy))<m.mpf("1e-19")
    q,r,s=[f*d**i/w**(i-1) for i,f in zip((2,3,4),y)]
    assert q>0
    print("switch",switch,"u",center,"crossing",m.nstr(b,14))
    print("scaled fourth",m.nstr(y[2],10),"log10 q",m.nstr(m.log10(q),10),
          "log10 |q'/q|",m.nstr(m.log10(abs(r/q)),10))
    return q,r,s
if __name__=='__main__':
    lo=experiment(2,360,"5","0.49")
    hi=experiment(2,360,"5","0.51")
    assert lo[2]<0<hi[2] and min(lo[0],hi[0])>10**20
    q,r,s=experiment(2,360,"2.75","1")
    assert q<1 and abs(r)<1 and abs(r/q)>10**8
    # Independent product-law test for the two proof identities.
    m.dps=60
    K=m.mpf(1000)
    c=m.mpf('0.01')
    a=[0,1,m.sqrt(5)]
    z=sum(m.exp(c*t) for t in a)
    weights=[m.exp(c*t)/z for t in a]
    mean=sum(x*p for x,p in zip(a,weights))
    def moment(k): return sum(p*(K*(x-mean))**k for x,p in zip(a,weights))
    q,r,s=moment(2),moment(3),moment(4)-3*moment(2)**2
    alleged=m.sqrt(2*m.pi)*q**m.mpf('1.5')*r
    bound=(9*abs(r)+2*abs(s))/(m.sqrt(2*m.pi**3)*q**m.mpf('1.5'))
    assert alleged>r>bound>0
    print("Product law K=1000 c=0.01")
    print("third cumulant",m.nstr(r,11),"(3.22) RHS",m.nstr(alleged,11),"(3.26) bound",m.nstr(bound,11))
