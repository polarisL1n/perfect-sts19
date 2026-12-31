"""Integer recurrences and exact coefficients for the two counting asymptotics.

Bonzom--Chapuy--Dołęga (2022), Theorem 4.7; Ledoux (2009), Theorems 1-3.
No Lean project or generated files are read. Python 3.10+, standard library.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
import json
from math import comb, factorial, prod, pi, e, sqrt

def require(test):
    if not test: raise ArithmeticError("inconsistent recurrence")

def odd(n):
    return prod(range(1, 2*n, 2))

@cache
def unrestricted(n):
    """Two fixed alternating matchings on 2n vertices."""
    if n < 1: raise ValueError(n)
    if n <= 3: return (0, 1, 1, 4)[n]
    h = unrestricted
    num = (-(4*n-1)*h(n-1)+(5*n**3-16*n**2+13*n-1)*h(n-2)
           +(10*n**3-68*n**2+150*n-107)*h(n-3))
    if n>4: num -= (n-4)*(2*n-7)**2*(n-2)**2*h(n-4)
    value, rem = divmod(num, n+1)
    require(rem == 0)
    return value

def marked(m, k, l):
    r = m - 2*k - 4*l
    if r < k+l or r < 2: return 0
    value,rem = divmod(m * comb(r,k)*comb(r-k,l)*unrestricted(r//2),r)
    require(rem==0)
    return value

def admissible(m):
    return sum((-1)**(k+l)*marked(m,k,l) for l in range(m//5+1)
               for k in range((m-5*l)//3+1))

@cache
def goe(p):
    """One-vertex gluings of a 2p-gon with two independent seam types.
    Equivalent to the linear coefficient of b_p in Ledoux, Theorem 2."""
    if p<4: return [1,1,5,41][p]
    u=goe
    num=(-(4*p-1)*u(p-1)+(2*p-3)*(10*p*p-9*p)*u(p-2)
         +5*(2*p-3)*(2*p-4)*(2*p-5)*u(p-3)-2*prod(range(2*p-7,2*p-2))*u(p-4))
    value,rem = divmod(num,p+1)
    require(rem==0)
    return value

@cache
def symmetric(t):
    value=sum(comb(t,2*p)*goe(p) for p in range(t//2+1))
    return value

def recurrence_checks(nmax):
    p=[Q(0)]+[Q(unrestricted(n),odd(n)) for n in range(1,nmax+1)]
    w=[None,None]+[(2*n-1)*(p[n]+p[n-1]) for n in range(2,nmax+1)]
    d=[None]*3+[w[n]-w[n-1] for n in range(3,nmax+1)]
    for n in range(5,nmax+1):
        require((n+1)*d[n]+d[n-1]==Q((n-4)*(n-2)**2,(2*n-3)*(2*n-5))*d[n-2])
    q=[Q(goe(j),2**j*odd(j)) for j in range(nmax+1)]
    require(q[1]+q[0] == Q(3,2))
    for j in range(2,nmax+1):
        s=Q(3*(-1)**(j+1),2**j*(j+1-j%2))
        require((2*j-1)*(q[j]+q[j-1])==(2*j-2)*(q[j-1]+q[j-2])+s)
    require([unrestricted(j) for j in range(1,12)]==
            [1,1,4,20,148,1348,15104,198144,2998656,51290496,979732224])
    require([goe(j) for j in range(8)]==[1,1,5,41,509,8229,166377,4016613])
    require([admissible(m) for m in range(8,23,2)]==
            [0,33,237,3176,43576,724482,12999809,260263320])

@cache
def euler(n):
    if not n: return 1
    if n%2: return 0
    return -sum(comb(n,j)*euler(j) for j in range(0,n,2))

def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(len(a))]

def inv(a):
    require(a[0]==1)
    b=[1]
    for j in range(1,len(a)):
        b.append(-sum(b[j-i]*a[i] for i in range(1,j+1)))
    return b

def moment_coeff(k,l,order):
    """Coefficient after removing x^l/(k!l!) in the marked moment, x=1/m."""
    if order==0: return 1
    s=k+2*l
    d=2*s
    def line(t): return [1,-t]+[0]*(order-1)
    numerator=[1]+[0]*order
    for i in range(k+l): numerator=mul(numerator,line(d+i))
    denominator=mul(line(d),line(d))
    for i in range(s): denominator=mul(denominator,line(2*i+1))
    denominator=mul(denominator,[euler(i) for i in range(order+1)])
    # S(x/(1-d*x)), S(x) the asymptotic series for the unrestricted count.
    shifted=[1]+[sum(euler(j)*comb(i-1,j-1)*d**(i-j) for j in range(1,i+1))
                 for i in range(1,order+1)]
    return mul(mul(numerator,shifted),inv(denominator))[order]

def integrated(order,twins=True):
    """Sum (-1)^k/k! times a polynomial exactly, via forward differences."""
    total=Q(0)
    for l in range(order+1 if twins else 1):
        r=order-l
        vals=[moment_coeff(k,l,r) for k in range(2*r+4)]
        for i in range(2*r+1):
            total+=Q((-1)**(l+i)*vals[0], factorial(l)*factorial(i))
            vals=[b-a for a,b in zip(vals,vals[1:])]
        require(not any(vals))
    return total

def run(degree=6,nmax=100):
    recurrence_checks(nmax)
    ratios=[integrated(i) for i in range(degree+1)]
    effective=mul(ratios,[euler(i) for i in range(degree+1)])
    return {"checked_through_n":nmax,
            "coefficients_in_inverse_m":{
                "h_div_(pi_odd_over_2m)":[euler(i) for i in range(degree+1)],
                "exp1_times_triangle_free_fraction":[str(integrated(i,False)) for i in range(degree+1)],
                "exp1_times_N_over_h":list(map(str,ratios)),
                "N_div_(pi_odd_over_2em)":list(map(str,effective))},
            "finite_values":[{
                "m":2*n,"h":str(unrestricted(n)),"N":str(admissible(2*n)),
                "reflection_fixed":str(symmetric(n-1)),
                "exp1_times_N_over_h":e*(admissible(2*n)/unrestricted(n)),
                "normalized_h":(4*n/pi)*(unrestricted(n)/odd(n)),
                "normalized_polygon_probability":sqrt(8*n/pi)*(goe(n)/(2**n*odd(n)))
             } for n in (4,5,6,7,8,9,10,11,12,16,32,64,100) if n<=nmax]}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree",type=int,default=6)
    parser.add_argument("--nmax",type=int,default=100)
    opts=parser.parse_args()
    if not 0<=opts.degree<=25 or not 5<=opts.nmax<=400:
        parser.error("0 to 25 terms of correction and 5 to 400 for nmax")
    print(json.dumps(run(opts.degree,opts.nmax),indent=2))
