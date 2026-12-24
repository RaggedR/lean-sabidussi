"""
Experimental hunt: 'k trees in one' for inductive type equations T = P(T).

T = P(T), P with nonneg integer coeffs, base case c0>=1, leading>=1, degree>=2.
Set f = P(x) - x. Candidate iso  T^k ~= T  (Fiore-Leinster complex-evaluation
NECESSARY condition) iff  x^k == x (mod f).  Since f(0)=c0>=1, 0 is no root, so
this forces every root of f to be a (k-1)th root of unity: f is a product of
cyclotomics (Kronecker), and k = 1 + lcm(orders of the roots).
"""
import itertools
from math import lcm
import sympy as sp

x = sp.symbols('x')

def smallest_k(P, bound=400):
    f = sp.Poly(sp.expand(P - x), x, domain='QQ')
    if f.degree() < 1:
        return None
    xp = sp.Poly(x, x, domain='QQ'); xk = xp
    for k in range(2, bound + 1):
        xk = (xk * xp).rem(f)
        if (xk - xp).rem(f).is_zero:
            return k
    return None

# map an irreducible monic factor to the n with factor == Phi_n, else None
def cyclotomic_order(fac):
    fac = sp.Poly(fac, x, domain='QQ')
    fac = fac.monic()
    for n in range(1, 200):
        if sp.Poly(sp.cyclotomic_poly(n, x), x, domain='QQ') == fac:
            return n
    return None

def orders_of(P):
    f = sp.expand(P - x)
    _, facs = sp.factor_list(f)
    orders = []
    for fac, mult in facs:
        n = cyclotomic_order(fac)
        if n is None:
            return None            # a non-cyclotomic factor: no finite k
        orders += [n] * 1          # order = n for Phi_n (mult doesn't change lcm)
    return orders

def term(coeffs):
    parts = []
    for i, c in enumerate(coeffs):
        if c == 0: continue
        if i == 0: parts.append(str(c)); continue
        mono = "T" if i == 1 else f"T^{i}"
        parts.append(mono if c == 1 else f"{c}{mono}")
    return " + ".join(parts)

D, C = 4, 3
hits = []
for d in range(2, D + 1):
    ranges = [range(1, C+1) if (i == 0 or i == d) else range(0, C+1) for i in range(d+1)]
    for coeffs in itertools.product(*ranges):
        if coeffs[-1] != 1:            # restrict to MONIC P (single top constructor)
            continue
        P = sum(c * x**i for i, c in enumerate(coeffs))
        k = smallest_k(P)
        if k is not None:
            orders = orders_of(P)
            f = sp.factor(sp.expand(P - x))
            hits.append((k, coeffs, P, f, orders))

hits.sort(key=lambda t: (t[0], len(t[1]), t[1]))
print(f"MONIC type equations with a finite 'k-in-one'   (deg<= {D}, coeffs<= {C})\n")
print(f"{'k':>3}  {'T = P(T)':<30} {'f = P - x  (factored)':<28} {'root orders':<14} 1+lcm")
print("-" * 92)
for k, coeffs, P, f, orders in hits:
    chk = 1 + lcm(*orders) if orders else None
    flag = "  <-- seven trees in one" if (coeffs == (1,0,1)) else ""
    print(f"{k:>3}  T = {term(coeffs):<26} {str(f):<28} {str(orders):<14} {chk}{flag}")
