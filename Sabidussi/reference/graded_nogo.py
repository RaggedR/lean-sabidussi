"""
The ungraded no-go for 'k trees in one'.

T^k ~= T is a genuine bijection (Fiore-Leinster), but it can NEVER be
size-preserving: for any nontrivial type the generating functions differ.
Demonstrated on binary trees T = 1 + z*T^2 (Catalan), k = 7.

Reason, needing no computation: T(z) != 1 for a nontrivial type, so
T(z)^(k-1) != 1, so T(z)^k != T(z). The bijection must mix sizes. The
k-in-one phenomenon lives only in the UNGRADED world (a single complex
cardinality |T| = root of unity), which is exactly why Fiore-Leinster use
complex numbers and not generating functions.

    source ~/pygame_env/bin/activate   # sympy
    python3 graded_nogo.py
"""
import sympy as sp

z = sp.symbols('z')
N = 10

# binary trees, z marks a node:  T(z) = 1 + z*T(z)^2
T = sp.Integer(1)
for _ in range(N + 2):
    T = sp.series(sp.expand(1 + z * T * T), z, 0, N + 1).removeO()

def coeffs(series):
    return [sp.Poly(series, z).coeff_monomial(z**n) for n in range(N + 1)]

Tco = coeffs(T)
T7co = coeffs(sp.series(T**7, z, 0, N + 1).removeO())

print("T(z)   coeffs (binary trees by #nodes):", Tco)
print("T(z)^7 coeffs                         :", T7co)
print()
print("equal as graded series?", Tco == T7co)
print("first differing degree  :", next(n for n in range(N + 1) if Tco[n] != T7co[n]))
print()
print("=> T^k ~= T is never size-preserving; the k-in-one lives only ungraded.")
