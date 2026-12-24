"""
A minimal DEPENDENT type checker.

stlc.py / systemt_ind.py all obeyed section 8's discipline: the checker READS the term,
it never RUNS it, because type equality is syntactic -- Arrow(A,B) == Arrow(A,B). The
moment a type can mention a VALUE -- Vec A n, Eq A a b, a motive C n -- that breaks. To
decide whether two TYPES are equal you must decide whether the TERMS inside them are equal.
So the one new idea, and the whole of what makes a checker "dependent", is:

    type equality  =  definitional equality  =  "normalise both sides and compare".

This is the rfl decision procedure (systemt.py, the document's rfl section) run on types.
Everything else is bookkeeping. This file is NOT the Lean kernel: no universe hierarchy
(we take the toy Type : Type, inconsistent by Girard -- the honest fix is the universe
tower), no general inductive scheme, no proof irrelevance, no quotients, no performance.
It is the IDEA, in the style of LambdaPi (Loeh-McBride-Swierstra) and Pie (The Little Typer).

Method: normalisation by evaluation (Coquand). Evaluate terms to semantic VALUES (closures
for binders), then QUOTE values back to normal-form terms using de Bruijn levels, so that
alpha-equivalent terms quote to identical trees and conversion is just structural equality.
"""
from __future__ import annotations
from dataclasses import dataclass
import sys
sys.setrecursionlimit(1_000_000)

# ============================ Syntax (terms = types) ============================
@dataclass(frozen=True)
class Var:  name: str
@dataclass(frozen=True)
class U:    pass                                   # the universe, Type (with Type : Type)
@dataclass(frozen=True)
class Pi:   x: str; dom: object; cod: object       # Pi(x:dom), cod   (cod may mention x)
@dataclass(frozen=True)
class Lam:  x: str; body: object                   # lam x. body      (unannotated; checked)
@dataclass(frozen=True)
class App:  f: object; a: object
@dataclass(frozen=True)
class Nat:  pass
@dataclass(frozen=True)
class Zero: pass
@dataclass(frozen=True)
class Succ: n: object
@dataclass(frozen=True)
class NatElim: motive: object; base: object; step: object; target: object
@dataclass(frozen=True)
class Eq:   A: object; a: object; b: object        # Eq A a b : the proposition a = b in A
@dataclass(frozen=True)
class Refl: a: object                              # Refl a : Eq A a a   (A recovered from a)
@dataclass(frozen=True)
class Ann:  e: object; ty: object                  # (e : ty) -- an annotation, so e can be INFERRED

def arrow(A, B):  return Pi("_", A, B)             # non-dependent arrow is Pi ignoring x
def num(k):
    t = Zero()
    for _ in range(k): t = Succ(t)
    return t

# ============================ Values (NbE semantics) ============================
@dataclass
class Clo:  x: str; body: object; env: dict        # a closure: body under env, awaiting x
@dataclass(frozen=True)
class VU:   pass
@dataclass
class VPi:  dom: object; clo: Clo
@dataclass
class VLam: clo: Clo
@dataclass(frozen=True)
class VNat: pass
@dataclass(frozen=True)
class VZero: pass
@dataclass
class VSucc: n: object
@dataclass
class VEq:  A: object; a: object; b: object
@dataclass
class VRefl: a: object
@dataclass
class VNeutral: n: object                          # a stuck computation

# Neutrals: a variable (by de Bruijn LEVEL) under a spine of eliminators.
@dataclass(frozen=True)
class NVar: level: int
@dataclass
class NApp: n: object; arg: object
@dataclass
class NNatElim: motive: object; base: object; step: object; target: object

# ============================ Evaluation ============================
def vapp(vf, va):
    if isinstance(vf, VLam):      return inst(vf.clo, va)
    if isinstance(vf, VNeutral):  return VNeutral(NApp(vf.n, va))
    raise TypeError(f"applying a non-function value {vf}")

def inst(clo: Clo, v):                              # instantiate a closure at value v
    return ev({**clo.env, clo.x: v}, clo.body)

def vnatelim(mv, bv, sv, tv):                       # the iota-rule, on values
    if isinstance(tv, VZero):  return bv
    if isinstance(tv, VSucc):  return vapp(vapp(sv, tv.n), vnatelim(mv, bv, sv, tv.n))
    if isinstance(tv, VNeutral): return VNeutral(NNatElim(mv, bv, sv, tv.n))
    raise TypeError(f"NatElim on a non-Nat value {tv}")

def ev(env, t):
    if isinstance(t, Var):   return env[t.name]
    if isinstance(t, U):     return VU()
    if isinstance(t, Pi):    return VPi(ev(env, t.dom), Clo(t.x, t.cod, env))
    if isinstance(t, Lam):   return VLam(Clo(t.x, t.body, env))
    if isinstance(t, App):   return vapp(ev(env, t.f), ev(env, t.a))
    if isinstance(t, Nat):   return VNat()
    if isinstance(t, Zero):  return VZero()
    if isinstance(t, Succ):  return VSucc(ev(env, t.n))
    if isinstance(t, NatElim):
        return vnatelim(ev(env, t.motive), ev(env, t.base), ev(env, t.step), ev(env, t.target))
    if isinstance(t, Eq):    return VEq(ev(env, t.A), ev(env, t.a), ev(env, t.b))
    if isinstance(t, Refl):  return VRefl(ev(env, t.a))
    if isinstance(t, Ann):   return ev(env, t.e)    # the annotation is erased at runtime
    raise TypeError(f"cannot evaluate {t}")

# ============================ Quotation (readback) ============================
# Quote a value to a normal-form term, representing each binder's variable by its de Bruijn
# LEVEL as the name "#k".  Two alpha-equivalent values therefore quote to identical trees.
def quote(lvl, v):
    if isinstance(v, VU):    return U()
    if isinstance(v, VNat):  return Nat()
    if isinstance(v, VZero): return Zero()
    if isinstance(v, VSucc): return Succ(quote(lvl, v.n))
    if isinstance(v, VPi):
        body = inst(v.clo, VNeutral(NVar(lvl)))
        return Pi(f"#{lvl}", quote(lvl, v.dom), quote(lvl + 1, body))
    if isinstance(v, VLam):
        body = inst(v.clo, VNeutral(NVar(lvl)))
        return Lam(f"#{lvl}", quote(lvl + 1, body))
    if isinstance(v, VEq):   return Eq(quote(lvl, v.A), quote(lvl, v.a), quote(lvl, v.b))
    if isinstance(v, VRefl): return Refl(quote(lvl, v.a))
    if isinstance(v, VNeutral): return quote_neutral(lvl, v.n)
    raise TypeError(f"cannot quote {v}")

def quote_neutral(lvl, n):
    if isinstance(n, NVar):  return Var(f"#{n.level}")
    if isinstance(n, NApp):  return App(quote_neutral(lvl, n.n), quote(lvl, n.arg))
    if isinstance(n, NNatElim):
        return NatElim(quote(lvl, n.motive), quote(lvl, n.base),
                       quote(lvl, n.step), quote_neutral(lvl, n.target))
    raise TypeError(f"cannot quote neutral {n}")

def convertible(lvl, v1, v2):                       # definitional equality
    return quote(lvl, v1) == quote(lvl, v2)

# ============================ Type checking (bidirectional) ============================
class IllTyped(Exception): pass

# A context is an ordered list of (name, type-value).  The de Bruijn level of a variable is
# its index in that list.  `env` maps names to values; a bound variable maps to its own
# neutral VNeutral(NVar(level)), so evaluating a type that mentions it leaves it stuck.
def fresh(ctx):  return VNeutral(NVar(len(ctx)))

def lookup(ctx, name):
    for n, ty in reversed(ctx):
        if n == name: return ty
    raise IllTyped(f"unbound variable {name}")

def check(ctx, env, term, want):
    # CHECK mode: push the expected type in.  The only form that needs it is Lam.
    if isinstance(term, Lam):
        if not isinstance(want, VPi):
            raise IllTyped(f"lambda must have a Pi type, not {quote(len(ctx), want)}")
        v = fresh(ctx)
        body_type = inst(want.clo, v)
        check(ctx + [(term.x, want.dom)], {**env, term.x: v}, term.body, body_type)
        return
    got = infer(ctx, env, term)
    if not convertible(len(ctx), got, want):
        raise IllTyped(f"type mismatch:\n  expected {quote(len(ctx), want)}\n  got      {quote(len(ctx), got)}")

def check_is_type(ctx, env, term):                  # term must be a type (live in U)
    check(ctx, env, term, VU())

def infer(ctx, env, term):
    # INFER mode: synthesise a type (a type-VALUE) from the term.
    if isinstance(term, Var):
        return lookup(ctx, term.name)
    if isinstance(term, U):                          # Type : Type  (toy; Girard)
        return VU()
    if isinstance(term, Pi):
        check_is_type(ctx, env, term.dom)
        dom_v = ev(env, term.dom)
        check_is_type(ctx + [(term.x, dom_v)], {**env, term.x: fresh(ctx)}, term.cod)
        return VU()
    if isinstance(term, App):
        ft = infer(ctx, env, term.f)
        if not isinstance(ft, VPi):
            raise IllTyped(f"applying a non-function of type {quote(len(ctx), ft)}")
        check(ctx, env, term.a, ft.dom)
        return inst(ft.clo, ev(env, term.a))         # return type is cod[a], a may appear
    if isinstance(term, Nat):   return VU()
    if isinstance(term, Zero):  return VNat()
    if isinstance(term, Succ):
        check(ctx, env, term.n, VNat()); return VNat()
    if isinstance(term, NatElim):
        # motive : Nat -> U
        check(ctx, env, term.motive, VPi(VNat(), Clo("_", U(), {})))
        mv = ev(env, term.motive)
        # base : motive zero
        check(ctx, env, term.base, vapp(mv, VZero()))
        # step : Pi(k:Nat), motive k -> motive (succ k)
        k = "k"
        step_ty = Pi(k, Nat(), arrow(App(term.motive, Var(k)),
                                     App(term.motive, Succ(Var(k)))))
        check(ctx, env, term.step, ev(env, step_ty))
        # target : Nat
        check(ctx, env, term.target, VNat())
        return vapp(mv, ev(env, term.target))        # result type is motive target
    if isinstance(term, Eq):
        check_is_type(ctx, env, term.A)
        A_v = ev(env, term.A)
        check(ctx, env, term.a, A_v)
        check(ctx, env, term.b, A_v)
        return VU()
    if isinstance(term, Refl):
        A_v = infer(ctx, env, term.a)                # Refl a : Eq A a a
        a_v = ev(env, term.a)
        return VEq(A_v, a_v, a_v)
    if isinstance(term, Ann):                        # (e : ty): check e against ty, hand ty back
        check_is_type(ctx, env, term.ty)
        ty_v = ev(env, term.ty)
        check(ctx, env, term.e, ty_v)
        return ty_v
    raise IllTyped(f"cannot infer a type for {term}")

def type_of(term):                                   # top-level: infer in the empty context
    return infer([], {}, term)

# ============================ Demonstrations ============================
def show(t):                                         # pretty-print a normal-form term
    if isinstance(t, U): return "Type"
    if isinstance(t, Nat): return "Nat"
    if isinstance(t, Zero): return "0"
    if isinstance(t, Succ):
        k, inner = 0, t
        while isinstance(inner, Succ): k += 1; inner = inner.n
        return str(k) if isinstance(inner, Zero) else f"succ({show(inner)})"
    if isinstance(t, Var): return t.name
    if isinstance(t, Pi):
        return f"({t.x} : {show(t.dom)}) -> {show(t.cod)}"
    if isinstance(t, Lam): return f"λ{t.x}. {show(t.body)}"
    if isinstance(t, App): return f"({show(t.f)} {show(t.a)})"
    if isinstance(t, Eq): return f"({show(t.a)} = {show(t.b)} : {show(t.A)})"
    if isinstance(t, Refl): return f"refl {show(t.a)}"
    if isinstance(t, NatElim): return "natElim(...)"
    return str(t)

def typ(term):  return show(quote(0, type_of(term)))
def norm(term): return show(quote(0, ev({}, term)))

A, x, m, n, k, r, b = (Var(s) for s in "AxmnkrB")

print("A minimal dependent type checker (NbE).\n")

# 1. The polymorphic identity: a genuinely dependent function type.
idf = Lam("A", Lam("x", Var("x")))
idT = Pi("A", U(), arrow(Var("A"), Var("A")))
check([], {}, idf, ev({}, idT))
print("identity  (λA.λx.x)  :  " + show(idT) + "   -- checks")

# 2. Addition by the dependent recursor; it also computes.
add_body = Lam("m", Lam("n", NatElim(Lam("_", Nat()), Var("m"),
                                     Lam("k", Lam("r", Succ(Var("r")))), Var("n"))))
addT = Pi("m", Nat(), Pi("n", Nat(), Nat()))
check([], {}, add_body, ev({}, addT))
add = Ann(add_body, addT)                           # annotated, so (add _ _) can be INFERRED
add22 = App(App(add, num(2)), num(2))
print("add       :  " + show(addT) + "   -- checks")
print("add 2 2   ⇝  " + norm(add22) + "\n")

# 3. The payoff: refl type-checks exactly up to definitional equality.
#    Refl(add 2 2) has type  Eq Nat (add 2 2) (add 2 2);  we CHECK it against a stated goal,
#    which forces the checker to normalise and compare.
def refl_checks(goal_b):
    goal = Eq(Nat(), add22, goal_b)
    try:
        check([], {}, Refl(add22), ev({}, goal))
        return "accepted"
    except IllTyped:
        return "rejected"
print("refl : (add 2 2 = 4 : Nat)   -- " + refl_checks(num(4)) + "   (conversion fires: 2+2 ⇝ 4)")
print("refl : (add 2 2 = 5 : Nat)   -- " + refl_checks(num(5)) + "   (4 ≠ 5, so no refl)\n")

# 4. A dependent RETURN type: f b : Eq Nat b b, for every b.  The body's type mentions b.
reflAll = Lam("b", Refl(Var("b")))
reflAllT = Pi("b", Nat(), Eq(Nat(), Var("b"), Var("b")))
check([], {}, reflAll, ev({}, reflAllT))
print("λb. refl b  :  " + show(reflAllT) + "   -- checks (return type depends on b)\n")

# 5. The checker still bites.
print("the checker still bites:")
for desc, tm in [("apply a Nat as a function", App(num(1), num(1))),
                 ("refl at a false equation (0 = 1)", None)]:
    try:
        if tm is None:
            check([], {}, Refl(Zero()), ev({}, Eq(Nat(), Zero(), num(1))))
        else:
            type_of(tm)
        print(f"  {desc}: ACCEPTED (bug!)")
    except IllTyped as e:
        print(f"  {desc}: rejected")
