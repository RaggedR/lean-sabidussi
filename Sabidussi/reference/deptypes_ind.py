"""
Dependent types AND the general inductive scheme, together.

systemt_ind.py had the general scheme but only NON-dependent recursors (methods land in a
fixed type -- iteration, the data reading). deptypes.py checked dependently but knew Nat and
Eq only by hand. This file merges them: declare ANY (non-indexed, strictly-positive) inductive
type and the scheme derives its DEPENDENT eliminator -- the motive C : T -> Type varies with
the term, which is what turns a recursor into INDUCTION. Nothing is built in but Eq (an indexed
family, so hand-wired with its eliminator J). Everything else -- Nat, Bool, lists -- is declared.

The payoff is at the bottom: declare Nat, let the scheme generate Nat's induction principle, and
machine-check  (n : Nat) -> 0 + n = n  -- the direction that is STUCK under computation and needs
genuine induction. That one proof exercises both halves at once.

Method still NbE (Coquand): eval to values, quote back with de Bruijn levels, conversion = compare.
Toy Type : Type (Girard); no universe hierarchy, no indexed families beyond Eq, no Prop/quotients.
"""
from __future__ import annotations
from dataclasses import dataclass
import sys
sys.setrecursionlimit(1_000_000)

# ============================ Syntax ============================
@dataclass(frozen=True)
class Var:  name: str
@dataclass(frozen=True)
class U:    pass
@dataclass(frozen=True)
class Pi:   x: str; dom: object; cod: object
@dataclass(frozen=True)
class Lam:  x: str; body: object
@dataclass(frozen=True)
class App:  f: object; a: object
@dataclass(frozen=True)
class Ann:  e: object; ty: object
@dataclass(frozen=True)
class Ind:  name: str                              # a declared inductive type, as a type
@dataclass(frozen=True)
class Con:  tyname: str; cname: str; args: tuple    # a constructor application
@dataclass(frozen=True)
class Elim: tyname: str; motive: object; methods: tuple; target: object   # the DEPENDENT eliminator
@dataclass(frozen=True)
class Eq:   A: object; a: object; b: object
@dataclass(frozen=True)
class Refl: a: object
@dataclass(frozen=True)
class J:    A: object; a: object; motive: object; d: object; b: object; p: object  # Eq eliminator

def arrow(A, B): return Pi("_", A, B)

# ---- inductive declarations.  A constructor argument is either REC (a recursive occurrence of
#      the type being defined) or a type-term (a non-recursive argument). ----
class _Rec:  pass
REC = _Rec()
DECLS: dict = {}                                   # name -> [(ctor_name, [arg specs])]
def declare(name, ctors): DECLS[name] = ctors
def specs_of(tyname, cname):
    for cn, specs in DECLS[tyname]:
        if cn == cname: return specs
    raise IllTyped(f"no constructor {cname} of {tyname}")
def index_of(tyname, cname):
    return next(i for i, (cn, _) in enumerate(DECLS[tyname]) if cn == cname)

# the DEPENDENT method type for constructor c : (x0:S0) ... (x_{k-1}:S_{k-1}) -> T, given motive C:
#   Pi(x0:S0) [Pi(ih0 : C x0)]? ... -> C (c x0 ... x_{k-1})
# where the inductive hypothesis Pi(ih_i : C x_i) follows each RECURSIVE argument.
def method_type(specs, tyname, cname, motive):
    xs = [f"x{i}" for i in range(len(specs))]
    concl = App(motive, Con(tyname, cname, tuple(Var(x) for x in xs)))
    t = concl
    for i in reversed(range(len(specs))):
        if specs[i] is REC:
            t = Pi(f"ih{i}", App(motive, Var(xs[i])), t)
        S = Ind(tyname) if specs[i] is REC else specs[i]
        t = Pi(xs[i], S, t)
    return t

# ============================ Values (NbE) ============================
@dataclass
class Clo:  x: str; body: object; env: dict
@dataclass(frozen=True)
class VU:   pass
@dataclass
class VPi:  dom: object; clo: Clo
@dataclass
class VLam: clo: Clo
@dataclass(frozen=True)
class VInd: name: str
@dataclass
class VCon: tyname: str; cname: str; args: list
@dataclass
class VEq:  A: object; a: object; b: object
@dataclass
class VRefl: a: object
@dataclass
class VNeutral: n: object

@dataclass(frozen=True)
class NVar: level: int
@dataclass
class NApp: n: object; arg: object
@dataclass
class NElim: tyname: str; motive: object; methods: list; target: object
@dataclass
class NJ:   A: object; a: object; motive: object; d: object; b: object; target: object

# ============================ Evaluation ============================
def vapp(vf, va):
    if isinstance(vf, VLam):     return inst(vf.clo, va)
    if isinstance(vf, VNeutral): return VNeutral(NApp(vf.n, va))
    raise TypeError(f"applying a non-function {vf}")

def inst(clo, v): return ev({**clo.env, clo.x: v}, clo.body)

def velim(tyname, mv, methods, tv):                # the iota-rule for a declared type
    if isinstance(tv, VCon):
        specs = specs_of(tyname, tv.cname)
        f = methods[index_of(tyname, tv.cname)]
        for spec, a in zip(specs, tv.args):
            f = vapp(f, a)
            if spec is REC:                        # ... and the result of recursing on it
                f = vapp(f, velim(tyname, mv, methods, a))
        return f
    if isinstance(tv, VNeutral): return VNeutral(NElim(tyname, mv, methods, tv.n))
    raise TypeError(f"eliminating a non-{tyname} value {tv}")

def vj(A, a, motive, d, b, p):                     # the iota-rule for Eq:  J ... (refl) -> d
    if isinstance(p, VRefl): return d
    if isinstance(p, VNeutral): return VNeutral(NJ(A, a, motive, d, b, p.n))
    raise TypeError(f"J on a non-Eq value {p}")

def ev(env, t):
    if isinstance(t, Var):   return env[t.name]
    if isinstance(t, U):     return VU()
    if isinstance(t, Pi):    return VPi(ev(env, t.dom), Clo(t.x, t.cod, env))
    if isinstance(t, Lam):   return VLam(Clo(t.x, t.body, env))
    if isinstance(t, App):   return vapp(ev(env, t.f), ev(env, t.a))
    if isinstance(t, Ann):   return ev(env, t.e)
    if isinstance(t, Ind):   return VInd(t.name)
    if isinstance(t, Con):   return VCon(t.tyname, t.cname, [ev(env, a) for a in t.args])
    if isinstance(t, Elim):
        return velim(t.tyname, ev(env, t.motive), [ev(env, m) for m in t.methods], ev(env, t.target))
    if isinstance(t, Eq):    return VEq(ev(env, t.A), ev(env, t.a), ev(env, t.b))
    if isinstance(t, Refl):  return VRefl(ev(env, t.a))
    if isinstance(t, J):
        return vj(ev(env, t.A), ev(env, t.a), ev(env, t.motive),
                  ev(env, t.d), ev(env, t.b), ev(env, t.p))
    raise TypeError(f"cannot evaluate {t}")

# ============================ Quotation ============================
def quote(lvl, v):
    if isinstance(v, VU):    return U()
    if isinstance(v, VInd):  return Ind(v.name)
    if isinstance(v, VCon):  return Con(v.tyname, v.cname, tuple(quote(lvl, a) for a in v.args))
    if isinstance(v, VPi):
        return Pi(f"#{lvl}", quote(lvl, v.dom), quote(lvl + 1, inst(v.clo, VNeutral(NVar(lvl)))))
    if isinstance(v, VLam):
        return Lam(f"#{lvl}", quote(lvl + 1, inst(v.clo, VNeutral(NVar(lvl)))))
    if isinstance(v, VEq):   return Eq(quote(lvl, v.A), quote(lvl, v.a), quote(lvl, v.b))
    if isinstance(v, VRefl): return Refl(quote(lvl, v.a))
    if isinstance(v, VNeutral): return quote_neutral(lvl, v.n)
    raise TypeError(f"cannot quote {v}")

def quote_neutral(lvl, n):
    if isinstance(n, NVar):  return Var(f"#{n.level}")
    if isinstance(n, NApp):  return App(quote_neutral(lvl, n.n), quote(lvl, n.arg))
    if isinstance(n, NElim):
        return Elim(n.tyname, quote(lvl, n.motive), tuple(quote(lvl, m) for m in n.methods),
                    quote_neutral(lvl, n.target))
    if isinstance(n, NJ):
        return J(quote(lvl, n.A), quote(lvl, n.a), quote(lvl, n.motive),
                 quote(lvl, n.d), quote(lvl, n.b), quote_neutral(lvl, n.target))
    raise TypeError(f"cannot quote neutral {n}")

def convertible(lvl, u, v): return quote(lvl, u) == quote(lvl, v)

# ============================ Type checking ============================
class IllTyped(Exception): pass
def fresh(ctx): return VNeutral(NVar(len(ctx)))
def lookup(ctx, name):
    for n, ty in reversed(ctx):
        if n == name: return ty
    raise IllTyped(f"unbound variable {name}")

def check(ctx, env, term, want):
    if isinstance(term, Lam):
        if not isinstance(want, VPi):
            raise IllTyped(f"lambda needs a Pi type, not {quote(len(ctx), want)}")
        v = fresh(ctx)
        check(ctx + [(term.x, want.dom)], {**env, term.x: v}, term.body, inst(want.clo, v))
        return
    got = infer(ctx, env, term)
    if not convertible(len(ctx), got, want):
        raise IllTyped(f"type mismatch:\n  expected {quote(len(ctx), want)}\n  got      {quote(len(ctx), got)}")

def is_type(ctx, env, term): check(ctx, env, term, VU())

def infer(ctx, env, term):
    if isinstance(term, Var):  return lookup(ctx, term.name)
    if isinstance(term, U):    return VU()
    if isinstance(term, Ind):  return VU()
    if isinstance(term, Pi):
        is_type(ctx, env, term.dom)
        is_type(ctx + [(term.x, ev(env, term.dom))], {**env, term.x: fresh(ctx)}, term.cod)
        return VU()
    if isinstance(term, App):
        ft = infer(ctx, env, term.f)
        if not isinstance(ft, VPi): raise IllTyped(f"applying a non-function : {quote(len(ctx), ft)}")
        check(ctx, env, term.a, ft.dom)
        return inst(ft.clo, ev(env, term.a))
    if isinstance(term, Ann):
        is_type(ctx, env, term.ty); tv = ev(env, term.ty)
        check(ctx, env, term.e, tv); return tv
    if isinstance(term, Con):
        specs = specs_of(term.tyname, term.cname)
        if len(term.args) != len(specs): raise IllTyped(f"{term.cname}: arity")
        for a, spec in zip(term.args, specs):
            S = Ind(term.tyname) if spec is REC else spec
            check(ctx, env, a, ev(env, S))
        return VInd(term.tyname)
    if isinstance(term, Elim):
        check(ctx, env, term.motive, VPi(VInd(term.tyname), Clo("_", U(), {})))  # motive : T -> Type
        mv = ev(env, term.motive)
        ctors = DECLS[term.tyname]
        if len(term.methods) != len(ctors): raise IllTyped("elim: one method per constructor")
        for (cn, specs), method in zip(ctors, term.methods):
            check(ctx, env, method, ev(env, method_type(specs, term.tyname, cn, term.motive)))
        check(ctx, env, term.target, VInd(term.tyname))
        return vapp(mv, ev(env, term.target))
    if isinstance(term, Eq):
        is_type(ctx, env, term.A); Av = ev(env, term.A)
        check(ctx, env, term.a, Av); check(ctx, env, term.b, Av); return VU()
    if isinstance(term, Refl):
        Av = infer(ctx, env, term.a); av = ev(env, term.a); return VEq(Av, av, av)
    if isinstance(term, J):
        # A : Type;  a, b : A;  p : Eq A a b;  motive : (y:A) -> Eq A a y -> Type;  d : motive a (refl a)
        is_type(ctx, env, term.A); Av = ev(env, term.A)
        check(ctx, env, term.a, Av); check(ctx, env, term.b, Av)
        check(ctx, env, term.p, VEq(Av, ev(env, term.a), ev(env, term.b)))
        y = "y"; hp = "h"
        motive_ty = Pi(y, term.A, arrow(Eq(term.A, term.a, Var(y)), U()))
        check(ctx, env, term.motive, ev(env, motive_ty))
        mv = ev(env, term.motive)
        d_ty = vapp(vapp(mv, ev(env, term.a)), VRefl(ev(env, term.a)))     # motive a (refl a)
        check(ctx, env, term.d, d_ty)
        return vapp(vapp(mv, ev(env, term.b)), ev(env, term.p))            # motive b p
    raise IllTyped(f"cannot infer a type for {term}")

def type_of(t): return infer([], {}, t)

# ============================ Pretty-print ============================
def show(t):
    if isinstance(t, U): return "Type"
    if isinstance(t, Ind): return t.name
    if isinstance(t, Var): return t.name
    if isinstance(t, Con):
        if t.tyname == "Nat":
            k, inner = 0, t
            while isinstance(inner, Con) and inner.cname == "succ": k += 1; inner = inner.args[0]
            if isinstance(inner, Con) and inner.cname == "zero": return str(k)
        return t.cname + ("" if not t.args else "(" + ",".join(show(a) for a in t.args) + ")")
    if isinstance(t, Pi):  return f"({t.x} : {show(t.dom)}) -> {show(t.cod)}"
    if isinstance(t, Lam): return f"λ{t.x}. {show(t.body)}"
    if isinstance(t, App): return f"({show(t.f)} {show(t.a)})"
    if isinstance(t, Eq):  return f"({show(t.a)} = {show(t.b)})"
    if isinstance(t, Refl): return f"refl {show(t.a)}"
    return type(t).__name__
def typ(t):  return show(quote(0, type_of(t)))
def norm(t): return show(quote(0, ev({}, t)))

# ============================ Demonstrations ============================
print("Dependent types + the general inductive scheme.\n")

# ---- declare Nat (NOT built in); the scheme derives its dependent eliminator ----
declare("Nat", [("zero", []), ("succ", [REC])])
NatTy = Ind("Nat")
zero  = Con("Nat", "zero", ())
def succ(n): return Con("Nat", "succ", (n,))
def num(k):
    v = zero
    for _ in range(k): v = succ(v)
    return v

# add, by the DERIVED eliminator with a constant motive (ordinary recursion)
add_body = Lam("m", Lam("n", Elim("Nat", Lam("_", NatTy),
                                  (Var("m"), Lam("k", Lam("ih", succ(Var("ih"))))), Var("n"))))
addT = arrow(NatTy, arrow(NatTy, NatTy))
check([], {}, add_body, ev({}, addT))
add = Ann(add_body, addT)
def plus(a, b): return App(App(add, a), b)
print("declared Nat; derived its eliminator.   add 2 2 ⇝ " + norm(plus(num(2), num(2))))

# ---- the capstone: prove  (n : Nat) -> 0 + n = n  BY INDUCTION ----
# motive C n := (0 + n = n).   base: 0 + 0 ⇝ 0, so refl.   step: from ih : 0+k = k, build
# 0+(succ k) = succ k;  0+(succ k) ⇝ succ(0+k), so J rewrites succ(0+k) to succ k along ih.
motive = Lam("n", Eq(NatTy, plus(zero, Var("n")), Var("n")))
base   = Refl(zero)
step   = Lam("k", Lam("ih",
            J(NatTy, plus(zero, Var("k")),
              Lam("y", Lam("_", Eq(NatTy, succ(plus(zero, Var("k"))), succ(Var("y"))))),
              Refl(succ(plus(zero, Var("k")))),
              Var("k"), Var("ih"))))
zero_add = Elim("Nat", motive, (base, step), Var("n"))
thm_type = Pi("n", NatTy, Eq(NatTy, plus(zero, Var("n")), Var("n")))
proof    = Lam("n", zero_add)
check([], {}, proof, ev({}, thm_type))
print("PROVED by induction:   (n : Nat) -> 0 + n = n")
print("  (the direction that is STUCK under computation; refl alone fails)\n")

# ---- sanity: the free direction needs no induction, and bad proofs are rejected ----
print("checks that must hold:")
print("  n + 0 = n  by refl (no induction):  ", end="")
try:
    check([], {}, Lam("n", Refl(Var("n"))), ev({}, Pi("n", NatTy, Eq(NatTy, plus(Var("n"), zero), Var("n")))))
    print("accepted")
except IllTyped: print("REJECTED (bug!)")
print("  the checker still bites:")
for desc, thunk in [
    ("refl : 0 + n = n  without induction", lambda: check([], {}, Lam("n", Refl(plus(zero, Var("n")))),
                                               ev({}, Pi("n", NatTy, Eq(NatTy, plus(zero, Var("n")), Var("n")))))),
    ("add 2 2 = 5 by refl",                 lambda: check([], {}, Refl(plus(num(2), num(2))),
                                               ev({}, Eq(NatTy, plus(num(2), num(2)), num(5))))),
]:
    try: thunk(); print(f"    {desc}: ACCEPTED (bug!)")
    except (IllTyped, TypeError): print(f"    {desc}: rejected")
