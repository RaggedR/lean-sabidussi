"""
System T, generalised: the general inductive scheme.

systemt.py hard-wired ONE inductive type, Nat, as three term classes (Zero, Succ, Rec)
with hand-written infer/ev cases. Here we replace the hard-wiring with a MECHANISM:

    declare(name, constructors)        <-- this is our own `inductive`.

From the constructor list alone we derive, for free, the constructors, the recursor's
TYPE, and its iota-rule -- for ANY type. Nat stops being special: it is just the first
thing we declare. Then we declare a brand-new type, ListNat, and recurse over it, to
show the scheme is general and the type-checker still bites.

A constructor is  (name, [arg_types]).  An argument whose type is the type being
defined is RECURSIVE. That one fact drives everything: a recursive argument becomes a
recursive premise (a motive-value) in the recursor's method, and a recursive call in
the iota-rule.
"""
from __future__ import annotations
from dataclasses import dataclass
import sys
sys.setrecursionlimit(1_000_000)

# ---------- Types ----------
@dataclass(frozen=True)
class TInd: name: str                       # an inductive type, named
@dataclass(frozen=True)
class TArr: dom: object; cod: object
def show_ty(t):
    return t.name if isinstance(t, TInd) else f"({show_ty(t.dom)} -> {show_ty(t.cod)})"
def arr(*ts):
    t = ts[-1]
    for d in reversed(ts[:-1]): t = TArr(d, t)
    return t

# ---------- The scheme: declaring a type (our `inductive`) ----------
DECLS: dict = {}
def declare(name, ctors):                   # ctors: [(ctor_name, [arg_types])]
    DECLS[name] = ctors

def ctor_spec(tyname, cname):
    for cn, arg_types in DECLS[tyname]:
        if cn == cname: return arg_types
    raise IllTyped(f"no constructor {cname} of {tyname}")

def method_type(arg_types, tyname, C):
    # c : A1 -> ... -> Am -> T    forces    method : A1 -> [C]? -> ... -> C
    # where the [C] is inserted after every RECURSIVE argument (type T).
    doms = []
    for A in arg_types:
        doms.append(A)
        if A == TInd(tyname): doms.append(C)   # recursive arg -> recursive premise
    return arr(*doms, C)

# ---------- Terms ----------
@dataclass(frozen=True)
class Var: name: str
@dataclass(frozen=True)
class Lam: param: str; ty: object; body: object
@dataclass(frozen=True)
class App: f: object; a: object
@dataclass(frozen=True)
class Con: tyname: str; cname: str; args: tuple        # constructor application
@dataclass(frozen=True)
class Rec: tyname: str; motive: object; methods: tuple; target: object

# ---------- Type checker (reads the term, never runs it) ----------
class IllTyped(Exception): pass

def infer(ctx, t):
    if isinstance(t, Var):
        if t.name not in ctx: raise IllTyped(f"unbound {t.name}")
        return ctx[t.name]
    if isinstance(t, Lam):
        return TArr(t.ty, infer({**ctx, t.param: t.ty}, t.body))
    if isinstance(t, App):
        ft, at = infer(ctx, t.f), infer(ctx, t.a)
        if not isinstance(ft, TArr): raise IllTyped("applying a non-function")
        if ft.dom != at: raise IllTyped(f"arg {show_ty(at)} != {show_ty(ft.dom)}")
        return ft.cod
    if isinstance(t, Con):                                  # introduction rule
        arg_types = ctor_spec(t.tyname, t.cname)
        if len(t.args) != len(arg_types): raise IllTyped(f"{t.cname}: arity")
        for a, A in zip(t.args, arg_types):
            if infer(ctx, a) != A: raise IllTyped(f"{t.cname}: bad arg type")
        return TInd(t.tyname)
    if isinstance(t, Rec):                                  # elimination rule
        ctors, C = DECLS[t.tyname], t.motive
        if len(t.methods) != len(ctors): raise IllTyped("wrong number of methods")
        for m, (cn, arg_types) in zip(t.methods, ctors):
            want, got = method_type(arg_types, t.tyname, C), infer(ctx, m)
            if got != want:
                raise IllTyped(f"method {cn}: {show_ty(got)} != {show_ty(want)}")
        if infer(ctx, t.target) != TInd(t.tyname): raise IllTyped("rec: bad target")
        return C
    raise IllTyped(f"unknown term {t}")

# ---------- Evaluator (beta + the derived iota-rule) ----------
@dataclass
class Clo: param: str; body: object; env: dict
@dataclass
class ConV: tyname: str; cname: str; args: list            # constructor VALUE

def apply_val(vf, va):
    assert isinstance(vf, Clo), f"applying non-closure {vf}"
    return ev({**vf.env, vf.param: va}, vf.body)

def apply_rec(tyname, motive, methods, v):                 # the iota-rule
    ctors = DECLS[tyname]
    idx = next(i for i, (cn, _) in enumerate(ctors) if cn == v.cname)
    _, arg_types = ctors[idx]
    f = methods[idx]
    for a_val, A in zip(v.args, arg_types):
        f = apply_val(f, a_val)                             # pass the argument
        if A == TInd(tyname):                              # ... and, if recursive,
            f = apply_val(f, apply_rec(tyname, motive, methods, a_val))  # the result
    return f

def ev(env, t):
    if isinstance(t, Var): return env[t.name]
    if isinstance(t, Lam): return Clo(t.param, t.body, env)
    if isinstance(t, App): return apply_val(ev(env, t.f), ev(env, t.a))
    if isinstance(t, Con): return ConV(t.tyname, t.cname, [ev(env, a) for a in t.args])
    if isinstance(t, Rec):
        methods = [ev(env, m) for m in t.methods]
        return apply_rec(t.tyname, t.motive, methods, ev(env, t.target))
    raise Exception(f"cannot eval {t}")

# ---------- Sugar ----------
def lam(x, ty, b): return Lam(x, ty, b)
def ap(f, *args):
    for a in args: f = App(f, a)
    return f

# =====================================================================
# 1. DECLARE Nat.  It is no longer special -- just the first declaration.
# =====================================================================
N = TInd("Nat")
declare("Nat", [("zero", []), ("succ", [N])])
zero = Con("Nat", "zero", ())
def succ(n): return Con("Nat", "succ", (n,))
def num(k):
    v = zero
    for _ in range(k): v = succ(v)
    return v
def to_int(v):
    k = 0
    while isinstance(v, ConV) and v.cname == "succ": k += 1; v = v.args[0]
    return k

# add/mul over the DERIVED Nat-recursor (same as systemt.py, now generic)
add = lam("m", N, lam("n", N,
        Rec("Nat", N,
            (Var("n"),                                           # zero: Nat
             lam("j", N, lam("r", N, succ(Var("r"))))),          # succ: Nat->Nat->Nat
            Var("m"))))
mul = lam("m", N, lam("n", N,
        Rec("Nat", N,
            (zero,
             lam("j", N, lam("r", N, ap(add, Var("n"), Var("r"))))),
            Var("m"))))

# =====================================================================
# 2. DECLARE a brand-new type, ListNat, and recurse over it.
# =====================================================================
L = TInd("ListNat")
declare("ListNat", [("nil", []), ("cons", [N, L])])              # cons: Nat -> ListNat -> ListNat
nil = Con("ListNat", "nil", ())
def cons(h, t): return Con("ListNat", "cons", (h, t))
def listnat(*ks):
    v = nil
    for k in reversed(ks): v = cons(num(k), v)
    return v

# sum : ListNat -> Nat   (cons-method gets head, tail, AND tail's sum)
summ = lam("xs", L,
        Rec("ListNat", N,
            (zero,                                               # nil : Nat
             lam("h", N, lam("t", L, lam("r", N,                 # cons: Nat->ListNat->Nat->Nat
                 ap(add, Var("h"), Var("r")))))),
            Var("xs")))
# length : ListNat -> Nat  (ignore head, succ the tail's length)
length = lam("xs", L,
        Rec("ListNat", N,
            (zero,
             lam("h", N, lam("t", L, lam("r", N, succ(Var("r")))))),
            Var("xs")))

# =====================================================================
# 3. Two more declared types: a non-recursive one (Bool) and a doubly
#    recursive one (Tree). No new interpreter code, just declarations.
# =====================================================================
Bool = TInd("Bool")
declare("Bool", [("false", []), ("true", [])])          # no recursive arg -> no C inserted
false_ = Con("Bool", "false", ())
true_  = Con("Bool", "true", ())
# toNat : Bool -> Nat   (rec_Bool : C -> C -> Bool -> C  is  if-then-else)
toNat = lam("b", Bool, Rec("Bool", N, (zero, succ(zero)), Var("b")))

Tr = TInd("Tree")
declare("Tree", [("leaf", []), ("node", [Tr, N, Tr])])  # node: Tree -> Nat -> Tree -> Tree
leaf = Con("Tree", "leaf", ())
def node(l, a, r): return Con("Tree", "node", (l, a, r))
# sumtree : Tree -> Nat   (two recursive args -> two C premises: ls, rs)
sumtree = lam("t", Tr,
        Rec("Tree", N,
            (zero,                                                        # leaf : Nat
             lam("l", Tr, lam("ls", N, lam("a", N, lam("r", Tr, lam("rs", N,
                 ap(add, Var("a"), ap(add, Var("ls"), Var("rs"))))))))),  # node method
            Var("t")))

# =====================================================================
# Run it.
# =====================================================================
def check(name, term): print(f"  {name:>7} : {show_ty(infer({}, term))}")
def run(label, term):  print(f"  {label:>16} = {to_int(ev({}, term))}")

print("declared types:", ", ".join(DECLS))
print("\ntype-checking (types derived from the declarations alone):")
check("add", add); check("mul", mul); check("sum", summ); check("length", length)
check("toNat", toNat); check("sumtree", sumtree)

print("\nevaluating:")
run("add 2 3", ap(add, num(2), num(3)))
run("mul 6 7", ap(mul, num(6), num(7)))
run("sum [1,2,3,4]", ap(summ, listnat(1, 2, 3, 4)))
run("length [1,2,3,4]", ap(length, listnat(1, 2, 3, 4)))
run("toNat true", ap(toNat, true_))
run("toNat false", ap(toNat, false_))
run("sumtree(2,3)", ap(sumtree, node(leaf, num(2), node(leaf, num(3), leaf))))

print("\nthe type-checker still bites (applying a ListNat function to a Nat):")
try:
    infer({}, ap(summ, num(5)))
except IllTyped as e:
    print(f"  rejected: {e}")
