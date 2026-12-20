"""
A toy System T.

System T = simply-typed lambda-calculus  +  the inductive type Nat  +  its recursor.
That is the whole of it: take STLC, add two constructors (zero, succ) and one
eliminator (rec) with its computation rule, and you can compute every provably-total
function of arithmetic -- including Ackermann, which is not primitive recursive.

  - TYPES:  Nat,  A -> B
  - TERMS:  x,  (lam x:A. t),  (f a),  zero,  succ t,  rec[base, step, n]
  - rec computation (the iota-rule, the eliminator forced by the two constructors):
        rec z s zero      =  z
        rec z s (succ m)  =  s m (rec z s m)
  - rec has type:  A -> (Nat -> A -> A) -> Nat -> A    (A may itself be a function type)

(The logical layer -- <>, absurd, em -- is orthogonal; System T is about data, so it
is not here. Unit/Bool would each be one more trivial inductive type.)
"""
from __future__ import annotations
from dataclasses import dataclass
import sys
sys.setrecursionlimit(1_000_000)

# ---------- Types ----------
@dataclass(frozen=True)
class TNat: pass
@dataclass(frozen=True)
class TArr:
    dom: "Ty"; cod: "Ty"
Ty = object
def show_ty(t):
    if isinstance(t, TNat): return "Nat"
    return f"({show_ty(t.dom)} -> {show_ty(t.cod)})"

# ---------- Terms ----------
@dataclass(frozen=True)
class Var: name: str
@dataclass(frozen=True)
class Lam: param: str; ty: object; body: object
@dataclass(frozen=True)
class App: f: object; a: object
@dataclass(frozen=True)
class Zero: pass
@dataclass(frozen=True)
class Succ: n: object
@dataclass(frozen=True)
class Rec: base: object; step: object; num: object

# ---------- Type checker (structural recursion; it reads the term, never runs it) ----------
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
        if ft.dom != at: raise IllTyped(f"arg {show_ty(at)} != expected {show_ty(ft.dom)}")
        return ft.cod
    if isinstance(t, Zero):
        return TNat()
    if isinstance(t, Succ):
        if infer(ctx, t.n) != TNat(): raise IllTyped("succ of non-Nat")
        return TNat()
    if isinstance(t, Rec):
        A = infer(ctx, t.base)                         # result type = type of base
        want = TArr(TNat(), TArr(A, A))                # step : Nat -> A -> A
        if infer(ctx, t.step) != want: raise IllTyped("bad step type")
        if infer(ctx, t.num) != TNat(): raise IllTyped("rec on non-Nat")
        return A
    raise IllTyped(f"unknown term {t}")

# ---------- Evaluator (environment-based big-step: beta + iota) ----------
@dataclass
class Clo: param: str; body: object; env: dict

def ev(env, t):
    if isinstance(t, Var):  return env[t.name]
    if isinstance(t, Lam):  return Clo(t.param, t.body, env)
    if isinstance(t, App):
        vf, va = ev(env, t.f), ev(env, t.a)
        return ev({**vf.env, vf.param: va}, vf.body)        # beta
    if isinstance(t, Zero): return 0 if False else Zero()   # keep Nat as Zero/Succ values
    if isinstance(t, Succ): return Succ(ev(env, t.n))
    if isinstance(t, Rec):
        n = ev(env, t.num)
        k = to_int(n)
        acc = ev(env, t.base)
        step = ev(env, t.step)                              # Clo : Nat -> A -> A
        for i in range(k):                                  # iota, folded 0..k-1
            inner = ev({**step.env, step.param: from_int(i)}, step.body)  # step i : A -> A
            acc = ev({**inner.env, inner.param: acc}, inner.body)         # (step i) acc
        return acc
    raise Exception(f"cannot eval {t}")

def to_int(v):
    k = 0
    while isinstance(v, Succ): k += 1; v = v.n
    return k
def from_int(k):
    v = Zero()
    for _ in range(k): v = Succ(v)
    return v

# ---------- Sugar ----------
def lam(x, ty, body): return Lam(x, ty, body)
N = TNat()
def arr(*ts):
    t = ts[-1]
    for d in reversed(ts[:-1]): t = TArr(d, t)
    return t
def ap(f, *args):
    for a in args: f = App(f, a)
    return f
def num(k): return from_int(k)

# ---------- The programs ----------
# add m n : recurse on m. add 0 n = n ; add (succ j) n = succ (add j n)
add = lam("m", N, lam("n", N,
        Rec(base=Var("n"),
            step=lam("j", N, lam("r", N, Succ(Var("r")))),
            num=Var("m"))))

# mul m n : recurse on m. mul 0 n = 0 ; mul (succ j) n = add n (mul j n)
mul = lam("m", N, lam("n", N,
        Rec(base=Zero(),
            step=lam("j", N, lam("r", N, ap(add, Var("n"), Var("r")))),
            num=Var("m"))))

# Ackermann -- the flex: recursion at a FUNCTION type (A = Nat -> Nat).
#   ack 0       = succ
#   ack (j+1)   = n |-> f^(n+1)(1)        where f = ack j
ack = lam("m", N,
        Rec(base = lam("n", N, Succ(Var("n"))),                    # ack 0 = succ
            step = lam("j", N, lam("f", arr(N, N), lam("n", N,
                     Rec(base = ap(Var("f"), Succ(Zero())),        # f 1
                         step = lam("k", N, lam("r", N, ap(Var("f"), Var("r")))),
                         num  = Var("n"))))),                      # => f^(n+1)(1)
            num = Var("m")))

# ---------- Run it ----------
def check(name, term):
    print(f"{name:>4} : {show_ty(infer({}, term))}")
def run(label, term):
    print(f"{label:>12} = {to_int(ev({}, term))}")

print("type-checking (System T is TYPED):")
check("add", add); check("mul", mul); check("ack", ack)
print("\nevaluating (System T COMPUTES, and always terminates):")
run("add 2 3", ap(add, num(2), num(3)))
run("mul 4 5", ap(mul, num(4), num(5)))
run("mul 6 7", ap(mul, num(6), num(7)))
run("ack 2 3", ap(ack, num(2), num(3)))
run("ack 3 3", ap(ack, num(3), num(3)))
