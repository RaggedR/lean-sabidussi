"""A first-order (predicate) theorem prover, reusing the propositional one.

Idea (Herbrand): a first-order formula is valid iff its negation is
unsatisfiable, and -- Herbrand's theorem -- an unsatisfiable universal formula
has a *finite* set of GROUND instances that is already propositionally
unsatisfiable. So we:

    1. negate, push to negation-normal form, Skolemize  ->  a quantifier-free
       matrix M with free (universally meant) variables;
    2. grow the Herbrand universe of ground terms;
    3. instantiate M at every tuple of ground terms seen so far;
    4. ask the PROPOSITIONAL prover whether that set of instances is
       contradictory -- i.e. prove(instances, bot).

Step 4 is pure reuse: a set Gamma of quantifier-free formulas is unsatisfiable
exactly when Gamma |- bot, which `prove` already decides (classical and
intuitionistic inconsistency coincide, by Glivenko). Step 3 is where
decidability dies: there is no bound on how many instances we need, so the
loop in step 2-4 may run forever -- which is correct, first-order validity is
only semi-decidable.

Input formulas (quantifiers explicit):
    ('pred', 'P', (t, ...))   atom          term:  ('v','x')  variable
    ('not', A)                                     ('fn','f',(t,...))  f(...)  (() = constant)
    ('and'|'or'|'imp', A, B)
    ('all'|'ex', 'x', A)
"""

import itertools
from prover import prove, BOT          # <-- the propositional prover, unchanged

# ---------------------------------------------------------------------------
# term / formula helpers
# ---------------------------------------------------------------------------
def subst(term_or_f, x, t):
    """Replace the variable x by term t, in a term or a quantifier-free formula."""
    h = term_or_f[0]
    if h == 'v':   return t if term_or_f[1] == x else term_or_f
    if h == 'fn':  return ('fn', term_or_f[1], tuple(subst(a, x, t) for a in term_or_f[2]))
    if h == 'pred':return ('pred', term_or_f[1], tuple(subst(a, x, t) for a in term_or_f[2]))
    if h in ('and', 'or', 'imp'):
        return (h, subst(term_or_f[1], x, t), subst(term_or_f[2], x, t))
    if h == 'not': return ('not', subst(term_or_f[1], x, t))
    if h in ('all', 'ex'):                         # don't substitute a bound variable
        if term_or_f[1] == x: return term_or_f
        return (h, term_or_f[1], subst(term_or_f[2], x, t))
    return term_or_f

def nnf(f, positive=True):
    """Negation-normal form; `positive=False` means we are under a negation."""
    h = f[0]
    if h == 'pred':  return f if positive else ('not', f)
    if h == 'not':   return nnf(f[1], not positive)
    if h == 'and':   return (('and' if positive else 'or'),  nnf(f[1], positive), nnf(f[2], positive))
    if h == 'or':    return (('or'  if positive else 'and'), nnf(f[1], positive), nnf(f[2], positive))
    if h == 'imp':   # A -> B  ==  ~A | B
        return (('or' if positive else 'and'),
                nnf(f[1], not positive), nnf(f[2], positive))
    if h == 'all':   return (('all' if positive else 'ex'), f[1], nnf(f[2], positive))
    if h == 'ex':    return (('ex'  if positive else 'all'), f[1], nnf(f[2], positive))
    raise ValueError(f)

_sk = itertools.count()
def skolemize(f, univ=()):
    """NNF -> quantifier-free matrix; existentials become Skolem terms of the
    universals in scope; universals are dropped, their variables left free."""
    h = f[0]
    if h in ('pred', 'not'):   return f
    if h in ('and', 'or'):     return (h, skolemize(f[1], univ), skolemize(f[2], univ))
    if h == 'all':             return skolemize(f[2], univ + (f[1],))
    if h == 'ex':
        sk = ('fn', f'sk{next(_sk)}', tuple(('v', u) for u in univ))
        return skolemize(subst(f[2], f[1], sk), univ)
    raise ValueError(f)

def free_vars(f, acc):
    h = f[0]
    if h == 'v':   acc.add(f[1])
    elif h in ('fn', 'pred'):      [free_vars(a, acc) for a in f[2]]
    elif h == 'not':               free_vars(f[1], acc)
    elif h in ('and', 'or', 'imp'):free_vars(f[1], acc); free_vars(f[2], acc)
    return acc

def signature(f, consts, funcs):
    h = f[0]
    if h == 'fn':
        (consts if not f[2] else funcs).add((f[1], len(f[2])))
        [signature(a, consts, funcs) for a in f[2]]
    elif h == 'pred':              [signature(a, consts, funcs) for a in f[2]]
    elif h == 'not':               signature(f[1], consts, funcs)
    elif h in ('and', 'or', 'imp'):signature(f[1], consts, funcs); signature(f[2], consts, funcs)

def herbrand(consts, funcs, depth):
    """Ground terms of height <= depth."""
    terms = [('fn', c, ()) for c, _ in consts] or [('fn', 'a', ())]
    for _ in range(depth):
        new = list(terms)
        for name, ar in funcs:
            for args in itertools.product(terms, repeat=ar):
                new.append(('fn', name, args))
        terms = new
    # dedup, keep stable
    seen, out = set(), []
    for t in terms:
        if t not in seen: seen.add(t); out.append(t)
    return out

# ---------------------------------------------------------------------------
# ground atom -> propositional atom  (so `prove` runs completely unchanged)
# ---------------------------------------------------------------------------
def term_str(t):  return t[1] if not t[2] else f"{t[1]}({','.join(map(term_str, t[2]))})"
def to_prop(f):
    h = f[0]
    if h == 'pred': return ('var', f"{f[1]}({','.join(map(term_str, f[2]))})")
    if h == 'not':  return ('imp', to_prop(f[1]), BOT)      # ~A  ==  A -> bot
    return (h, to_prop(f[1]), to_prop(f[2]))

# ---------------------------------------------------------------------------
# the prover
# ---------------------------------------------------------------------------
def valid(phi, max_depth=4):
    """True if phi is (classically) valid; None if no proof up to max_depth."""
    matrix = skolemize(nnf(('not', phi)))              # negate, NNF, Skolemize
    fv     = sorted(free_vars(matrix, set()))
    consts, funcs = set(), set()
    signature(matrix, consts, funcs)
    for depth in range(max_depth + 1):
        terms = herbrand(consts, funcs, depth)
        instances = set()
        for assign in itertools.product(terms, repeat=len(fv)):
            g = matrix
            for x, t in zip(fv, assign):
                g = subst(g, x, t)
            instances.add(to_prop(g))
        if prove(frozenset(instances), BOT):           # <-- reuse: unsat iff |- bot
            return True
    return None


# ---------------------------------------------------------------------------
if __name__ == '__main__':
    def P(t):      return ('pred', 'P', (t,))
    def Q(t):      return ('pred', 'Q', (t,))
    def R(s, t):   return ('pred', 'R', (s, t))
    def V(n):      return ('v', n)
    def C(n):      return ('fn', n, ())
    def Imp(a, b): return ('imp', a, b)
    def And(a, b): return ('and', a, b)
    def Or(a, b):  return ('or', a, b)
    def Not(a):    return ('not', a)
    def All(x, a): return ('all', x, a)
    def Ex(x, a):  return ('ex', x, a)
    a = C('a')

    tests = [
        ("forall x.P(x) -> P(a)",            Imp(All('x', P(V('x'))), P(a)),                         True),
        ("P(a) -> exists x.P(x)",            Imp(P(a), Ex('x', P(V('x')))),                          True),
        ("forall x.P(x) -> exists x.P(x)",   Imp(All('x', P(V('x'))), Ex('x', P(V('x')))),           True),
        ("(Ax.P->Q & Ax.P) -> Ax.Q",         Imp(And(All('x', Imp(P(V('x')), Q(V('x')))),
                                                     All('x', P(V('x')))), All('x', Q(V('x')))),     True),
        ("drinker: Ex.(P(x)->Ay.P(y))",      Ex('x', Imp(P(V('x')), All('y', P(V('y'))))),           True),
        ("Ex.Ay.R(x,y) -> Ay.Ex.R(x,y)",     Imp(Ex('x', All('y', R(V('x'), V('y')))),
                                                 All('y', Ex('x', R(V('x'), V('y'))))),              True),
        ("exists x.P(x) -> forall x.P(x)",   Imp(Ex('x', P(V('x'))), All('x', P(V('x')))),           None),
        ("P(a) -> forall x.P(x)",            Imp(P(a), All('x', P(V('x')))),                         None),
        ("Ay.Ex.R -> Ex.Ay.R (INVALID)",     Imp(All('y', Ex('x', R(V('x'), V('y')))),
                                                 Ex('x', All('y', R(V('x'), V('y'))))),              None),
        ("exists x.P(x)  (not valid)",       Ex('x', P(V('x'))),                                     None),
    ]
    ok = True
    for name, phi, expected in tests:
        # Valid formulas get a real bound; invalid ones never halt (and blow up
        # with any relation of arity >= 2), so we cap them shallow.
        got = valid(phi, max_depth=3 if expected else 1)
        flag = 'ok ' if got == expected else 'FAIL'
        if got != expected: ok = False
        print(f"  [{flag}] {name:34s} valid={got}  (expected {expected})")
    print('\nAll correct.' if ok else '\nSOME TESTS FAILED.')
