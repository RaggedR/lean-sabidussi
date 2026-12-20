"""A tiny propositional theorem prover: backward search over the rules.

No truth tables. We never enumerate the 2^n worlds (impossible anyway once the
universe is infinite). We decide Gamma |- G by APPLYING THE DERIVATION RULES
backwards until every leaf is an axiom. A successful search IS a proof.

Formulas are nested tuples:
    ('var', 'p')          an atom
    ('bot',)              falsum  (negation is  A -> bot)
    ('imp', A, B)         A -> B
    ('and', A, B)         A & B
    ('or',  A, B)         A | B

The rules are Dyckhoff's contraction-free sequent calculus G4ip, which is sound
and complete for intuitionistic propositional logic and, crucially, TERMINATES:
every premise is strictly simpler than its conclusion, so the search is finite.
"""

BOT = ('bot',)

def is_atom(f):   return f[0] == 'var'

def prove(gamma, goal):
    """Return True iff  gamma |- goal  is derivable. gamma is a frozenset."""
    # --- Axiom and bottom-left: the leaves of a proof ------------------------
    if goal in gamma or BOT in gamma:
        return True

    # --- Right rules (decompose the goal) ------------------------------------
    if goal[0] == 'and':                       # &-introduction: prove both
        if prove(gamma, goal[1]) and prove(gamma, goal[2]):
            return True
    if goal[0] == 'or':                        # |-introduction (non-invertible): try both branches
        if prove(gamma, goal[1]) or prove(gamma, goal[2]):
            return True
    if goal[0] == 'imp':                        # ->-introduction: assume, prove
        if prove(gamma | {goal[1]}, goal[2]):
            return True

    # --- Left rules (use an assumption) --------------------------------------
    for phi in gamma:
        rest = gamma - {phi}
        if phi[0] == 'and':                     # &-left: split the pair
            if prove(rest | {phi[1], phi[2]}, goal):
                return True
        elif phi[0] == 'or':                    # |-left: case split
            if prove(rest | {phi[1]}, goal) and prove(rest | {phi[2]}, goal):
                return True
        elif phi[0] == 'imp':                   # ->-left, by shape of antecedent
            a, b = phi[1], phi[2]
            if is_atom(a) or a == BOT:          #   atom -> b : modus ponens
                if a in rest and prove(rest | {b}, goal):
                    return True
            elif a[0] == 'and':                 #   (c&d)->b  ==  c->(d->b)
                c, d = a[1], a[2]
                if prove(rest | {('imp', c, ('imp', d, b))}, goal):
                    return True
            elif a[0] == 'or':                  #   (c|d)->b  ==  c->b , d->b
                c, d = a[1], a[2]
                if prove(rest | {('imp', c, b), ('imp', d, b)}, goal):
                    return True
            elif a[0] == 'imp':                 #   (c->d)->b : Dyckhoff's rule
                c, d = a[1], a[2]
                if prove(rest | {('imp', d, b)}, ('imp', c, d)) \
                   and prove(rest | {b}, goal):
                    return True

    return False

def is_theorem(goal):
    return prove(frozenset(), goal)


# --------------------------------------------------------------------------
if __name__ == '__main__':
    p, q, r = ('var', 'p'), ('var', 'q'), ('var', 'r')
    def Imp(a, b): return ('imp', a, b)
    def And(a, b): return ('and', a, b)
    def Or(a, b):  return ('or', a, b)
    def Not(a):    return ('imp', a, BOT)

    tests = [
        ("p -> p",                         Imp(p, p),                                   True),
        ("p -> (q -> p)",                  Imp(p, Imp(q, p)),                           True),
        ("(p&q) -> p",                     Imp(And(p, q), p),                           True),
        ("p -> (p | q)",                   Imp(p, Or(p, q)),                            True),
        ("(p->q)->(q->r)->(p->r)",         Imp(Imp(p,q), Imp(Imp(q,r), Imp(p,r))),      True),
        ("(p|q)->(q|p)",                   Imp(Or(p,q), Or(q,p)),                       True),
        ("p & (p->q) -> q  (mod. ponens)", Imp(And(p, Imp(p,q)), q),                    True),
        ("~~(p | ~p)",                     Not(Not(Or(p, Not(p)))),                     True),
        ("p | ~p   (excluded middle)",     Or(p, Not(p)),                               False),
        ("~~p -> p (double negation)",     Imp(Not(Not(p)), p),                         False),
        ("((p->q)->p)->p  (Peirce)",       Imp(Imp(Imp(p,q), p), p),                    False),
        ("q  (a non-theorem)",             q,                                           False),
    ]
    ok = True
    for name, formula, expected in tests:
        got = is_theorem(formula)
        flag = "ok " if got == expected else "FAIL"
        if got != expected:
            ok = False
        print(f"  [{flag}] {name:34s} provable={got}  (expected {expected})")
    print("\nAll correct." if ok else "\nSOME TESTS FAILED.")
