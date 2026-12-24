"""A tiny type checker for the simply typed lambda calculus (STLC).

The whole point this file makes concrete:

    Type checking is STRUCTURAL RECURSION over the syntax tree.
    It is NOT beta-reduction.  It never *runs* the term.  It reads it.

That is why it always terminates even when running the term would not, and why
it needs no inputs: it reasons about *types*, not values.

The language is exactly what we built up in conversation:

    Types   A, B  ::=  Base            a base type, e.g. Bool, Nat
                    |  A → B           the type of an ACTION

    Terms   t     ::=  x               a variable (a name)
                    |  λx:A. t         an ACTION (we annotate the input A)
                    |  t t             USING an action: apply it to an argument

    Three typing rules, one per term form:

        x : A  is in the context                 (VARIABLE: look it up)
        ------------------------
        Γ ⊢ x : A

        Γ, x:A  ⊢  body : B                      (ACTION: B is DERIVED, not written)
        -----------------------------
        Γ  ⊢  (λx:A. body) : A → B

        Γ ⊢ f : A → B      Γ ⊢ a : A             (APPLICATION: a must fit f's slot)
        --------------------------------
        Γ  ⊢  (f a) : B

Run me:  python3 stlc.py
"""
from __future__ import annotations
from dataclasses import dataclass


# ===========================================================================
#  Types
# ===========================================================================
class Type:
    pass


@dataclass(frozen=True)
class Base(Type):
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Arrow(Type):
    domain: Type      # the type the action eats
    codomain: Type    # the type the action gives back

    def __str__(self) -> str:
        return f"Arrow({self.domain}, {self.codomain})"


# ===========================================================================
#  Terms  ("things" and "actions")
# ===========================================================================
class Term:
    pass


@dataclass(frozen=True)
class Variable(Term):
    name: str

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class Lambda(Term):              # λ(parameter : input_type). body   — an ACTION
    parameter: str
    input_type: Type
    body: Term

    def __str__(self) -> str:
        return f"λ{self.parameter}:{self.input_type}. {self.body}"


@dataclass(frozen=True)
class Application(Term):         # function argument                 — USE an action
    function: Term
    argument: Term

    def __str__(self) -> str:
        function_str = f"({self.function})" if isinstance(self.function, Lambda) else str(self.function)
        argument_str = f"({self.argument})" if isinstance(self.argument, (Lambda, Application)) else str(self.argument)
        return f"{function_str} {argument_str}"


# ===========================================================================
#  The checker  —  structural recursion, no evaluation
# ===========================================================================
class IllTyped(Exception):
    """Raised when a term cannot be given a type.  (A category error.)"""


Context = dict[str, Type]        # the "notebook of assumptions" (written Γ)


def infer(gamma: Context, term: Term) -> Type:
    """Compute the type of `term` in context `gamma`, or raise IllTyped.

    Note what this function never does: it never substitutes, never applies a
    λ, never reduces anything.  It only ever recurses into *smaller subterms*
    of a *finite* tree.  That is the whole reason it is guaranteed to stop.
    """
    # ---- VARIABLE: a lookup, not a computation --------------------------
    if isinstance(term, Variable):
        if term.name not in gamma:
            raise IllTyped(f"unbound variable '{term.name}'")
        return gamma[term.name]

    # ---- APPLICATION (f a): the argument must fit the function's slot ---
    if isinstance(term, Application):
        function_type = infer(gamma, term.function)
        argument_type = infer(gamma, term.argument)
        if not isinstance(function_type, Arrow):
            raise IllTyped(
                f"'{term.function}' has type {function_type}, "
                f"which is not a function — it cannot be applied")
        if argument_type != function_type.domain:
            raise IllTyped(
                f"argument '{term.argument}' has type {argument_type}, "
                f"but '{term.function}' expects {function_type.domain}")
        return function_type.codomain

    # ---- ACTION (λ): extend the context with the assumption that parameter has type input_type, then find the body's type --
    if isinstance(term, Lambda):
        extended = dict(gamma)                       # copy the context
        extended[term.parameter] = term.input_type   # add  parameter : input_type
        body_type = infer(extended, term.body)
        return Arrow(term.input_type, body_type)

    raise IllTyped(f"unknown term: {term!r}")


# ===========================================================================
#  A little signature of primitive constants, so we can write real terms
# ===========================================================================
Bool = Base("Bool")
Nat = Base("Nat")

signature: Context = {
    "true":   Bool,
    "false":  Bool,
    "not":    Arrow(Bool, Bool),
    "zero":   Nat,
    "succ":   Arrow(Nat, Nat),
    "iszero": Arrow(Nat, Bool),
}


# ===========================================================================
#  Demonstration.  Each entry is the exact expression passed to infer.
#  We eval the string and also print it, so what is shown is what is run.
# ===========================================================================
WELL_TYPED = [
    'Lambda("x", Bool, Variable("x"))',
    'Application(Variable("not"), Variable("true"))',
    'Application(Variable("succ"), Application(Variable("succ"), Variable("zero")))',
    'Lambda("f", Arrow(Bool, Bool), '
        'Lambda("x", Bool, '
            'Application(Variable("f"), Application(Variable("f"), Variable("x")))))',
]

ILL_TYPED = [
    'Application(Variable("not"), Variable("zero"))',
    'Application(Variable("true"), Variable("false"))',
    'Variable("y")',
]

def in_arrow_notation(a_type: Type) -> str:
    """Render a type with the → arrow, e.g. (Bool → Bool) → Bool → Bool."""
    if isinstance(a_type, Arrow):
        left = in_arrow_notation(a_type.domain)
        if isinstance(a_type.domain, Arrow):
            left = f"({left})"
        return f"{left} → {in_arrow_notation(a_type.codomain)}"
    return str(a_type)          # a base type prints as its name


def in_lambda_notation(term: Term) -> str:
    """Render a term in λ-notation, e.g. λf:Bool → Bool. λx:Bool. f (f x)."""
    if isinstance(term, Variable):
        return term.name
    if isinstance(term, Lambda):
        return f"λ{term.parameter}:{in_arrow_notation(term.input_type)}. {in_lambda_notation(term.body)}"
    if isinstance(term, Application):
        function = in_lambda_notation(term.function)
        if isinstance(term.function, Lambda):
            function = f"({function})"
        argument = in_lambda_notation(term.argument)
        if isinstance(term.argument, (Lambda, Application)):
            argument = f"({argument})"
        return f"{function} {argument}"
    return str(term)


if __name__ == "__main__":
    for expression in WELL_TYPED:
        term = eval(expression)
        print(f">>> infer(signature, {expression})")
        print(infer(signature, term))
        print()

    print("The same terms in ordinary λ-notation, with the type each was given:")
    print()
    for expression in WELL_TYPED:
        term = eval(expression)
        print(f"{in_lambda_notation(term)}  :  {in_arrow_notation(infer(signature, term))}")
    print()

    for expression in ILL_TYPED:
        term = eval(expression)
        print(f">>> infer(signature, {expression})")
        try:
            infer(signature, term)
        except IllTyped as error:
            print(f"IllTyped: {error}")
        print()
