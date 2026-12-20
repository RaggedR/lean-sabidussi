-- Lean cross-check for deptypes.py  (ACCEPTED cases).  Core Lean 4 only; no Mathlib.
-- Each `example` is the Lean twin of a term deptypes.py type-checks.  Lean's kernel is the
-- oracle: this file compiles with no errors iff Lean accepts exactly what deptypes.py accepts.

-- 1. polymorphic identity : (A : Type) → A → A
example : (A : Type) → A → A := fun A x => x

-- 2. addition computes: 2 + 2 reduces to 4 (Nat.add recurses on its 2nd arg, like deptypes' add)
example : 2 + 2 = 4 := rfl

-- 3. the payoff: refl type-checks up to definitional equality -- 2 + 2 and 4 share a normal form
example : (2 + 2 : Nat) = 4 := rfl

-- 4. a dependent RETURN type: for every b, refl b : b = b   (the body's type mentions b)
example : (b : Nat) → b = b := fun b => rfl

-- 5. the free law n + 0 = n holds by rfl (the earned 0 + n would need induction)
example : (n : Nat) → n + 0 = n := fun _ => rfl
