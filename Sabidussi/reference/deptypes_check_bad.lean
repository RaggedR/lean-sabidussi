-- Lean cross-check for deptypes.py  (REJECTED cases).  This file is MEANT to fail:
-- Lean must report an error on EACH line, agreeing with what deptypes.py rejects.

example : (2 + 2 : Nat) = 5 := rfl    -- deptypes: refl (add 2 2 = 5) rejected  (4 ≠ 5)
example : (0 : Nat) = 1 := rfl        -- deptypes: refl at the false equation 0 = 1 rejected
example : Nat := (1 : Nat) 1          -- deptypes: applying a Nat as a function rejected
