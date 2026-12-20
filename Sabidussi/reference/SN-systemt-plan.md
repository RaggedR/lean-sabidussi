# Plan: prove Strong Normalisation of System T in Lean

**For the next instance.** Robin wants System T's strong-normalisation theorem machine-checked in
Lean, as the capstone companion to `curry-howard-dependent-types.tex` (which *states* SN without
proof — see the §12 "System T" totality box and the §26 "What the proof costs" note). This file is
the plan. Read it, then execute top to bottom.

## 0. What this is and is not (read before starting)

- **It is** a known, bounded formalisation of a classic theorem (Tait's reducibility / logical
  relations). No research risk. The grind is binders and substitution, not the mathematics.
- **It is not** a resolution of the consistency worry. Proving System T SN *in Lean* proves the
  weaker system (ε₀ strength) inside CIC (≫ ε₀). The bigger vouches for the smaller — the tower
  move. Expect explicitness and a checked theorem, **not** foundational reassurance. Do not oversell
  it in the document; the §26 box is already honest about this and must stay honest.
- **Operational reference:** `systemt.py` and `systemt_ind.py` in this directory are the same System
  T, as a runnable interpreter. The Lean proof is about *that* calculus. Keep the reduction rules in
  sync with them (β, and the ι-rule `rec z s (succ m) ⇝ s m (rec z s m)`, `rec z s zero ⇝ z`).

## 1. First move — DO NOT reinvent (half a day, saves weeks)

Search for an existing formalisation to port/stand on. This has been done many times.
- [ ] Search Mathlib for STLC / logical relations / strong normalisation (likely absent for System T,
      but check `Mathlib/Logic`, any `Computability`/PL corners).
- [ ] Search GitHub + Lean Zulip (`leanprover` community) for "strong normalization STLC Lean",
      "logical relations Lean", "System T Lean".
- [ ] Look at the canonical **Agda** and **Coq** proofs and port the structure:
      - Agda: PLFA has the binding/substitution infrastructure and a SN-style development; there are
        standalone Agda System-T / Gödel's T normalisation proofs.
      - Coq: Girard-style STLC SN is classic (Software-Foundations-adjacent). Port the proof *shape*,
        not the syntax.
- [ ] Decide: port an existing proof (strongly preferred) vs. from scratch. Record the decision here.

## 2. Representation decision (make it once, commit)

**Recommended: intrinsically-typed de Bruijn syntax.** Terms indexed by context and type:

```
inductive Ty | base | nat | arrow (A B : Ty)
abbrev Ctx := List Ty
inductive Tm : Ctx → Ty → Type
  | var   : Member A Γ → Tm Γ A
  | lam   : Tm (A :: Γ) B → Tm Γ (A.arrow B)
  | app   : Tm Γ (A.arrow B) → Tm Γ A → Tm Γ B
  | zero  : Tm Γ .nat
  | succ  : Tm Γ .nat → Tm Γ .nat
  | recN  : Tm Γ C → Tm Γ (.nat.arrow (C.arrow C)) → Tm Γ .nat → Tm Γ C
```

Why: type preservation is then *free* (every term is well-typed by construction), and the logical
relation stays clean. The price is renaming/substitution lemmas on the intrinsic syntax — write them
once, early, and test them (see §5). If the intrinsic substitution algebra fights you, fall back to
**raw de Bruijn + a separate typing judgement + a proved preservation lemma** — more boilerplate but
the substitution lemmas are more familiar. Do not use named variables; capture-avoidance will eat the
schedule.

## 3. The proof skeleton (Tait reducibility) — the checklist

In dependency order. Each is a definition or lemma to land and `#check`/test before moving on.

- [ ] **Reduction** `Step : Tm Γ A → Tm Γ A → Prop`: β for `app (lam t) s`, and the two ι-rules for
      `recN`. Include congruence/closure rules so reduction can happen under contexts (or use a
      separate evaluation-context formulation).
- [ ] **SN predicate.** Either `SN t := Acc (fun a b => Step b a) t`, or the inductive
      `SN t` := "every one-step reduct of `t` is SN". The inductive form is usually easier to use.
      Prove basic closure: a term all of whose reducts are SN is SN; sub-terms of SN are SN as needed.
- [ ] **Reducibility** `Red : (A : Ty) → Tm Γ A → Prop`, by recursion on `A`:
      - `Red base t      := SN t`
      - `Red nat  t      := SN t`   (plus, if needed, a closure clause for `succ`)
      - `Red (A⇒B) t     := SN t ∧ ∀ s, Red A s → Red B (app t s)`
- [ ] **CR1/CR2/CR3 (the reducibility-candidate lemmas):**
      - `Red A t → SN t`                         (CR1)
      - `Red A t → Step t t' → Red A t'`         (CR2, closure under reduction)
      - neutral + all reducts reducible → reducible (CR3). These three are the spine; prove by
        induction on `A`.
- [ ] **The fundamental lemma (semantic soundness).** Every well-typed term is reducible under every
      reducible substitution: `∀ (γ : reducible substitution for Γ), Red A (t[γ])`. Induction on `t`.
      Cases var/lam/app/zero/succ are routine from CR1–CR3.
- [ ] **THE hard case — `recN`.** Showing `recN z s n` reducible, given `z`, `s`, `n` reducible, is
      the one real obstacle (it's what makes System T harder than STLC). Prove it by induction on the
      *reducibility/SN structure of `n`*: handle `zero` (fires to `z`), `succ m` (fires to
      `s m (recN z s m)`, use the IH on `m`), and the neutral/reducing cases via CR3. Budget most of
      your time here.
- [ ] **Conclude.** Instantiate the fundamental lemma at the identity substitution (variables are
      reducible by CR3), get `Red A t`, then CR1 gives `SN t`. State the headline:
      `theorem systemT_SN : ∀ {Γ A} (t : Tm Γ A), SN t`.

## 4. Definition of done

- [ ] `systemT_SN` proved, `sorry`-free, builds against the repo toolchain (`leanprover/lean4`,
      currently v4.30.0-rc2 — see `lean-toolchain`).
- [ ] A short `README`/docstring in the Lean file pointing back to `curry-howard-dependent-types.tex`
      (§12, §26) and to `systemt.py` as the operational twin.
- [ ] Update the document: change §12's "we do not prove this here" and §26's "What the proof costs"
      note to point at the now-existing Lean proof. **Keep the honesty**: it proves System T SN *in*
      CIC; it does not and cannot settle CIC's own consistency (Gödel). Do not let the loop-closing
      tempt an overclaim.

## 5. Pitfalls (where the time actually goes)

- **Substitution is 60–70% of the effort.** Write renaming, then substitution, then the
  substitution-composition lemma, and *test them on concrete terms* before touching reducibility. If
  these aren't rock-solid, everything above collapses.
- **Reduction under binders / congruence** is fiddly with intrinsic typing. Consider a small-step
  relation with explicit congruence rules, or evaluation contexts; pick one and stick to it.
- **SN as `Acc`** is clean to state but sometimes awkward to use; the inductive `SN` with an
  `SN.intro` eliminator is often friendlier for CR2/CR3. Try the inductive one first.
- **Don't prove confluence** — SN does not need it. Skip it.
- Three-strike rule: if the `recN` case fights back after three genuinely different attempts, stop and
  bring the exact stuck goal to Robin rather than grinding.

## 6. Estimate

Feasibility ~90%+ (done many times elsewhere). Effort: a few hundred to ~1500 lines; days to ~2 weeks,
dominated by §5. Mathematical difficulty: moderate and standard. The only real unknown is how much
the chosen binder representation fights you — which is exactly why §1 (find prior art) comes first.
