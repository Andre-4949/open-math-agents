import Mathlib

/-!
# Distributivity of an infinite full-support product

Source: https://mathoverflow.net/questions/363264
Credit: @futurum-dev

Question (MO 363264, asked by "skew", one revision that only edited the tags, no
answers): "Suppose we have a sequence of posets {ℙₙ : n ∈ ω} such that for each n,
ℙₙ₊₁ is |ℙₙ|⁺-distributive. Is ∏_{n>0} ℙₙ necessarily |ℙ₀|-distributive?"
In the comments the asker confirms that the product has full support ("Jawohl") and
that κ-distributive means "for any α < κ the intersection of α dense open sets is
dense" ("The latter").

Formalization notes.
* Forcing convention: stronger conditions are smaller. `forcingDense D` says that
  every condition has an extension in `D`; "open" is `IsLowerSet`. `distributive P κ`
  quantifies over index types `I` with `#I < κ`, as the asker specified.
* The full-support product of `ℙₙ` for `n > 0` is the Pi type
  `(n : ℕ) → P (n + 1)` with the pointwise order; `|ℙₙ|⁺` is
  `Order.succ (Cardinal.mk (P n))` (for finite cardinals this is `|ℙₙ| + 1`).
* Nontriviality (`noAtoms`). The post puts no condition on the posets, but read
  literally the question is answered "no" by trivial forcing: if ℙ₁ is a one-point
  poset then ℙ₂ only has to be 2-distributive, which every poset is, and any ℙ₂ that
  is not ω₁-distributive (for example `ℕᵒᵈ`) together with an uncountable ℙ₀ is a
  counterexample. Asking only that the posets be infinite does not help: an infinite
  antichain ℙ₁ = ℕ is fully distributive and lets ℙ₂ be any ω₁-distributive forcing
  that adds a subset of ω₁ (with |ℙ₀| ≥ ω₂). In both cases ℙ₁ is atomic, so as a
  forcing notion it is trivial. We therefore require each factor ℙₙ₊₁ to have no atoms
  in the forcing sense: every condition has two incompatible extensions (Jech's and
  Kunen's standard nontriviality assumption). For such a poset, `|ℙ|⁺`-distributivity
  fails (the dense open sets `{q | q ≤ p ∨ q ⊥ p}`, `p ∈ ℙ`, have empty intersection),
  so the hypotheses force `|ℙ₀| < |ℙ₁| < |ℙ₂| < …` once the factors are nonempty, which
  is evidently the situation the question is about.
* ℙ₀ enters only through its size, so it gets no nontriviality condition. Empty
  factors are allowed; they make the product empty and hence trivially distributive,
  so they cannot produce counterexamples.
* The weaker nontriviality "the atoms are not dense" gives an equivalent question
  (restrict every factor to its atomless part and pass to a subsequence; finite
  products are handled by the usual Easton-type argument; an informal sketch, not
  Lean-checked), so the choice of `noAtoms` should not change the answer.
* Universe: all posets live in `Type`, which is the ZFC setting of the question.

`main` states the negative answer ("not necessarily"), as the previous version did; a
proof needs a sequence of atomless factors, and a disproof proves the positive answer.
-/

namespace OMA.S_mo_363264

universe u

def forcingDense {P : Type u} [PartialOrder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

def distributive (P : Type u) [PartialOrder P] (κ : Cardinal.{u}) : Prop :=
  ∀ (I : Type u), Cardinal.mk I < κ → ∀ D : I → Set P,
    (∀ i, forcingDense (D i) ∧ IsLowerSet (D i)) →
    forcingDense (⋂ i, D i)

/-- `P` has no atoms in the forcing sense: every condition has two incompatible
extensions. -/
def noAtoms (P : Type u) [PartialOrder P] : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ r ≤ p, ∀ s : P, s ≤ q → ¬ s ≤ r

theorem main :
    ¬ ∀ P : ℕ → PartOrd.{0},
      (∀ n, noAtoms (P (n + 1))) →
      (∀ n, distributive (P (n + 1)) (Order.succ (Cardinal.mk (P n)))) →
      distributive ((n : ℕ) → P (n + 1)) (Cardinal.mk (P 0)) := by
  sorry

end OMA.S_mo_363264
