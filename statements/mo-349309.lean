import Mathlib
/-!
# MathOverflow 349309: Exact capture of Stoch by a one-colour dagger calculus

Source: https://mathoverflow.net/questions/349309

The post asks whether the one-colour fragment of the ZX-calculus (a single †-Frobenius algebra,
the "Z-calculus") has completeness results relative to the category Stoch of stochastic matrices,
citing Coecke–Paquette–Pavlovic, "Classical and quantum structuralism" (arXiv:0904.1997):
"Can we show that we can capture exactly Stoch, or is it possible the axiomitization misses
something?"

Stated: even disregarding the particular spider interpretation, no dagger calculus can have full,
faithful and essentially surjective semantics in finite stochastic matrices. Hence a calculus
with a dagger (as the title's †-Frobenius algebra has) cannot capture exactly Stoch. This matches
the cited paper's own remark (§3.5, after Def. 3.23) that the category of stochastic maps "does
not inherit dagger structure".

Formalization notes:
* Objects of Stoch are the finite cardinals, `Stoch a b` = column-stochastic `b × a` matrices
  (maps `a → b`), with Fritz's convention (arXiv:0902.2554, Def. 2.1) that `Stoch 0 n` has one
  element and `Stoch n 0` is empty for `n > 0`.
* The calculus is abstracted to a type of objects `C`, hom-types `H`, and an involution
  `dag : H X Y → H Y X`. No composition, monoidal or Frobenius structure is assumed. Dropping
  them weakens the hypotheses, so the claim is STRONGER than the categorical one: a full and
  faithful functor gives the hom bijections, and an identity-on-objects involutive contravariant
  dagger gives `dag`.
* Stoch is skeletal (stochastic isomorphisms are permutation matrices), so essential surjectivity
  is surjectivity on cardinalities. It is required only onto the POSITIVE cardinalities, so the
  claim does not depend on whether Stoch contains the empty set: it already fails at sizes 1 and
  2, since `Stoch 1 2` (probability vectors on two points) is infinite while `Stoch 2 1` has one
  element. This implies the version with surjectivity onto all of `ℕ`.
* Not stated: the literature question ("any completeness results floating around"), and readings
  without a dagger (e.g. Stoch as the total morphisms inside a larger dagger category, as in the
  cited paper); these have no single closed yes/no target.
-/
namespace OMA.S_mo_349309

def Stoch (a b : ℕ) := {M : Matrix (Fin b) (Fin a) ℝ // (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1}

theorem main : ∀ (C : Type) (H : C → C → Type) (dag : ∀ {X Y}, H X Y → H Y X),
    (∀ {X Y} (f : H X Y), dag (dag f) = f) →
    ¬ ∃ (obj : C → ℕ), (∀ n, 0 < n → ∃ X, obj X = n) ∧
      Nonempty (∀ X Y, H X Y ≃ Stoch (obj X) (obj Y)) := by sorry
end OMA.S_mo_349309
