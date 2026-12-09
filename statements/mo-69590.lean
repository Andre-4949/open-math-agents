import Mathlib

/-!
# Standard Borel measures are isomorphic mod zero to absolutely continuous measures on [0,1]

Source: https://mathoverflow.net/questions/69590
Credit: @marcusbuffett

## The question

"Let (X,Z,μ) be a standard borel measure, I will like to know if there is an
isomorphism mod zero preserving the measures form ([0,1],B,λ) where λ is absolutely
continuous with respect to the Lebesgue measure in the case where X is uncountable.
Look that when X is countable we can find such an isomorphism into the counting
measure. If you know such result please give me a reference."

(Revision 2; revision 1 asked for λ equal to Lebesgue measure. The post has no answers.)

## Formalization notes

* The post is a reference request for a theorem the asker believes true. Taken literally
  (every measure on an uncountable standard Borel space) it is false for a trivial reason:
  an atom `μ {x} > 0` is sent to an atom of `λ`, which `λ ≪ Lebesgue` forbids. Theo
  Buehler's comments name the missing hypothesis ("you want μ non-atomic in your first
  sentence") and the reference (Kechris, *Classical Descriptive Set Theory*, §17.F), and
  add "your measure (which I assume finite or σ-finite)". The asker accepted both. This
  file states the question with those two hypotheses, which is the theorem the thread is
  about.
* "Non-atomic" is `NullSingletonClass μ` (singletons are null; Mathlib's former
  `NoAtoms`). For a σ-finite measure on a standard Borel space this is the same as
  having no measure-theoretic atoms: a finite atom `A`
  concentrates, via a countable separating family of Borel sets, on a single point of
  positive mass.
* σ-finiteness is needed, not only convenient: if `μ A = ∞` for every uncountable Borel
  set and `μ A = 0` for every countable one, then `μ` has no atoms, but a mod-zero
  isomorphism would send the uncountable, Lebesgue-null Borel sets inside a conull
  subset of [0,1] to countable sets (informal argument, not checked in Lean).
* "Isomorphism mod zero preserving the measures" is `ModZeroIso`: measurable maps
  `f : X → [0,1]` and `g : [0,1] → X` that push `μ` to `λ` and `λ` to `μ` and are
  inverse to each other almost everywhere. On standard Borel spaces this is equivalent
  to a measure-preserving Borel bijection between conull Borel subsets (take
  `X' = {x | g (f x) = x}` and `Y' = {y | f (g y) = y}`).
* `λ` lives on the subtype `Set.Icc 0 1`, and "absolutely continuous with respect to
  the Lebesgue measure" is `λ ≪ (volume : Measure ℝ).comap Subtype.val`. `λ` may be
  infinite: the post only asks for `λ ≪ Lebesgue`, which is what lets a σ-finite
  infinite `μ` be modelled (density `(1 - u)⁻²`).
* `Uncountable X` follows the post's case split ("in the case where X is uncountable").
  It costs nothing: a nonzero atomless measure lives on an uncountable space anyway.

## Status (known, true)

For a probability measure this is the isomorphism theorem for measures, Kechris 17.41
(singletons null ⇒ Borel-isomorphic to Lebesgue measure on [0,1]; checked only
through Elekes, arXiv:1109.5310, whose proof of Lemma 1.1 quotes it). A finite measure of mass `M` is
then modelled by `M • Lebesgue`. An infinite σ-finite measure is first made isomorphic to
Lebesgue measure on a half-line (cut it into countably many pieces of finite measure;
Elekes, Lemma 1.2, runs this argument for Hausdorff measures), and `s ↦ s / (1 + s)` compresses that onto `[0, 1)` with density
`(1 - u)⁻²`. History (from the MO comments): Hausdorff, von Neumann, Rokhlin.

The earlier version of this file stated the atomic counterexample
(`∃ μ` with no absolutely continuous push-forward, witnessed by `Measure.dirac 0`),
which is the observation in Buehler's comment, not the question.
-/

namespace OMA.S_mo_69590

open MeasureTheory

/-- The unit interval `[0,1]`. -/
abbrev I := Set.Icc (0 : ℝ) 1

/-- An isomorphism mod zero between `(X, μ)` and `(Y, ν)`: measurable maps in both
directions that preserve the measures and are inverse to each other almost everywhere. -/
def ModZeroIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Prop :=
  ∃ (f : X → Y) (g : Y → X), MeasurePreserving f μ ν ∧ MeasurePreserving g ν μ ∧
    (∀ᵐ x ∂μ, g (f x) = x) ∧ (∀ᵐ y ∂ν, f (g y) = y)

/-- MO 69590, with the non-atomic and σ-finite hypotheses from the comments: every
σ-finite atomless measure on an uncountable standard Borel space is isomorphic mod zero
to some measure on `[0,1]` that is absolutely continuous with respect to Lebesgue measure. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [Uncountable X]
      (μ : Measure X) [SigmaFinite μ] [NullSingletonClass μ],
      ∃ ν : Measure I, ν ≪ (volume : Measure ℝ).comap Subtype.val ∧ ModZeroIso μ ν := by
  sorry

end OMA.S_mo_69590
