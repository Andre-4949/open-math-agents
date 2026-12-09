import Mathlib
/-!
# MathOverflow 280366: Explicit symbolic codings

Source: https://mathoverflow.net/questions/280366

The post (Nikita Sidorov, revision 4, the current one) asks:

> The short version of my question is that I need examples of explicit continuous symbolic codings
> of invertible dynamical systems.
>
> Here's a longer version. Suppose `(Ω, μ, T)` is an invertible ergodic dynamical system with a
> probability measure `μ`. Is there a two-sided subshift on a finite alphabet `(X, ν, σ)` and a
> continuous, surjective, finite-to-one map `φ : X → Ω` such that `φσ = Tφ` and `φ(ν) = μ`?

It then recalls the Pisot toral automorphisms (K. Schmidt, Monatsh. Math. 129 (2000) 37–61, with
the two-sided beta-shift and its Parry measure), the baker's map, and (UPDATE) all hyperbolic toral
automorphisms (S. Le Borgne, Bol. Soc. Bras. Mat. 30 (1999) 61–93), and ends with "More examples?".

Stated: the "longer version" as a universal yes/no claim, for compact metrizable `Ω`, a
homeomorphism `T`, and an ergodic Borel probability measure `μ`: every such system has a coding.
Not stated: "More examples?" (a request for examples, with no yes/no target).

Formalization notes:
* Compactness and metrizability of `Ω`, and `T` a homeomorphism. The post does not list them, but
  "continuous" needs a topology on `Ω`, and the post's main examples (Schmidt, Le Borgne) are
  automorphisms of tori, i.e. homeomorphisms of compact metric spaces. They also cost nothing: a
  two-sided subshift `X` is a compact metrizable space, so a continuous surjection `φ : X → Ω` onto a
  Hausdorff space forces `Ω` to be compact metrizable and `φ` to be a quotient map, and then
  `T ∘ φ = φ ∘ σ` forces `T` to be continuous (and likewise `T⁻¹`). So the extra hypotheses only
  remove systems for which the claim fails for these trivial reasons; the claim below is the
  weakest natural reading. (The earlier version of this file quantified over all topological
  spaces and measurable bijections; it was refuted with the identity on the discrete space `ℕ`,
  which is not compact.)
* Measure-theoretic invertibility is part of `T` being a homeomorphism (Borel-measurable inverse).
  Ergodicity is Mathlib's `Ergodic` (measure-preserving, and every invariant measurable set is null
  or conull). The post does not ask for `μ` to have full support or no atoms, so neither is assumed.
* A two-sided subshift on the alphabet `Fin k` is a closed set `X ⊆ (ℤ → Fin k)` (product
  topology) with `σ X = X`, where `σ` is the left shift `(σ x) i = x (i + 1)`; `subShift` is `σ`
  restricted to `X`. `ν` is a `σ`-invariant probability measure on `X` (Borel, as the subtype of
  the countable product), and `φ(ν) = μ` is the push-forward `ν.map φ = μ`.
* "Finite-to-one" is that every fibre `φ ⁻¹' {y}` is finite.
* `φσ = Tφ` is required at every point, as in the codings of Schmidt and Le Borgne. The post's
  "trivial example" (the baker's map, which is not continuous on the square, and the full dyadic
  shift) satisfies it only off a null set, so the post is loose here; an "almost everywhere" reading
  is not stated.

Status (known, false): the post asks for examples because the answer to the general question is
"no", even for compact `Ω`. If such a coding exists, every fixed point `y` of `T` has a finite
`σ`-invariant fibre, so it is the image of a `σ`-periodic sequence, and a subshift has only
countably many periodic points; hence `T` has only countably many fixed points. The identity of
`[0, 1]` with a Dirac measure is a degenerate counterexample; a non-degenerate one is the shift on
`[0, 1] ^ ℤ` with the product of Lebesgue measures (mixing, full support, no atoms), whose constant
sequences are uncountably many fixed points. Another obstruction is entropy: `φ` makes `(Ω, μ, T)`
a factor of `(X, ν, σ)`, so `h_μ(T) ≤ h_ν(σ) ≤ log k`, which rules out every ergodic system of
infinite entropy.
-/
namespace OMA.S_mo_280366
open MeasureTheory

/-- The left shift on two-sided sequences. -/
def shift {k : ℕ} (x : ℤ → Fin k) (i : ℤ) := x (i+1)

/-- The shift restricted to a shift-invariant set `X`. -/
def subShift {k : ℕ} {X : Set (ℤ → Fin k)} (h : ∀ x, shift x ∈ X ↔ x ∈ X) (x : X) : X :=
  ⟨shift x.val, (h _).2 x.property⟩

/-- Every invertible ergodic system on a compact metrizable space (a homeomorphism with an ergodic
Borel probability measure) has a continuous, surjective, finite-to-one, equivariant,
measure-carrying coding by a two-sided subshift on a finite alphabet. -/
theorem main : ∀ (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace.MetrizableSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ₜ Ω), Ergodic T μ →
    ∃ (k : ℕ) (X : Set (ℤ → Fin k)), IsClosed X ∧
    ∃ (h : ∀ x, shift x ∈ X ↔ x ∈ X) (ν : Measure X) (φ : X → Ω),
    IsProbabilityMeasure ν ∧ MeasurePreserving (subShift h) ν ν ∧ Continuous φ ∧
    Function.Surjective φ ∧ (∀ y, (φ ⁻¹' {y}).Finite) ∧
    (∀ x, φ (subShift h x) = T (φ x)) ∧ ν.map φ = μ := by sorry
end OMA.S_mo_280366
