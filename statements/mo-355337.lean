import Mathlib

/-!
# MathOverflow 355337

Source: https://mathoverflow.net/questions/355337
("Is having no rational point always witnessed over a place?",
Fabian Meumertzheim, 2020; one revision, no answers.)

Let `K` be a finitely generated extension of `ℚ` of transcendence degree
at least 1. If a projective variety `Y` over `ℚ` has no `K`-point, must
there exist a place of `K/ℚ` whose residue field `L` has strictly smaller
transcendence degree over `ℚ` and such that `Y` also has no `L`-point?

Formalization notes.
* "Projective variety `Y/ℚ`" is encoded as a closed subscheme of
  projective `n`-space `ℙⁿ_ℚ = Proj ℚ[X₀, …, Xₙ]` for some `n`, with the
  structure morphism to `Spec ℚ` induced by the embedding. This forces `Y`
  to be of finite type (and proper) over `ℚ`. An earlier version allowed a
  closed subscheme of `Proj 𝒜` for an arbitrary graded ring `𝒜` with
  `𝒜₀ ≅ ℚ`; that admits schemes of infinite type, such as the
  non-quasi-compact disjoint union of `Spec E` over infinitely many number
  fields `E` that the first accepted disproof used, which is not a variety.
* Reducedness does not matter, because a morphism from the spectrum of a
  field factors through the reduced subscheme. Irreducibility is not
  imposed: the asker's related math.SE question 3550280 is about finite
  unions of subvarieties, and a "yes" for all closed subschemes covers
  every narrower convention for "variety". A maintainer who prefers the
  integral (or geometrically integral) reading can add `IsIntegral Y`.
* A finitely generated field extension of `ℚ` is
  `Algebra.EssFiniteType ℚ K`. A place is encoded as in the source by its
  valuation ring `V ⊇ ℚ` and a surjective `ℚ`-algebra map `V → L`
  sending inverses of non-members of `V` to `0` (`PlaceOverQ`).
* `F`-points are `ℚ`-morphisms `Spec F ⟶ Y` (`HasPointOver`).
-/
open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_355337

/-- A valuation subring of `K` containing the image of `ℚ`. This is a
valuation ring of the extension `K / ℚ` in the sense of the source. -/
def ContainsRationals {K : Type} [Field K] [Algebra ℚ K] (V : ValuationSubring K) : Prop :=
  ∀ r : ℚ, algebraMap ℚ K r ∈ V

/-- A place of `K / ℚ` with residue field `L`, following the source:
a `ℚ`-algebra homomorphism from a valuation ring of `K / ℚ` to a field
`L` that vanishes on inverses of elements outside the valuation ring,
and is surjective so that `L` is exactly the residue field. -/
structure PlaceOverQ (K L : Type) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] where
  V : ValuationSubring K
  contains_rationals : ContainsRationals V
  toRingHom : V →+* L
  compatible :
    ∀ r : ℚ, toRingHom ⟨algebraMap ℚ K r, contains_rationals r⟩ = algebraMap ℚ L r
  map_inv_zero :
    ∀ x : K, ∀ hx : x ∉ V,
      toRingHom ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hx⟩ = 0
  surjective : Function.Surjective toRingHom

/-- An `F`-point of a scheme `Y` over `Spec ℚ`. -/
def HasPointOver {Y : Scheme} (w : Y ⟶ Spec (.of ℚ)) (F : Type) [Field F] [Algebra ℚ F] : Prop :=
  ∃ f : Spec (.of F) ⟶ Y,
    f ≫ w = Spec.map (CommRingCat.ofHom (algebraMap ℚ F))

noncomputable instance gradedPoly (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space over `ℚ`, as `Proj ℚ[X₀, …, Xₙ]`. -/
noncomputable abbrev Pn (n : ℕ) : Scheme := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ)

/-- The structure morphism `ℙⁿ_ℚ ⟶ Spec ℚ`. -/
noncomputable def PnToQ (n : ℕ) : Pn n ⟶ Spec (.of ℚ) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℚ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ 0)))

/-- A projective scheme over `ℚ`: a closed subscheme of some `ℙⁿ_ℚ`,
with structure morphism induced by the embedding. Such a scheme is of
finite type over `ℚ`. -/
def IsProjectiveOverQ {Y : Scheme} (w : Y ⟶ Spec (.of ℚ)) : Prop :=
  ∃ (n : ℕ) (i : Y ⟶ Pn n), IsClosedImmersion i ∧ i ≫ PnToQ n = w

theorem main :
    ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra.EssFiniteType ℚ K],
      1 ≤ Algebra.trdeg ℚ K →
      ∀ (Y : Scheme) (w : Y ⟶ Spec (.of ℚ)),
        IsProjectiveOverQ w →
        ¬ HasPointOver w K →
        ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L),
          Nonempty (PlaceOverQ K L) ∧
            Algebra.trdeg ℚ L < Algebra.trdeg ℚ K ∧
            ¬ HasPointOver w L := by
  sorry

end OMA.S_mo_355337
