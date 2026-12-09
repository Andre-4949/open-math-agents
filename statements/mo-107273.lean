import Mathlib

/-!
# Two definitions of smoothness?

Source: https://mathoverflow.net/questions/107273
Asker: LMN
Credit: @evnsnclr

The post compares Milne's definition (f locally of finite type, flat, and
`Ω_{X/Y}` locally free "of rank the relative dimension", the Stacks Project
definition) with Hartshorne's definition (III.10) of "smooth of relative
dimension n", which adds condition (*): if `X' ⊂ X` and `Y' ⊂ Y` are irreducible
components with `f(X') ⊂ Y'`, then `dim X' = dim Y' + n`. It asks: "In the
situation of Hartshorne's definition, there is the extra hypothesis (*). Is this
always satisfied, or are there just two definitions?"

Stated here: for a morphism of finite-type schemes over an arbitrary field that
is flat, locally of finite type, has `Ω_{X/Y}` locally free of rank n, and has
relative dimension n in the pointwise sense (every irreducible component of
every fibre has dimension n), condition (*) holds.

Formalization notes.

* Relative dimension is pointwise. In comment 276269 the asker first glossed
  "relative dimension n" as "all the fibers of f (at all points of the target)
  have the same dimension". After D.-C. Cisinski's comment 276311 ("The
  relative dimension of f is a function ... which is locally constant if f is
  smooth in the EGA (or Milne) sense"), the asker wrote in comment 276332:
  "when Milne (and as you say also EGA) says that '...is locally free of rank
  the relative dimension' they mean for the relative dimension to be
  interpreted not as a global property, but as the locally constant function
  (on the domain)". So Milne's rank condition reads
  `rank_x Ω_{X/Y} = dim_x(X_{f(x)})` at every `x : X` (Stacks Tag 02G1 gives
  this for smooth morphisms). With the relative dimension identically n this is
  `Ω_{X/Y}` locally free of rank n together with `dim_x(X_{f(x)}) = n` for all
  x, which is the same as: every nonempty fibre is equidimensional of
  dimension n (Stacks Tag 02NJ, "relative dimension d"; over a field
  `dim_x` is the largest dimension of an irreducible component through x,
  Stacks Tag 0A21). That is hypothesis `hRelDim` below; empty fibres impose
  nothing.
* The previous version of this file used the whole-fibre reading of comment
  276269, `topologicalKrullDim (f.fiber y) = n` for every y. That reading
  is answered "no" by the merged disproof (#224923): `Spec (𝔽₂[x] × 𝔽₂[ε])` over
  `𝔽₂` with n = 1 has a dual-number component of dimension 0 whose
  differentials have rank 1. That morphism is not smooth in Milne's sense,
  and it does not satisfy `hRelDim`: its only fibre has an irreducible
  component of dimension 0.
* Without any fibre-dimension hypothesis the answer is "no" (comment 276309:
  `Spec K → Spec k` for a finite inseparable extension K/k has `Ω` of positive
  rank n and fibre dimension 0). So some fibre-dimension condition is needed,
  and the pointwise one is the one in Milne's definition.
* Ambient conventions are as before. The opening sentence specifies
  finite-type schemes over an arbitrary field k, so both structure morphisms
  are locally of finite type and quasi-compact, and f commutes with them.
  `Ω_{X/Y}` is locally free of rank n when, around every point, compatible
  affine opens give an isomorphism of the Kähler differentials of the section
  rings with n copies of the source section ring. Dimensions are topological
  Krull dimensions of subspaces. `f.fiber y` is the scheme-theoretic fibre;
  it is homeomorphic to `f ⁻¹' {y}` (`Scheme.Hom.fiberHomeo`).
* Status: known. Flatness lifts generalizations (Stacks Tag 03HV), so the
  generic point ξ of X' maps to the generic point η of Y'. Then
  `dim X' = trdeg_k κ(ξ) = trdeg_k κ(η) + trdeg_{κ(η)} κ(ξ)` (Stacks Tag 0A21),
  and `trdeg_{κ(η)} κ(ξ) = dim_ξ(X_η) = n` (Stacks Tag 02FX, since ξ is a
  generic point of `X_η`). The rank hypothesis on `Ω` is not needed for (*).
* Not stated: the converse (Hartshorne's (*) forces every fibre to be
  equidimensional of dimension n, so Definition 2 implies Definition 1),
  which grp sketches in comment 276354 via EGA IV₃ 14.3.10.
-/

namespace OMA.S_mo_107273

open CategoryTheory AlgebraicGeometry

universe u

/-- Zariski local freeness of the relative differential sheaf of rank n. -/
def RelativeDifferentialsLocallyFreeOfRank {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : IsAffineOpen U)
    (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
    Nonempty (CommRingCat.KaehlerDifferential (f.appLE U V e) ≃ₗ[Γ(X, V)]
      (Fin n → Γ(X, V)))

/-- Relative dimension n in the pointwise sense: every irreducible component of
every fibre has dimension n (Stacks Tag 02NJ). -/
def HasRelativeDimension {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ (y : Y), ∀ Z ∈ irreducibleComponents (f.fiber y),
    topologicalKrullDim Z = (n : WithBot ℕ∞)

theorem main :
    ∀ (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType pX] [QuasiCompact pX] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [Flat f] (n : ℕ)
    (hΩ : RelativeDifferentialsLocallyFreeOfRank f n)
    (hRelDim : HasRelativeDimension f n)
    {C : Set X} {D : Set Y} (hC : C ∈ irreducibleComponents X)
    (hD : D ∈ irreducibleComponents Y) (hImage : f '' C ⊆ D),
    topologicalKrullDim C = topologicalKrullDim D + (n : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_107273
