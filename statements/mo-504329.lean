import Mathlib

/-! Exactness of Serre section functor.
Source: https://mathoverflow.net/questions/504329

Question (N.B., 2025): Let `𝒜` be an abelian category, `ℬ` a Serre subcategory, and
`Q : 𝒜 → 𝒜/ℬ` the Serre quotient. `ℬ` is localizing if `Q` has a right adjoint
`R : 𝒜/ℬ → 𝒜` (the section functor), which is then left exact. "Are there conditions on
`𝒜` and `ℬ` ensuring that `R` is an exact functor? Is there any result in this direction?"
(Motivation: Krause's perfect ideals, where `𝒜 = Mod-𝒯` is a functor category.)

The only response in the thread (comment by Denis T) gives "an obvious sufficient property":
"If `𝒜` is Grothendieck (which is the case in your example), and `ℬ` has a generator `U`, for
which `Ext²_𝒜(U, -) = 0`, then `𝒜/ℬ` is exactly fully embedded", citing Geigle–Lenzing,
"Perpendicular categories with applications to representations and sheaves",
J. Algebra 144 (1991) 273–343, and Garkusha, "Grothendieck categories", arXiv:math/9909030.

Formalization notes.
* "Are there conditions ...?" has no fixed target (the conclusion itself is such a
  condition), so it cannot be stated as one closed claim. We state the condition given in the
  source thread, which is phrased in terms of `𝒜` and `ℬ` only, as asked.
  It is a sufficient condition, not claimed to be necessary.
* `𝒜` Grothendieck: `IsGrothendieckAbelian.{w} A`.
* `ℬ` Serre subcategory: `B : ObjectProperty A` with `[B.IsSerreClass]`.
* Serre quotient: any additive functor `L : A ⥤ D` to an abelian category that is a
  localization of `A` at `B.isoModSerre` (morphisms whose kernel and cokernel lie in `B`);
  this is Mathlib's description of `𝒜 → 𝒜/ℬ`. `[L.Additive]` ties the additive structure of
  `D` to that of `A`.
* Localizing: `R` is a right adjoint of `L` (`adj : L ⊣ R`); right adjoints are unique up to
  isomorphism, so the choice of `R` does not matter. Then `B` is closed under coproducts
  (since `L` preserves them), so `B` is itself a Grothendieck category.
* `U` is a generator of `ℬ`: `B U`, and every object of `B` is a quotient of a coproduct of
  `w`-small many copies of `U` (equivalent to `U` being a separator of the Grothendieck
  category `ℬ`).
* `Ext²_𝒜(U, -) = 0`: `HasProjectiveDimensionLE U 1`, i.e. `Ext^i_𝒜(U, Y) = 0` for all
  `i ≥ 2` and all `Y`. In a Grothendieck category (enough injectives) this is equivalent to
  `Ext²_𝒜(U, -) = 0` by dimension shifting.
* "`𝒜/ℬ` is exactly fully embedded" = "`R` is exact": `R` sends short exact sequences in `D`
  to short exact sequences in `A` (the same reading as the previous version of this file).
* The previous version of this file stated, for an arbitrary adjunction between abelian
  categories, the criterion "`A` has a projective separator `P` and `Q P` is projective";
  that is (the converse half of) Garkusha, op. cit., Proposition 5.2, a condition on the
  quotient rather than on `𝒜` and `ℬ`.
-/
universe w v u t s
open CategoryTheory Limits
namespace OMA.S_mo_504329

theorem main : ∀ {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
    (B : ObjectProperty A) [B.IsSerreClass]
    {D : Type t} [Category.{s} D] [Abelian D]
    (L : A ⥤ D) [L.Additive] [L.IsLocalization B.isoModSerre]
    (R : D ⥤ A) (adj : L ⊣ R) (U : A), B U → HasProjectiveDimensionLE U 1 →
    (∀ X : A, B X → ∃ (ι : Type w) (π : ∐ (fun _ : ι ↦ U) ⟶ X), Epi π) →
    ∀ (S : ShortComplex D), S.ShortExact →
    letI : R.IsRightAdjoint := ⟨L, ⟨adj⟩⟩
    (S.map R).ShortExact := by sorry

end OMA.S_mo_504329
