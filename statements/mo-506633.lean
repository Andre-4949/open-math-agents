import Mathlib

/-!
# MathOverflow 506633

Source: https://mathoverflow.net/questions/506633

Question (verbatim, revision 3): "Let `A` be a finite dimensional `K`-algebra
for `K` a field with Cartan matrix `C`. Assume that `A` has a simple preserving
duality and is of finite global dimension. Then `C` is an invertible symmetric
matrix. Question: Is `C` positive definite? This is true under the additional
assumption that `A` is quasi-hereditary."

Formalization notes.

* Cartan matrix. `C i j = [P i : S j]`, the multiplicity of the simple `S j` as
  a composition factor of the indecomposable projective `P i` (the projective
  cover of `S i`). In general `dim_K Hom(P j, M) = [M : S j] * dim_K End(S j)`,
  so over a splitting field (`End(S j) = K` for every `j`) the matrix is
  `C i j = dim_K Hom(P j, P i)`, which is what `cartanMatrix` records. It does
  not depend on whether `A` is basic: `P i` is the projective cover of `S i`,
  not a summand of `A` with multiplicity.
* Splitting field. The post's own claim "then `C` is ... symmetric" uses that
  the duality fixes every simple: `D (P i)` is the injective hull `I i`, so
  `[P i : S j] = [I i : S j]`, and `[I i : S j] = dim Hom(P j, I i) / dim End(S j)
  = [P j : S i] * dim End(S i) / dim End(S j)`. So the identity is only
  `C i j * d j = C j i * d i` with `d i = dim_K End(S i)`, and `C` is symmetric
  when all `d i` agree, in particular over a splitting field; over other
  fields only the matrix `(dim_K Hom(P j, P i))` is symmetric in general. The
  post works where `C` is symmetric, and Mathlib's
  `Matrix.PosDef` includes symmetry, so we assume `K` is a splitting field for
  `A` (`finrank K End(S i) = 1`; automatic when `K` is algebraically closed).
  This is the weaker-claim direction: a counterexample over an algebraically
  closed field still refutes `main`.
* Duality. A "simple preserving duality" is a `K`-linear contravariant
  equivalence `D` of the category of finite-dimensional `A`-modules with
  `D S ≅ S` for every simple `S` (for example `Hom_K(-, K)` twisted by an
  anti-automorphism of `A` that fixes the simples). It is defined on
  finite-dimensional modules only: a contravariant self-equivalence of the
  category of ALL `A`-modules does not exist for `A ≠ 0` (it would turn the
  coproduct of countably many copies of a simple module into a product, and
  the two Hom sets out of / into the simple have different cardinalities).
* Finite global dimension: a uniform bound on the projective dimension of the
  finite-dimensional modules (projective dimension computed in `ModuleCat A`;
  for a finite-dimensional algebra this agrees with the dimension in the
  category of finitely generated modules).
* The family `S` is a complete irredundant list of simples, and `π i : P i ⟶ S i`
  are projective covers (projective, essential epimorphism).

History: an earlier version used `C i j = dim_K Hom(P i, S j)`, which is
`δ i j * dim_K End(S i)` (a diagonal matrix), and a duality on all modules,
which cannot exist for `A ≠ 0`; both made the question trivial.

Status: open as far as we know (no answer on MathOverflow; the post records the
quasi-hereditary case, where `C = Δᵀ Δ` by BGG reciprocity).
-/

open CategoryTheory ModuleCat Matrix Module

namespace OMA.S_mo_506633

variable {A : Type} [Ring A]

/-- An epimorphism is essential when a morphism is an epimorphism as soon as
its composite with it is an epimorphism. -/
def IsEssentialEpi {X Y : ModuleCat.{0} A} (f : X ⟶ Y) : Prop :=
  Epi f ∧ ∀ {Z : ModuleCat.{0} A} (g : Z ⟶ X), Epi (g ≫ f) → Epi g

/-- A projective cover of a module is a projective module equipped with an
essential epimorphism onto it. -/
def IsProjectiveCover {P S : ModuleCat.{0} A} (π : P ⟶ S) : Prop :=
  Projective P ∧ IsEssentialEpi π

/-- The category of finite-dimensional left `A`-modules. -/
abbrev FDMod (K A : Type) [Field K] [Ring A] [Algebra K A] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} A => Module.Finite K M)

/-- A simple-preserving duality: a `K`-linear contravariant self-equivalence of
the category of finite-dimensional modules that fixes every simple module up to
isomorphism. -/
structure SimplePreservingDuality (K A : Type) [Field K] [Ring A] [Algebra K A] where
  D : FDMod K A ⥤ (FDMod K A)ᵒᵖ
  is_equivalence : D.IsEquivalence
  linear : ∀ {X Y : FDMod K A} (c : K) (f : X ⟶ Y),
    (D.map (c • f)).unop = c • (D.map f).unop
  fixes_simple : ∀ X : FDMod K A, Simple X.obj → Nonempty ((D.obj X).unop.obj ≅ X.obj)

/-- Finite global dimension: a uniform bound on the projective dimension of
every finite-dimensional left module. -/
def HasFiniteGlobalDimension (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ n : ℕ, ∀ (M : ModuleCat.{0} A), Module.Finite K M → HasProjectiveDimensionLE M n

/-- The Cartan matrix relative to a complete family of simples and chosen
projective covers: `C i j = dim_K Hom(P j, P i)`, which is the composition
multiplicity `[P i : S j]` when `End(S j) = K`. -/
noncomputable def cartanMatrix {K A ι : Type} [Field K] [Ring A] [Algebra K A]
    [Fintype ι] [DecidableEq ι]
    (P : ι → ModuleCat.{0} A) : Matrix ι ι ℝ :=
  fun i j => (finrank K (P j ⟶ P i) : ℝ)

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      HasFiniteGlobalDimension K A →
      Nonempty (SimplePreservingDuality K A) →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (S P : ι → ModuleCat.{0} A) (π : ∀ i, P i ⟶ S i),
        (∀ i, Simple (S i)) →
        (Pairwise fun i j => IsEmpty (S i ≅ S j)) →
        (∀ (M : ModuleCat.{0} A), Simple M → ∃ i, Nonempty (M ≅ S i)) →
        (∀ i, IsProjectiveCover (π i)) →
        (∀ i, finrank K (S i ⟶ S i) = 1) →
        (cartanMatrix (K := K) P).PosDef := by
  sorry

end OMA.S_mo_506633
