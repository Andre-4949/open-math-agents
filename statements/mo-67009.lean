import Mathlib

/-!
# A condition on `V` for `A = L ⊕ Ann(I)` (group-algebra case)

Source: https://mathoverflow.net/questions/67009
Credit: @pankajarm

Question (sife). Let `H` be a Hopf algebra over a field `k` and `V` a finite-dimensional left
`H`-module. `End_k(V)` is a right `H`-module via `(f · h)(v) = S(h₁) f(h₂ · v)`. Put
`Ann(End_k(V)) = {h ∈ H : f · h = 0 ∀ f}`, `A = H / Ann(End_k(V))`, `I = k · id_V` and
`Ann(I) = {h̄ ∈ A : id_V · h̄ = 0}`. "Is there a sufficient condition of `V` in order to guarantee
that `A` has an ideal `L` such that `A = L ⊕ Ann(I)`?" For `H = kG` the action is
`(f · g)(v) = g⁻¹ f(g · v)`: "Can we answer this question in this case?" In the comments under
Bugs Bunny's answer the author calls "every finite-dimensional `H`-module is semisimple" a trivial
answer and asks again: "If we focus on the representation `V`, what properties does `V` have to
insure that `A` possesses the property mentioned above?"

`main` answers the group-algebra case with a condition on `V` that is both sufficient and
necessary: for every field `k`, every group `G` (no finiteness, no condition on `char k`) and
every finite-dimensional representation `ρ` of `G` on `V`,
  `A` has a two-sided ideal `L` with `A = L ⊕ Ann(I)`
iff
  the `G`-module `End_k(V)` (conjugation action) is the direct sum of its invariants
  `End_k(V)^G = End_{kG}(V)` and a `G`-stable subspace `N` that has no trivial composition
  factor, i.e. no `G`-stable `W ≤ N` and `x ∈ N \ W` with `g · x - x ∈ W` for all `g`.
A disproof would be a `k, G, V` where one side holds and the other fails.

Formalization notes:
* Only the group-algebra case is stated (the post's explicit second question). The general Hopf
  version needs Sweedler notation for the action; the same condition (with `End_k(V)^H` the
  elements `f` with `f · h = ε(h) f`) is the natural companion under a new id.
* The post asks for "a sufficient condition", which has no fixed target: any property implying
  the conclusion is one, including the conclusion itself. `main` picks the sharpest such
  condition (also necessary) and phrases it only through the `G`-module `End_k(V) ≅ V ⊗ V*`,
  without mentioning `A`, `L` or annihilators, so that it is a condition on `V` in the sense the
  author asks for. Weaker sufficient conditions (e.g. `End_k(V)` completely reducible, or
  `char k ∤ |G|` for finite `G`, the case stated by the previous version of this file) follow.
* `kG` is `MonoidAlgebra k G`; the right `kG`-action on `End_k(V)` is the algebra map
  `endActionAlgHom ρ : kG →ₐ (End_k(End_k V))ᵐᵒᵖ` determined by
  `g ↦ (f ↦ ρ(g⁻¹) ∘ f ∘ ρ(g))`. `Ann(End_k(V))` is its two-sided kernel `annEnd ρ`, `A` is the
  quotient ring `QuotAlg ρ`, and `Ann(I)` is the two-sided ideal `annI ρ` of classes sending
  `id_V` to `0`. "`A = L ⊕ Ann(I)` with `L` an ideal" is read as `L` a two-sided ideal with
  `IsCompl L (annI ρ)` in the lattice of two-sided ideals (`L ∩ Ann(I) = 0`, `L + Ann(I) = A`).
  `A = L ⊕ Ann(I)` as vector spaces with `L` only a one-sided ideal is a weaker reading; for
  two-sided `L` the two readings of `⊕` (as ideals or as spaces) agree.
* The condition: `IsStable ρ W` says `W ≤ End_k(V)` is closed under `f ↦ f · g`;
  `invariants ρ` is `{f | ∀ g, f · g = f}`; `NoTrivialSubquotient ρ N` says every quotient
  `N / W` by a `G`-stable `W ≤ N` has no nonzero invariant vector. For finite-dimensional `N` the
  latter is the same as "the trivial module is not a composition factor of `N`" (Jordan–Hölder).
-/

namespace OMA.S_mo_67009

def conjLinearMap {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) : Module.End k (Module.End k V) where
  toFun f := (ρ g⁻¹).comp (f.comp (ρ g))
  map_add' f₁ f₂ := by ext v; simp
  map_smul' c f := by ext v; simp

def conjMonoidHom {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : G →* (Module.End k (Module.End k V))ᵐᵒᵖ where
  toFun g := MulOpposite.op (conjLinearMap ρ g)
  map_one' := by
    apply MulOpposite.unop_injective
    ext f v
    simp [conjLinearMap]
  map_mul' g₁ g₂ := by
    apply MulOpposite.unop_injective
    ext f v
    simp [conjLinearMap, mul_inv_rev]

noncomputable def endActionAlgHom {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    MonoidAlgebra k G →ₐ[k] (Module.End k (Module.End k V))ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ G (conjMonoidHom ρ)

noncomputable def annEnd {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : TwoSidedIdeal (MonoidAlgebra k G) :=
  TwoSidedIdeal.ker (endActionAlgHom ρ).toRingHom

abbrev QuotAlg {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :=
  (annEnd ρ).ringCon.Quotient

noncomputable def annI {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : TwoSidedIdeal (QuotAlg ρ) :=
  have hε : ∀ h : MonoidAlgebra k G,
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id =
        (MonoidAlgebra.lift k k G (1 : G →* k) h) • LinearMap.id := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
    | single g c =>
      simp only [endActionAlgHom, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
        OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
        LinearMap.smul_apply, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp [conjLinearMap]
  have hlift : ∀ h₁ h₂ : MonoidAlgebra k G,
      (annEnd ρ).ringCon.mk' h₁ = (annEnd ρ).ringCon.mk' h₂ →
      endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
    intro h₁ h₂ hh
    have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
    have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
    rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
    exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
  TwoSidedIdeal.mk'
    {x : QuotAlg ρ | ∀ h : MonoidAlgebra k G, (annEnd ρ).ringCon.mk' h = x →
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = 0}
    (by
      intro h hh
      have heq := hlift h 0 (by simpa [map_zero] using hh)
      simp [heq])
    (by
      intro x y hx hy h hh
      obtain ⟨h₁, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      obtain ⟨h₂, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
      have heq := hlift h (h₁ + h₂) (by simpa [map_add] using hh)
      rw [heq, map_add, MulOpposite.unop_add, LinearMap.add_apply, hx h₁ rfl, hy h₂ rfl, add_zero])
    (by
      intro x hx h hh
      obtain ⟨h₁, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      have heq := hlift h (-h₁) (by simpa [map_neg] using hh)
      rw [heq, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply, hx h₁ rfl, neg_zero])
    (by
      intro x y hy h hh
      obtain ⟨h₁, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      obtain ⟨h₂, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
      have heq := hlift h (h₁ * h₂) (by simpa [map_mul] using hh)
      rw [heq, map_mul, MulOpposite.unop_mul, Module.End.mul_apply, hε h₁, map_smul, hy h₂ rfl,
        smul_zero])
    (by
      intro x y hx h hh
      obtain ⟨h₁, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
      obtain ⟨h₂, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
      have heq := hlift h (h₁ * h₂) (by simpa [map_mul] using hh)
      rw [heq, map_mul, MulOpposite.unop_mul, Module.End.mul_apply, hx h₁ rfl, map_zero])

/-- `W ≤ End_k(V)` is stable under the right conjugation action of `G`. -/
def IsStable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (W : Submodule k (Module.End k V)) : Prop :=
  ∀ (g : G) (f : Module.End k V), f ∈ W → conjLinearMap ρ g f ∈ W

/-- The invariants `End_k(V)^G = {f | f · g = f ∀ g}` (the `G`-equivariant endomorphisms). -/
def invariants {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Submodule k (Module.End k V) :=
  ⨅ g : G, LinearMap.ker (conjLinearMap ρ g - 1)

/-- No quotient `N / W` of `N` by a `G`-stable subspace `W ≤ N` has a nonzero invariant vector;
equivalently, the trivial module is not a composition factor of `N`. -/
def NoTrivialSubquotient {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (N : Submodule k (Module.End k V)) : Prop :=
  ∀ W : Submodule k (Module.End k V), IsStable ρ W → W ≤ N →
    ∀ x ∈ N, (∀ g : G, conjLinearMap ρ g x - x ∈ W) → x ∈ W

theorem main :
    ∀ (k G V : Type) [Field k] [Group G]
      [AddCommGroup V] [Module k V] [Module.Finite k V]
      (ρ : Representation k G V),
      (∃ L : TwoSidedIdeal (QuotAlg ρ), IsCompl L (annI ρ)) ↔
        ∃ N : Submodule k (Module.End k V),
          IsStable ρ N ∧ IsCompl (invariants ρ) N ∧ NoTrivialSubquotient ρ N := by
  sorry

end OMA.S_mo_67009
