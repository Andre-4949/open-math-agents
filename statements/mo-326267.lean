import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Tensor product of compact operators on Banach modules
Source: https://mathoverflow.net/questions/326267

The question (Benedikt Hunger, 2019; revision 2 added "G A-linear"): let A and B be
Banach algebras, E a right Banach A-module, F a right Banach B-module, and
π : A → L_B(F) a Banach algebra morphism, so that the completed balanced tensor product
E ⊗_A F is a right Banach B-module. "Is the tensor product of two compact operators
again compact?" Precisely: if F ∈ K_A(E) and G ∈ K_B(F) is both A- and B-linear, is
F ⊗_A G ∈ K_B(E ⊗_A F)? In the comments the asker defines: an operator in L_A(E, F) is
"rank one" if it is the composition of an operator in L_A(E, A) and an operator in
L_A(A, F); finite rank operators are their linear span, and compact operators are the
closure of the finite rank operators. E ⊗_A F is the completion of the algebraic balanced
tensor product for the projective seminorm inf Σ ‖e_i‖ ‖f_i‖.

Formalization notes.
* Units. The post does not say "unital", but its definitions of Banach module, rank one
  and compact operator are those of V. Lafforgue, "Banach KK-theory and the Baum-Connes
  conjecture" (arXiv:math/0304342, §1.1, pp. 796-797), which a commenter linked and the
  asker used. That subsection works with a unital Banach algebra A, and a right Banach
  A-module there is a Banach space with a right action such that 1 ∈ A acts by the
  identity and ‖x a‖ ≤ ‖x‖ ‖a‖; morphisms of Banach algebras satisfy ‖φ a‖ ≤ ‖a‖.
  Lafforgue notes that the definitions must be modified for non-unital algebras. Without
  units the literal statement fails for a degenerate reason: if A has zero multiplication
  and acts by zero on E, every bounded operator on E is A-linear and "rank one", and
  A = ℂ with zero product, E = ℂ, B = F = ℂ[ε] gives a counterexample (the accepted
  disproof of the earlier version). We therefore require units for A and B, unital
  contractive actions on E and F, and a contractive π. These hypotheses only weaken the
  claim, and we do not require π to be unital.
* Encoding. Algebras, modules and the action of π are bounded bilinear maps; for a
  multiplication `r`, `r b a` is the product a b, and `RightActionLaw` is associativity.
  The completed balanced projective tensor product is given by its universal property
  (`IsBalancedProjectiveTensor`), and the right B-action `p` on it is determined by
  `p b (x ⊗ y) = x ⊗ (y b)`. The tensor product of the two operators is any bounded `U`
  with `U (x ⊗ y) = T x ⊗ S y`; it is unique by the universal property.
* Status. With a unit in A the answer is yes, by a short argument: for a rank-one
  T = β ∘ α (α ∈ L_A(E, A), β ∈ L_A(A, E)) one has
  T ⊗ S = (y ↦ β(1) ⊗ y) ∘ S ∘ (x ⊗ y ↦ π(α x) y), a composite of S with B-linear maps,
  and K_B is a two-sided ideal; the general case follows by linearity and continuity in
  T. So this statement is expected to be provable; it is the question in the setting its
  definitions come from, not an open problem.
-/

namespace OMA.S_mo_326267

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- The scalar is placed first in the bilinear map for a right action. -/
def Intertwines {R E F : Type u}
    [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : R →L[𝕜] E →L[𝕜] E) (f : R →L[𝕜] F →L[𝕜] F)
    (T : E →L[𝕜] F) : Prop :=
  ∀ a x, T (e a x) = f a (T x)

/-- Associativity for a right action, in particular for right multiplication on an algebra. -/
def RightActionLaw {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) : Prop :=
  ∀ a b x, e b (e a x) = e (r b a) x

/-- `one` is a two-sided unit for the multiplication `r` (recall `r b a` is the product a b). -/
def IsUnitFor {R : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    (r : R →L[𝕜] R →L[𝕜] R) (one : R) : Prop :=
  ∀ a, r a one = a ∧ r one a = a

/-- Bounded maps that factor through the right regular module, using module maps. -/
def rankOne {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) : Set (E →L[𝕜] E) :=
  {T | ∃ (p : E →L[𝕜] R) (q : R →L[𝕜] E),
    Intertwines e r p ∧ Intertwines r e q ∧ T = q.comp p}

/-- Compactness in the question is the operator-norm closure of the finite-rank module maps. -/
def compactOperators {R E : Type u} [NormedAddCommGroup R] [NormedSpace 𝕜 R]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (r : R →L[𝕜] R →L[𝕜] R) (e : R →L[𝕜] E →L[𝕜] E) :
    Submodule 𝕜 (E →L[𝕜] E) :=
  (Submodule.span 𝕜 (rankOne r e)).topologicalClosure

/-- The universal property of the completed balanced projective tensor product. -/
def IsBalancedProjectiveTensor {A E F P : Type u}
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (e : A →L[𝕜] E →L[𝕜] E) (l : A →L[𝕜] F →L[𝕜] F)
    (τ : E →L[𝕜] F →L[𝕜] P) : Prop :=
  ‖τ‖ ≤ 1 ∧ (∀ a x y, τ (e a x) y = τ x (l a y)) ∧
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (b : E →L[𝕜] F →L[𝕜] W),
    (∀ a x y, b (e a x) y = b x (l a y)) →
    ∃ g : P →L[𝕜] W, (∀ x y, g (τ x y) = b x y) ∧ ‖g‖ ≤ ‖b‖ ∧
      ∀ g' : P →L[𝕜] W, (∀ x y, g' (τ x y) = b x y) → g' = g

/-- Compact module maps induce a compact operator on the completed balanced projective tensor
product. The algebras are unital, the actions on `E` and `F` are unital and contractive, and
`l` (the morphism π) is contractive. The second map is linear for both algebra actions. -/
theorem main :
    ∀ (k : Type) [NontriviallyNormedField k] (A B E F P : Type)
      [NormedAddCommGroup A] [NormedSpace k A] [CompleteSpace A]
      [NormedAddCommGroup B] [NormedSpace k B] [CompleteSpace B]
      [NormedAddCommGroup E] [NormedSpace k E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace k F] [CompleteSpace F]
      [NormedAddCommGroup P] [NormedSpace k P] [CompleteSpace P]
      (rA : A →L[k] A →L[k] A) (rB : B →L[k] B →L[k] B)
      (e : A →L[k] E →L[k] E) (l : A →L[k] F →L[k] F)
      (f : B →L[k] F →L[k] F) (p : B →L[k] P →L[k] P)
      (τ : E →L[k] F →L[k] P) (oneA : A) (oneB : B),
      ‖rA‖ ≤ 1 → ‖rB‖ ≤ 1 →
      IsUnitFor rA oneA → IsUnitFor rB oneB →
      RightActionLaw rA rA → RightActionLaw rB rB →
      RightActionLaw rA e → RightActionLaw rB f → RightActionLaw rB p →
      (∀ x, e oneA x = x) → (∀ y, f oneB y = y) →
      ‖e‖ ≤ 1 → ‖f‖ ≤ 1 → ‖l‖ ≤ 1 →
      IsBalancedProjectiveTensor e l τ →
      (∀ a a' y, l (rA a a') y = l a' (l a y)) →
      (∀ a b y, l a (f b y) = f b (l a y)) →
      (∀ b x y, p b (τ x y) = τ x (f b y)) →
      ∀ (T : E →L[k] E) (S : F →L[k] F),
        T ∈ compactOperators rA e → S ∈ compactOperators rB f →
        Intertwines l l S →
        ∃ U : P →L[k] P, U ∈ compactOperators rB p ∧
          ∀ x y, U (τ x y) = τ (T x) (S y) := by sorry

end OMA.S_mo_326267
