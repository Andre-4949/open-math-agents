import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Cartan determinant of the stable category
Source: https://mathoverflow.net/questions/334752
Credit: @titxue

The question (René Marczinzik, 2019; unchanged in substance by later edits): let A be a
finite dimensional algebra with finitely many indecomposable non-projective modules
M_1, ..., M_n, let a_{i,j} := dim(stable Hom_A(M_j, M_i)) and M_A the n × n matrix with
entries a_{i,j}. "This should be the Cartan matrix of the stable Auslander algebra of A."
Question 1: is det M_A ≥ 0 always? Question 2: does the stable Auslander algebra have finite
global dimension if and only if det M_A = 1? `main` is the conjunction of the two questions.

The matrix uses the ground-field dimensions of stable morphism spaces, as in the
question. We list all isomorphism classes of finite indecomposable nonprojective
left modules once. Maps through finite projectives are the linear span of composites
through one regular module: a finite projective is a summand of a finite free module.
The stable Auslander algebra is the stable endomorphism ring of the direct sum.
Taking the opposite ring gives the same finiteness condition on global dimension
for a finite-dimensional algebra.

Formalization notes.
* Ground field. The post does not name the field, but it identifies the matrix of
  ground-field dimensions with the Cartan matrix of the stable Auslander algebra Γ and
  calls Question 1 a case of the Cartan determinant conjecture. Γ is basic with one
  primitive idempotent for each M_i, and dim_K e_i Γ e_j equals the Cartan entry
  [Γ e_j : S_i] times dim_K End(S_i). So the identification holds exactly when every
  End(S_i) is K, which an algebraically closed K guarantees. Over a non-split field the
  dimension matrix is diag(dim_K End(S_i)) times the Cartan matrix: the sign of the
  determinant (Question 1) is unchanged, but "det = 1" (Question 2) is not. For example,
  over ℝ the complex dual numbers have one indecomposable nonprojective module ℂ, whose
  stable endomorphism ring is the field ℂ (global dimension 0) with real dimension 2.
  We therefore require `[IsAlgClosed K]`. This is the weakest-claim reading: any
  refutation of `main` also refutes the question under a split-field or Cartan-matrix
  reading.
* `main` conjoins Questions 1 and 2, so a refutation of either one refutes `main`.
-/

namespace OMA.S_mo_334752

open CategoryTheory
open scoped ModuleCat.Algebra

def reps {A : Type} [Ring A] {n : ℕ} (M : Fin n → ModuleCat.{0} A) : Prop :=
  (∀ i, Module.Finite A (M i) ∧ Indecomposable (M i) ∧ ¬ Projective (M i)) ∧
  (∀ i j, Nonempty (M i ≅ M j) → i = j) ∧
  ∀ X : ModuleCat.{0} A, Module.Finite A X → Indecomposable X → ¬ Projective X →
    ∃ i, Nonempty (X ≅ M i)

def throughRegular (K A : Type) [Field K] [Ring A] [Algebra K A]
    (X Y : ModuleCat.{0} A) : Submodule K (X →ₗ[A] Y) :=
  Submodule.span K {f | ∃ (u : X →ₗ[A] A) (v : A →ₗ[A] Y), f = v.comp u}

noncomputable def stableCartan (K A : Type) [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (M : Fin n → ModuleCat.{0} A) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Module.finrank K ((M j →ₗ[A] M i) ⧸ throughRegular K A (M j) (M i)) : ℤ)

abbrev total {A : Type} [Ring A] {n : ℕ} (M : Fin n → ModuleCat.{0} A) :
    ModuleCat.{0} A := ModuleCat.of A ((i : Fin n) → M i)

abbrev stableEnd (K A : Type) [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (M : Fin n → ModuleCat.{0} A) :=
  RingQuot (fun f g : Module.End A (total M) =>
    f - g ∈ throughRegular K A (total M) (total M))

def finiteGlobalDimension (R : Type) [Ring R] : Prop :=
  ∃ d : ℕ, ∀ X : ModuleCat.{0} R, HasProjectiveDimensionLE X d

theorem main : ∀ (K A : Type) [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [Module.Finite K A] (n : ℕ) (M : Fin n → ModuleCat.{0} A), reps M →
    0 ≤ (stableCartan K A M).det ∧
      (finiteGlobalDimension (stableEnd K A M) ↔ (stableCartan K A M).det = 1) := by
  sorry

end OMA.S_mo_334752
