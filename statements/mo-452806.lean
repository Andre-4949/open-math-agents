import Mathlib

/-!
# K⟨x, y⟩ / ⟨x², xy + y²⟩ is a 6-dimensional algebra with an admissible ideal

Source: https://mathoverflow.net/questions/452806, question body (one revision, no answers, no
comments). The asker's Question 1 is "For which non-commutative polynomials f in two variables is
the K-algebra A_f = K⟨x, y⟩ / ⟨x², f⟩ finite dimensional and the ideal I_f = ⟨x², f⟩ admissible?"
(admissible: J^n ⊆ I_f ⊆ J² for some n ≥ 2, where J = ⟨x, y⟩). The asker does not give a
classification; the body gives, as an example, that f = xy + y² works and gives a 6-dimensional
algebra. Only that example is stated here, for every field K. It is the asker's worked example,
not the question: this id does not formalize Question 1.

Conventions: K⟨x, y⟩ is FreeAlgebra K (Fin 2) with x = ι 0 and y = ι 1; A_f is the quotient
RingQuot by the relation identifying x² and xy + y² with 0 (the quotient by the two-sided ideal
they generate). The three parts are: A_f is finite dimensional over K, its dimension is 6, and
every monomial of length 4 in x, y maps to 0 in A_f, i.e. J^4 ⊆ I_f (J^4 is the two-sided ideal
spanned by the words of length at least 4). The other inclusion I_f ⊆ J² holds because both
generators are homogeneous of degree 2, and is not restated.

Credit: @yhay81

Not stated: the classification question itself, and the question's other two examples
(f = xy + yx + y² giving an infinite-dimensional algebra, f = yx + xy² + y³ a non-admissible one).
Question 1 asks "for which f" without proposing a list or a criterion, so it has no fixed yes/no
target; any closed `main` would be a classification chosen by the formalizer, not by the asker.
Two remarks for a future statement. Admissibility already implies finite dimensionality (A_f is
then a quotient of K⟨x, y⟩ / J^n), so the question is "for which f ∈ J² is J^n ⊆ I_f for some n".
For homogeneous quadratic f = a·xy + b·yx + c·y², I_f is admissible iff c ≠ 0 and a ≠ b: if c = 0,
y^n ∉ I_f; if c = 1 and a = b, then f ≡ (y + a·x)² mod x², giving K⟨x, u⟩ / ⟨x², u²⟩; if c = 1
and a ≠ b, the substitution u = y + b·x, x' = (a - b)·x turns I_f into ⟨x'², x'u + u²⟩, the
example stated here.
-/

namespace OMA.S_mo_452806

/-- The generator x of K⟨x, y⟩. -/
noncomputable def x (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0

/-- The generator y of K⟨x, y⟩. -/
noncomputable def y (K : Type) [Field K] : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1

/-- The relations x² = 0 and xy + y² = 0. -/
def rel (K : Type) [Field K] : FreeAlgebra K (Fin 2) → FreeAlgebra K (Fin 2) → Prop :=
  fun a b => b = 0 ∧ (a = x K * x K ∨ a = x K * y K + y K * y K)

/-- A_f = K⟨x, y⟩ / ⟨x², xy + y²⟩. -/
abbrev A (K : Type) [Field K] := RingQuot (rel K)

theorem main : ∀ (K : Type) [Field K],
    FiniteDimensional K (A K) ∧ Module.finrank K (A K) = 6 ∧
    ∀ a b c d : Fin 2, RingQuot.mkAlgHom K (rel K)
      (FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c * FreeAlgebra.ι K d) = 0 := by
  sorry

end OMA.S_mo_452806
