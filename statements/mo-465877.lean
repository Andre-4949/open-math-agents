import Mathlib

/-!
# K(a, b) = Σ_{p | gcd(a,b)} v_p(a) v_p(b) is a positive definite kernel on ℕ

Source: https://mathoverflow.net/questions/465877, question body. With ψ(n) = Σ_{p | n} v_p(n) e_p
(e_p the standard basis vectors of a sequence Hilbert space), the asker states that
"the function K(a,b) = ⟨ψ(a), ψ(b)⟩ = Σ_{p | gcd(a,b)} v_p(a) v_p(b) is a positive definite
kernel on the natural numbers". That claim is stated here.

Conventions: the natural numbers are the positive integers; v_p(n) is n.factorization p; the
sum runs over the prime divisors of gcd(a, b). "Positive definite kernel" is taken in the sense
of kernel methods: every Gram matrix (K(a_i, a_j))_{i,j} is positive semidefinite, i.e.
Σ_{i,j} c_i c_j K(a_i, a_j) ≥ 0 for all a_1, ..., a_n ≥ 1 and real c_1, ..., c_n. (Strict
positivity fails: ψ(1) = 0 and ψ(6) = ψ(2) + ψ(3).)

Credit: @yhay81

This file states a preliminary remark from the question body, not one of the questions.
The post asks three questions about η(n) := (-1)^{|ψ(n)|²} and the lattice
Γ := {ψ(q) : q ∈ ℚ_{>0}, |ψ(q)|² ≡ 0 mod 2}:
(1) "η(mn) = η(m) η(n) ∀ m,n ∈ ℕ?";
(2) "∀ ε > 0 : lim_{N→∞} N^{-1/2-ε} Σ_{n=1}^N η(n) = 0?";
(3) "Is there a relationship to the Riemann Hypothesis and this lattice?".
In revision 2 (2024-02-25, 37 minutes after posting) the asker added: since
v_p(n)² ≡ v_p(n) mod 2, η is the Liouville function λ; "This answers the first question since
it is known that λ is multiplicative. This also answers the second and third question.
Modified question: Is this lattice known in literature?"
Why none of these is stated here:
- (1) is true and immediate: η = λ, and λ is completely multiplicative
  (`ArithmeticFunction.liouville_apply_mul`).
- (2), with η = λ, is a classical equivalent of the Riemann hypothesis
  (Σ_{n≤x} λ(n) = O(x^{1/2+ε}) for every ε > 0 ⟺ RH). Stating it would state RH in another
  form, and the asker withdrew it as answered by that equivalence.
- (3) and the remaining "Is this lattice known in literature?" have no yes/no target. Since
  |ψ(q)|² ≡ Σ_p v_p(q) mod 2, Γ = {x ∈ ⊕_p ℤ : Σ_p x_p even}: the even sublattice of ℤ^(∞), whose
  sections on finite prime sets are the root lattices D_d. The asker's own write-up, linked in
  revision 6 (https://www.orges-leka.de/Erhart_polynomials_and_prime_numbers.pdf, §8 "Is the
  lattice Γ known?"), answers "Yes" and calls it D_∞.
(The body's "unimodular" remark concerns the Gram matrix of the ψ(p), which is the identity, so
it is a remark about ℤ^(∞). D_d itself has Gram determinant 4.)
-/

namespace OMA.S_mo_465877

/-- K(a, b) = Σ_{p | gcd(a,b)} v_p(a) v_p(b). -/
noncomputable def K (a b : ℕ) : ℤ :=
  ∑ p ∈ (Nat.gcd a b).primeFactors, (a.factorization p : ℤ) * (b.factorization p : ℤ)

theorem main : ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 1 ≤ a i) → ∀ c : Fin n → ℝ,
    0 ≤ ∑ i, ∑ j, c i * c j * (K (a i) (a j) : ℝ) := by
  sorry

end OMA.S_mo_465877
