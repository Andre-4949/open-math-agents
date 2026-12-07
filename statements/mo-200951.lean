import Mathlib

/-!
# Nekrasov–Okounkov hook length formula

Source: https://mathoverflow.net/questions/200951 (question body and its only comment).
Credit: @yhay81

The question body quotes the Nekrasov–Okounkov hook length formula from G.-N. Han's paper
"An explicit expansion formula for the powers of the Euler Product in terms of partition hook
lengths" (arXiv:0804.1849, Theorem 1.1; Theorem 1.2 of the later paper arXiv:0805.1398 =
hal-00395682) and then asks two questions about it: whether the congruences of Ramanujan's `τ`
can be proved from it, and (self-described as vague) whether it gives new insight into the
modularity of powers of the Dedekind `η` function in terms of the symmetric group. Neither
question is a closed mathematical proposition ("can we prove … in terms of the above formula"
names a method, not a statement), so this file states the identity the question is built on.

Formalization notes.
* The body prints the identity with a *sum* `∑_{v ∈ H(λ)} (1 - β / h_v²)` over the cells. That is
  a misprint: the only comment on the question (Wouter M.) says "I expected to see the product
  (and not the sum) over the inner arguments … see hal.archives-ouvertes.fr/hal-00395682/document
  Theorem 1.2", and Han's papers have the product. The printed sum version is false already
  for `n = 0` (the empty partition gives the empty sum `0`, not `1`) and for `n = 2`. This file
  states the intended identity with a *product* over the cells:
  `∏_{k ≥ 1} (1 - x^k)^(β-1) = ∑_{λ} x^{|λ|} ∏_{v ∈ λ} (1 - β / h_v²)`.
  The body's `τ` specialization, `τ(n) = ∑_{λ ⊢ n-1} ∏_{v} (1 - 25 / h_v²)`, is the case
  `β = 25` of this identity (with the same sum-for-product misprint in the body).
* Coefficient by coefficient: for every `n`, the coefficient of `x^n` in
  `∏_{k=1}^{n} (1 - x^k)^(β-1)` (the factors with `k > n` do not change it) equals
  `∑_{λ ⊢ n} ∏_{v ∈ λ} (1 - β / h_v²)` in `ℚ`.
* `β` ranges over the natural numbers `β ≥ 1`, so that `(1 - x^k)^(β-1)` is a polynomial. This is
  no loss: Han states the identity for every complex `β` (with the binomial series for the
  power), and for fixed `n` both sides are polynomials in `β` of degree at most `n`, so their
  agreement at the infinitely many values `β = 1, 2, 3, …` gives it for every complex `β`.
* This identity is a published theorem (Nekrasov–Okounkov, hep-th/0306238, formula (6.12);
  elementary proof in Han, arXiv:0805.1398, Theorem 1.2), so the problem is a known result,
  not an open one.

Conventions: a partition `λ ⊢ n` is a `Nat.Partition n`; its parts sorted in decreasing order
`λ₀ ≥ λ₁ ≥ …` give the rows of the Young diagram; the cell `(i, j)` (row `i`, column `j`,
both from `0`) lies in the diagram when `j < λᵢ`; its hook length is
`(λᵢ - j) + (λ'ⱼ - i) - 1`, where `λ'ⱼ` is the number of parts larger than `j`.

Not stated here: the special cases the body lists (pentagonal theorem, Jacobi, Ramanujan `τ`)
and the two questions asked (congruences of `τ`, modularity), which have no closed form.
-/

namespace OMA.S_mo_200951

/-- `λ'ⱼ`: the number of rows of length larger than `j`. -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter fun a => j < a).length

/-- The hook length of the cell `(i, j)` of the diagram with rows `l`. -/
def hook (l : List ℕ) (i j : ℕ) : ℕ := (l.getD i 0 - j) + (colLen l j - i) - 1

/-- `∏_{v ∈ λ} (1 - β / h_v²)` for the diagram with rows `l` (sorted decreasingly). -/
def cellProd (β : ℚ) (l : List ℕ) : ℚ :=
  ∏ i ∈ Finset.range l.length, ∏ j ∈ Finset.range (l.getD i 0),
    (1 - β / ((hook l i j : ℚ) ^ 2))

/-- The Nekrasov–Okounkov hook length formula, coefficient of `x^n`, for natural `β ≥ 1`. -/
theorem main :
    ∀ β n : ℕ, 1 ≤ β →
      (∏ k ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℚ) ^ k) ^ (β - 1)).coeff n =
        ∑ p : Nat.Partition n, cellProd β (p.parts.sort (fun a b => b ≤ a)) := by
  sorry

end OMA.S_mo_200951
