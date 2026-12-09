import Mathlib

/-!
# MathOverflow 288164: Asymptotic formula, polynomial, irrational number and uniformly distribution

Source: https://mathoverflow.net/questions/288164
Credit: @YevhenDiachenko0

The post (Hu xiyu, revision 8, the current one) asks, as Problem 2:

> `α` is a irrational number, `P(n)` is a polynomial with integer coefficient, could the following
> asymptotic formula be true?
> `lim_{N → ∞} #{1 ≤ n ≤ N | ∃ m ∈ ℕ, [P(n) α] = m ^ k + 1} / N ^ (1 / k) = 1`

and introduces it with: "the typical situation I wondering to understand is the case
`Q(n) = n ^ k + 1`, and `P(n)` is a arbitrary polynomial with positive integer coeficients, I
conjecture the following asymptotic is true."

It is stated as the assertion that the limit is `1` for every positive irrational `α`, every
nonconstant `P` whose coefficients are all positive integers, and every positive integer `k`.

Formalization notes:
* Positive coefficients. Revision 7 of the post changed "integer polynomial" to "polynomial with
  positive integer coefficients" in Problem 1 and in the sentence that introduces Problem 2, but
  left the older wording "polynomial with integer coefficient" inside the box of Problem 2. The
  conjecture is about the positive case, so `P` is required to have positive coefficients. We take
  the strict reading: every coefficient of degree `≤ natDegree P` is a positive integer (so, e.g.,
  `n ^ 2 + n + 1` qualifies but `n ^ 2 + 1` does not). This is the narrowest reading, so the claim
  below is the weakest one, and a refutation of it refutes every reading of the post. It excludes
  `P = 0`, for which the counted set is empty.
* `P` nonconstant and `α > 0`. The post does not say this. For a constant `P = c` the count is
  either `0` or `N`, and for `α < 0` (with positive coefficients) `[P(n) α] < 0 < m ^ k + 1`, so the
  count is `0`; in these cases the formula fails for trivial reasons that say nothing about the
  conjecture. The post's own heuristics (`P(n) = n`) are nonconstant with the values `[P(n) α]`
  growing. Adding the two hypotheses makes the claim weaker, so again any refutation of the claim
  refutes the post's Problem 2 in every reading.
* `[x]` is the floor `⌊x⌋`. `m` ranges over `ℕ` including `0`. The post first wrote `ℕ^*` and then
  changed it to `ℕ` (revision 6) after the comments of Gerry Myerson and François Brunault; the
  value `m = 0` only adds the single target value `1`, which `n ↦ [P(n) α]` takes for a bounded
  number of `n` (`P` nonconstant, `α > 0`), so the limit does not depend on this choice.
* The normalisation `/ N ^ (1 / k)` and the limit `= 1` are those of revision 8 (the earlier
  revisions wrote `lim #{…} = N ^ (1 / k)`, corrected after Joel Moreira's comment).
* The count is the cardinality of the finite set of such `n`, cast to `ℝ`, and `N ^ (1 / k)` is
  the real power.
-/

namespace OMA.S_mo_288164

/-- `#{1 ≤ n ≤ N | ∃ m ∈ ℕ, ⌊P(n) α⌋ = m ^ k + 1}`. -/
noncomputable def count (α : ℝ) (P : Polynomial ℤ) (k N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℕ, ⌊((P.eval (n : ℤ) : ℤ) : ℝ) * α⌋ = (m : ℤ) ^ k + 1}.ncard

/-- The conjectured asymptotic formula of Problem 2, for positive irrational `α` and nonconstant
`P` with positive integer coefficients. -/
theorem main : ∀ α : ℝ, Irrational α → 0 < α →
    ∀ P : Polynomial ℤ, 0 < P.natDegree → (∀ i ≤ P.natDegree, 0 < P.coeff i) →
    ∀ k : ℕ, 0 < k →
    Filter.Tendsto (fun N : ℕ => (count α P k N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / k))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_288164
