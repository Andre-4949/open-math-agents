import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Product of two hypergeometric functions: the `₄F₃` formula for `m + n = 2α + 2`

Source: https://mathoverflow.net/questions/261217, the only answer (answer 261237, never edited).
The question asks for a single `pFq` expressing `₂F₁(α, α+1; m; z) · ₂F₁(α, α+1; n; z)` for
positive integers `m, n` and a positive half-integer `α`. The answer claims: if `m + n = 2α + 2`,
then `₂F₁(α, α+1; m; z) ₂F₁(α, α+1; n; z) = ₄F₃(α, α+1, α+1/2, α+1; 2α+1, m, 2α−m; 4z(1−z))`.

Conventions: `poch x k = x (x+1) ⋯ (x+k−1)` is the rising factorial, and the hypergeometric
series are `₂F₁(a, b; c; z) = ∑ₖ (a)ₖ (b)ₖ / ((c)ₖ k!) zᵏ` and
`₄F₃(a₁, a₂, a₃, a₄; b₁, b₂, b₃; w) = ∑ₖ (a₁)ₖ (a₂)ₖ (a₃)ₖ (a₄)ₖ / ((b₁)ₖ (b₂)ₖ (b₃)ₖ k!) wᵏ`,
as `tsum`s over `ℕ`. A positive half-integer is `j + 1/2` with `j : ℕ`.

Formalization notes:
* Misprint. The printed last lower parameter `2α − m` is a misprint for `n = 2α + 2 − m`.
  With `2α − m` the formula is false (`α = 3/2, m = 2, n = 3, z = 1/10`: the left side is
  ≈ 1.38992, the printed right side ≈ 2.69201); with `n` it is Bailey's product formula
  `₂F₁(2a, 2b; c; x) ₂F₁(2a, 2b; 2a+2b−c+1; x) = ₄F₃(2a, 2b, a+b, a+b+1/2; 2a+2b, c, 2a+2b−c+1; 4x(1−x))`
  (W. N. Bailey, Proc. London Math. Soc. (2) 38 (1935), 377–384, eq. (6.1)) with `2a = α`,
  `2b = α + 1`, `c = m`, since then `a + b = α + 1/2`, `a + b + 1/2 = α + 1`, `2a + 2b = 2α + 1`
  and `2a + 2b − c + 1 = 2α + 2 − m = n`. The answer's upper parameters `α, α+1, α+1/2, α+1` and
  first two lower parameters `2α+1, m` match Bailey's formula exactly, and the answer's own
  hypothesis `m + n = 2α + 2` names `n`, which the printed formula otherwise never uses. So this
  file states the formula with `n`. It is a known result, not an open problem.
* No lower parameter vanishes: `2α + 1, m, n > 0`. The old hypothesis `0 < 2α − m`, needed only
  for the misprinted parameter, is dropped (the answer has no such restriction).
* Range of `z`. The answer gives none. The identity is stated for `0 < z < 1/4`, where all three
  series converge absolutely (`0 < 4z(1−z) < 3/4`). Both sides are real-analytic on
  `(−(√2−1)/2, 1/2)`, so by the identity theorem any open subinterval gives an equivalent
  statement.
* The hypothesis that `α` is a positive half-integer is the question's setting; Bailey's formula
  does not need it.

Not stated here: the question's request for a single-`pFq` formula for general `m, n` (open-ended,
no fixed target), and the printed formula with `2α − m` (false; see the misprint note).
-/

namespace OMA.S_mo_261217

/-- The rising factorial `(x)ₖ = x (x+1) ⋯ (x+k−1)`. -/
def poch (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (x + i)

/-- The Gauss hypergeometric series `₂F₁(a, b; c; z)`. -/
noncomputable def F21 (a b c z : ℝ) : ℝ :=
  ∑' k : ℕ, poch a k * poch b k / (poch c k * k.factorial) * z ^ k

/-- The hypergeometric series `₄F₃(a₁, a₂, a₃, a₄; b₁, b₂, b₃; w)`. -/
noncomputable def F43 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ w : ℝ) : ℝ :=
  ∑' k : ℕ, poch a₁ k * poch a₂ k * poch a₃ k * poch a₄ k /
    (poch b₁ k * poch b₂ k * poch b₃ k * k.factorial) * w ^ k

theorem main : ∀ (α : ℝ) (m n : ℕ), (∃ j : ℕ, α = j + 1 / 2) → 0 < m → 0 < n →
    (m : ℝ) + n = 2 * α + 2 → ∀ z : ℝ, 0 < z → z < 1 / 4 →
      F21 α (α + 1) m z * F21 α (α + 1) n z =
        F43 α (α + 1) (α + 1 / 2) (α + 1) (2 * α + 1) m n (4 * z * (1 - z)) := by
  sorry

end OMA.S_mo_261217
