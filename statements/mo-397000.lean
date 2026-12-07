import Mathlib

/-!
# Covering numbers versus the smallest ball Hausdorff measure

Source: https://mathoverflow.net/questions/397000
Credit: @marcusbuffett

Question (as posted): let `(X, d)` be a compact metric space and let
`𝒩^ε(X) = inf {N ∈ ℕ₊ : X ⊆ B_ε(x_1) ∪ … ∪ B_ε(x_N) for some x_i ∈ X}`, with open balls
`B_ε(x) = {z : d(z, x) < ε}`. The post wants a condition on `X` giving `0 < r` and `κ`
with `(1) 𝒩^ε(X) ≤ κ ε^r`, relates this to Ahlfors `r`-regularity
`(2) c₁ ε^r ≤ 𝓗(B_ε(x)) ≤ c₂ ε^r`, and asks: "For which (compact) metric spaces `X`
does there exist a universal constant `0 < C` not depending on `X` such that
`𝒩^ε(X) ≤ C inf_{x ∈ X} 𝓗(B_ε(x))`?"

Formalization notes.
* The typo. As written, `(1)` is impossible for `r > 0` (`𝒩^ε(X) ≥ 1` while `κ ε^r → 0`),
  and the final bound holds only when every ball has infinite measure (balls shrink to a
  null point). The only comment on the post (B. Kloeckner) says `ε` in `(1)` should be
  `1/ε` and that "this affects your final question". With `(1)` read as
  `𝒩^ε(X) ≤ κ ε^{-r}` and `(2)` giving `inf_x 𝓗(B_ε(x)) ≥ c₁ ε^r`, the final bound that
  links them is `𝒩^ε(X) ≤ C / inf_x 𝓗(B_ε(x))`. This file states that reciprocal form.
* `𝓗` is the `r`-dimensional Hausdorff measure `μH[r]`, with the same `r` as in `(1)` and
  `(2)`. The bound is required for every `ε > 0`. It is stated in `ℝ≥0∞`, where
  `C / 0 = ⊤` (no constraint) and `C / ⊤ = 0` (impossible, since `𝒩^ε(X) ≥ 1`).
* "For which `X`" has no fixed closed target. This file states the closed yes/no question
  for the widest class that can qualify. Taking `ε > diam X` gives `B_ε(x) = X` and
  `𝒩^ε(X) = 1`, so the bound forces `𝓗^r(X) ≤ C < ∞`. The question is whether that
  necessary condition is also sufficient.
* The constant `C` may depend on `X` (and `r`), but not on `ε` or the centre. A single `C`
  for all compact spaces is impossible: rescaling the metric by `λ` multiplies
  `𝓗^r(X)` by `λ^r`, and the bound at `ε > diam X` needs `𝓗^r(X) ≤ C`. So "not depending
  on `X`" is read as "uniform in `ε` and `x`".
* `X` is assumed nonempty: for empty `X` the defining infimum over `N ∈ ℕ₊` is empty, so
  `𝒩^ε(∅) = ⊤`, and the bound would fail for a degenerate reason.
-/

namespace OMA.S_mo_397000

open MeasureTheory Metric

/-- The external covering number `𝒩^ε(X)`: the least positive `n` such that `n` open
`ε`-balls with centres in `X` cover `X` (`⊤` if there is none). -/
noncomputable def openCoveringNumber (X : Type) [MetricSpace X] (ε : ℝ) : ENNReal :=
  ⨅ (n : ℕ) (_ : 0 < n) (_ : ∃ x : Fin n → X, ∀ y : X, ∃ i, y ∈ ball (x i) ε),
    (n : ENNReal)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (r : ℝ), 0 < r →
      μH[r] (Set.univ : Set X) < ⊤ →
      ∃ C : NNReal, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        openCoveringNumber X ε ≤ (C : ENNReal) / ⨅ x : X, μH[r] (ball x ε) := by
  sorry

end OMA.S_mo_397000
