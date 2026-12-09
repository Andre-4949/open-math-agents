import Mathlib

/-!
# Stability of fractional Allen–Cahn saddle solutions in dimensions 8, 10 and 12

Source: https://doi.org/10.4171/rmi/1185 (https://arxiv.org/abs/1810.08483),
J.-C. Felipe-Navarro and T. Sanz-Perela, "Uniqueness and stability of the
saddle-shaped solution to the fractional Allen-Cahn equation", Rev. Mat.
Iberoam. 36 (2020) 1887–1916.

This states the affirmative answer in the three dimensions left open by
the paper. The equation uses the symmetric integral for the fractional
Laplacian, and stability is its nonlocal quadratic-form inequality.

## Formalization notes

* Problem. The abstract says the saddle-shaped solution of `(-Δ)^γ u = f(u)`
  in `ℝ^{2m}` is stable whenever `2m ≥ 14` (Theorem 1.6) and unstable for
  `2m = 2, 4, 6` (Theorem 1.2 (iii)); "the stability remains an open problem
  only in dimensions 8, 10, and 12". So `m ∈ {4, 5, 6}` and `s = γ ∈ (0, 1)`.
* Saddle-shaped solution (Definition 1.1): a bounded solution that is doubly
  radial, odd with respect to the Simons cone, and positive in
  `O = {|x'| > |x''|}`. That is `IsSaddle`, with `|u| < 1` as in
  Theorem 1.2 (i). The paper proves that this solution is unique; `main`
  quantifies over every such `u`, which is the same claim given uniqueness.
  `ContDiff ℝ 2 u` makes the symmetric second-difference integral converge
  absolutely (`s < 1`); bounded solutions with `f` of class `C^{2,α}` have
  this regularity by the standard bootstrap.
* `f` (1.2): `f ∈ C^{2,α}`, odd, `f(0) = f(1) = 0`, `f'' < 0` on `(0, 1)`.
  That is `Bistable` (local `α`-Hölder bounds for `f''` on compact
  subintervals of `(-1, 1)`).
* `normalization m s` is the usual constant
  `c_{2m,s} = 4^s s Γ(m + s) / (π^m Γ(1 - s))`, and `energy s φ` is the
  quadratic form `(c/2) ∬ (φ(x) - φ(y))² / |x - y|^{2m+2s}` of `(-Δ)^s`.
* Stability. The paper's (1.7) is written for the extension problem in
  `ℝ^{2m+1}_+` and tests against every `ξ ∈ C_c^∞` of the closed half-space.
  Here we use the equivalent nonlocal form `∫ f'(u) φ² ≤ energy s φ` for
  every smooth compactly supported `φ` on `ℝ^{2m}` (take the trace of `ξ` in
  one direction; use the Dirichlet principle for the `s`-harmonic extension
  plus density in the other).
* Smoothness of the test functions. They are `ContDiff ℝ ∞ φ`, i.e. `C^∞`
  (notation from `open scoped ContDiff`). An earlier version wrote
  `ContDiff ℝ ⊤ φ`. In current Mathlib `⊤ : WithTop ℕ∞` is `ω`
  (real-analytic), and a compactly supported real-analytic function on the
  connected space `ℝ^{2m}` is `0`, so that version tested stability only
  against `φ = 0` and was trivially true (review issue #233007).
* Status: open as far as we know. The paper leaves `2m = 8, 10, 12` open.
  Lee–Sarnataro (arXiv:2611.13435) treat the local Allen–Cahn equation
  (global minimality for `m ≥ 4`), not the fractional one.
-/

namespace OMA.S_arxiv_1810_08483

open MeasureTheory
open scoped BigOperators ContDiff

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

def Bistable (f : ℝ → ℝ) : Prop :=
  let I := Set.Ioo (-1 : ℝ) 1
  ContinuousOn f (Set.Icc (-1) 1) ∧ ContDiffOn ℝ 2 f I ∧
    (∀ t, f (-t) = -f t) ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) t < 0) ∧
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ a b : ℝ, -1 < a → b < 1 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          |deriv (deriv f) x - deriv (deriv f) y| ≤ C * |x - y| ^ α

noncomputable def normalization (m : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * s * Real.Gamma ((m : ℝ) + s) /
    (Real.pi ^ m * Real.Gamma (1 - s))

noncomputable def radiusLeft {m : ℕ} (x : Space m) : ℝ :=
  Real.sqrt (∑ i : Fin m, x (Sum.inl i) ^ 2)

noncomputable def radiusRight {m : ℕ} (x : Space m) : ℝ :=
  Real.sqrt (∑ i : Fin m, x (Sum.inr i) ^ 2)

def IsSaddle {m : ℕ} (u : Space m → ℝ) : Prop :=
  (∃ profile : ℝ → ℝ → ℝ,
    ∀ x, u x = profile (radiusLeft x) (radiusRight x)) ∧
  (∀ x y, radiusLeft x = radiusRight y → radiusRight x = radiusLeft y → u x = -u y) ∧
  ∀ x, radiusRight x < radiusLeft x → 0 < u x

noncomputable def fractionalLaplacian {m : ℕ} (s : ℝ) (u : Space m → ℝ) (x : Space m) : ℝ :=
  normalization m s / 2 * ∫ z, (2 * u x - u (x + z) - u (x - z)) /
    ‖z‖ ^ (2 * (m : ℝ) + 2 * s)

noncomputable def energy {m : ℕ} (s : ℝ) (φ : Space m → ℝ) : ℝ :=
  normalization m s / 2 * ∫ x, ∫ y, (φ x - φ y) ^ 2 /
    ‖x - y‖ ^ (2 * (m : ℝ) + 2 * s)

theorem main :
    ∀ m : ℕ, (m = 4 ∨ m = 5 ∨ m = 6) →
      ∀ s : ℝ, 0 < s → s < 1 → ∀ f : ℝ → ℝ, Bistable f →
        ∀ u : Space m → ℝ, ContDiff ℝ 2 u → (∀ x, |u x| < 1) →
          IsSaddle u → (∀ x, fractionalLaplacian s u x = f (u x)) →
          ∀ φ : Space m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            (∫ x, deriv f (u x) * φ x ^ 2) ≤ energy s φ := by
  sorry

end OMA.S_arxiv_1810_08483
