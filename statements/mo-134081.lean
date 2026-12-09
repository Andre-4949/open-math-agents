import Mathlib

/-!
# Would the following conjectures imply Cramer's conjecture?

Source: https://mathoverflow.net/questions/134081
Credit: @jwr404

Assuming Goldbach's conjecture, for `n ≥ 2` define the fundamental primality radius
`r₀(n) = inf {r ≤ n - 2 | n - r and n + r are prime}`, order of centrality
`k₀(n) = π(n + r₀(n)) - π(n - r₀(n))`, `ρ(n) = 2 r₀(n) / k₀(n)`, and
`σ(n) = log(ρ(n)) / log(log n)`. Let `σ₊ = limsup σ(n)`, `σ₋ = liminf σ(n)`,
`σₘ = (σ₊ + σ₋) / 2`, and `δ_{ε,x}(σ) = |{n ≤ x | σ(n) ∈ (σ - ε, σ + ε)}| / x`.
The question asks whether Goldbach's conjecture, the Twin Prime conjecture, the
Symmetric Density Conjecture
`∀ σ ∈ (σ₋, σ₊), lim_{ε→0} lim_{x→∞} δ_{ε,x}(σ) / δ_{ε,x}(2σₘ - σ) = 1`
and the Increasing Density Conjecture
`σ₋ ≤ σ₁ ≤ σ₂ ≤ σₘ ⟹ lim_{ε→0} lim_{x→∞} δ_{ε,x}(σ₁) / δ_{ε,x}(σ₂) ≤ 1`
together imply Cramér's conjecture (`p_{n+1} - p_n = O((log p_n)²)`).

## Formalization notes

* **Domain of `σ`.** The post allows `r = 0` ("at least one non-negative integer `r ≤ n - 2`"),
  so for every prime `p` we get `r₀(p) = 0`, `k₀(p) = 0`, and `ρ(p) = 2·0/0`, `σ(p)` are
  undefined. The asker's companion question with the same definitions
  (https://mathoverflow.net/questions/132973) counts primes as the `0`-central numbers
  (`𝒩_k(x) = Σ_{l=0}^{k} π_{C,l}(x)`), and the post says that the Twin Prime conjecture is what
  gives `σ₋ = 0`, which would be automatic if primes carried a value `σ(p) = 0`. So `σ` is only
  defined where `k₀(n) ≠ 0`. We formalize exactly this: `SigmaDefined n := 2 ≤ n ∧ k₀ n ≠ 0`
  (under Goldbach these are precisely the composite `n ≥ 4`, where `r₀(n) ≥ 1`,
  `1 ≤ k₀(n) ≤ 2 r₀(n)`, so `ρ(n) ≥ 1` and `log log n > 0`; no Lean junk value of `/` or `log`
  is ever used). `σ₋, σ₊` are the liminf/limsup of `σ` along `n → ∞` within this domain, and
  `δ` counts only such `n`. The denominator stays `x` as in the post; it cancels in every ratio.
  An earlier version of this file let primes into the domain, where Lean's `0 / 0 = 0` and
  `log 0 = 0` gave `σ(p) = 0`; that made the hypotheses refutable for a reason absent from the
  source (all primes fall in the band around `0`, and a sieve bound shows the band around `1/32`
  is much thinner, contradicting the Increasing Density Conjecture at `σ₁ = 0`).
* **Ratios.** "`lim_{x→∞}` of a ratio exists" presupposes that the ratio is defined for large
  `x`, so both density conjectures require the denominator `δ_{ε,x}(·)` to be eventually nonzero
  (for the relevant small `ε`). Without this, Lean's `a / 0 = 0` would make the Increasing Density
  Conjecture hold trivially wherever the band around `σ₂` is empty.
* **Limits.** `lim_{ε→0}` is the limit as `ε → 0⁺`. "`lim lim … = 1`" and "`lim lim … ≤ 1`" are
  read as: for all small `ε > 0` the inner limit `L(ε)` exists (finite), and `L(ε)` converges, to
  `1`, respectively to some `l ≤ 1`. `σ₋, σ₊` are required to be finite, since the post forms
  `σₘ = (σ₊ + σ₋)/2` and `2σₘ - σ`.
* **Goldbach** is used in the source's form (every `n ≥ 2` has a primality radius), which is
  equivalent to the usual binary Goldbach conjecture for `2n ≥ 4`.
* **Cramér's conjecture** is `p_{n+1} - p_n = O((log p_n)²)` with `p_n = Nat.nth Nat.Prime n`.
-/

namespace OMA.S_mo_134081

open Filter Topology

/-- Goldbach's conjecture in the form used by the source: every `n ≥ 2` has a primality radius
`r ≤ n - 2` with `n - r` and `n + r` both prime. -/
def Goldbach : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime

/-- The twin prime conjecture. -/
def TwinPrimes : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}

/-- Fundamental primality radius `r₀(n) = inf {r ≤ n - 2 | (n - r, n + r) ∈ ℙ²}`. -/
noncomputable def r₀ (n : ℕ) : ℕ :=
  sInf {r : ℕ | r ≤ n - 2 ∧ (n - r).Prime ∧ (n + r).Prime}

/-- Order of centrality `k₀(n) = π(n + r₀(n)) - π(n - r₀(n))`. -/
noncomputable def k₀ (n : ℕ) : ℕ :=
  Nat.primeCounting (n + r₀ n) - Nat.primeCounting (n - r₀ n)

/-- The ratio `ρ(n) = 2 r₀(n) / k₀(n)`. -/
noncomputable def ρ (n : ℕ) : ℝ :=
  (2 * r₀ n : ℝ) / (k₀ n : ℝ)

/-- The normalized exponent `σ(n) = log(ρ(n)) / log(log n)`. -/
noncomputable def σ (n : ℕ) : ℝ :=
  Real.log (ρ n) / Real.log (Real.log (n : ℝ))

/-- The `n` at which the source's `ρ(n) = 2 r₀(n) / k₀(n)` (hence `σ(n)`) is defined:
`n ≥ 2` with `k₀(n) ≠ 0`. This excludes the primes, where `r₀ = k₀ = 0`. -/
def SigmaDefined (n : ℕ) : Prop :=
  2 ≤ n ∧ k₀ n ≠ 0

/-- `n → ∞` within the domain of `σ`. -/
def sigmaFilter : Filter ℕ :=
  atTop ⊓ 𝓟 {n | SigmaDefined n}

/-- The empirical density `δ_{ε,x}(s) = |{n ≤ x | σ(n) defined, σ(n) ∈ (s - ε, s + ε)}| / x`. -/
noncomputable def δ (ε : ℝ) (x : ℕ) (s : ℝ) : ℝ :=
  haveI := Classical.decPred
    (fun n : ℕ => SigmaDefined n ∧ σ n ∈ Set.Ioo (s - ε) (s + ε))
  (((Finset.Icc 1 x).filter
    fun n => SigmaDefined n ∧ σ n ∈ Set.Ioo (s - ε) (s + ε)).card : ℝ) / (x : ℝ)

/-- The Symmetric Density Conjecture for finite `σ₋ = liminf σ` and `σ₊ = limsup σ`. -/
def SymmetricDensityConjecture (σMinus σPlus : ℝ) : Prop :=
  let σMid := (σPlus + σMinus) / 2
  ∀ s ∈ Set.Ioo σMinus σPlus, ∃ L : ℝ → ℝ,
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ᶠ x in atTop, δ ε x (2 * σMid - s) ≠ 0) ∧
      Tendsto (fun x : ℕ => δ ε x s / δ ε x (2 * σMid - s)) atTop (nhds (L ε))) ∧
    Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)

/-- The Increasing Density Conjecture on `[σ₋, σₘ]`. -/
def IncreasingDensityConjecture (σMinus σPlus : ℝ) : Prop :=
  let σMid := (σPlus + σMinus) / 2
  ∀ s₁ s₂ : ℝ, σMinus ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ σMid → ∃ (L : ℝ → ℝ) (l : ℝ),
    (∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ᶠ x in atTop, δ ε x s₂ ≠ 0) ∧
      Tendsto (fun x : ℕ => δ ε x s₁ / δ ε x s₂) atTop (nhds (L ε))) ∧
    Tendsto L (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds l) ∧ l ≤ 1

/-- Cramér's conjecture: `p_{n+1} - p_n = O((log p_n)²)`. -/
def CramerConjecture : Prop :=
  (fun n : ℕ => ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ)) =O[atTop]
    (fun n : ℕ => (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2)

theorem main :
    Goldbach →
    TwinPrimes →
    (∃ σMinus σPlus : ℝ,
      liminf (fun n : ℕ => (σ n : EReal)) sigmaFilter = σMinus ∧
      limsup (fun n : ℕ => (σ n : EReal)) sigmaFilter = σPlus ∧
      SymmetricDensityConjecture σMinus σPlus ∧
      IncreasingDensityConjecture σMinus σPlus) →
    CramerConjecture := by
  sorry

end OMA.S_mo_134081
