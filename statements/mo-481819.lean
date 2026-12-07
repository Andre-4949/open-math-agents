import Mathlib

/-!
# Power-residue counts `#{x : xⁿ ≡ a (mod p)}` and modular forms: for which `n > 3`?

Source: https://mathoverflow.net/questions/481819 ("Modularity from cubic reciprocity: does it
generalize?", asked 2024-11-05). The question recalls (Diamond–Shurman, §4.11) that for cubefree
`a` the numbers `#{x mod p : x³ ≡ a} − 1` are the coefficients `a_p` of a weight-one theta series
`θ_χ`, and asks:

> "If we instead consider `a_p = #{solutions to xⁿ ≡ a (mod p)}`, maybe with some linear shift or
> some other mild modification, where `a` is an integer free of `n`th powers (or maybe satisfying
> some other mild hypotheses) and `n > 3`, does there exist a modular form `f` with
> `a_p(f) = a_p`? Perhaps, there exist modular forms `f_1, …, f_k`, for some `k` depending on `n`
> and `a`, such that `a_p(f_1 + ⋯ + f_k) = a_p`? I'm basically interested in knowing if the `a_p`
> are related to "modularity" in some way."

Stated here: the classification that answers "does it generalize to `n > 3`?": for `n ≥ 4`, the
counts are modular in the above sense for every `n`-th-power-free integer `a` if and only if
`n = 4` or `n = 6`.

Formalization notes.
* `ModularCount n a` says: there are a constant `c : ℂ`, a level `N ≥ 1` and finitely many
  holomorphic modular forms `f_1, …, f_m` of integer weights `k_1, …, k_m` on `Γ₁(N)` (Mathlib's
  `ModularForm`, with `Γ₁(N) ⊆ SL(2, ℤ)` mapped into `GL(2, ℝ)`) such that for every prime
  `p ∤ N`, `#{x ∈ ℤ/p : xⁿ = a} + c = Σᵢ a_p(fᵢ)`, where `a_p(f)` is the `p`-th coefficient of the
  `q`-expansion at `∞` with `q = e^{2πiτ}` (`UpperHalfPlane.qExpansion 1`; the width `1` is right
  because `T ∈ Γ₁(N)`).
* "Some linear shift": the constant `c`. An affine change `α·a_p + β` with `α ≠ 0` gives an
  equivalent condition, because modular forms can be scaled by `1/α`. A multiplier `α = 0` would
  make the question empty, so it is not allowed. Other "mild modifications" have no fixed meaning
  and are not stated; see the last note for why natural ones would not change the answer.
* "`f_1 + ⋯ + f_k`": the forms may have different weights (if they all had one weight, their sum
  would be a single modular form). A common level `N` loses nothing, since a form on `Γ₁(Nᵢ)` is
  a form on `Γ₁(N)` for every multiple `N` of `Nᵢ`. Nebentypus characters are covered, because
  `M_k(Γ₁(N))` is the sum of the spaces `M_k(N, χ)`.
* Finitely many exceptional primes (those dividing `N`, which the quantifiers let one choose) are
  allowed, as in the cubic statement the post recalls, where the identity holds for `p ∤ N`.
* "`a` free of `n`th powers": `NthPowerFree n a` (only units `b` have `bⁿ ∣ a`). The post makes it
  a soft hypothesis; it is kept to match the post.
* "For `n > 3`": the post asks whether the construction generalizes beyond `n = 3`, and the answer
  depends on `n`, so a single yes/no claim "for all `n > 3`" would be false for a reason (`n = 5`)
  that loses the positive cases `n = 4, 6`. The iff over `n ≥ 4` records the whole answer. The
  quantifier "for every `n`-th-power-free `a`" reads "the construction generalizes to degree `n`"
  as uniform in `a`; for `n` other than `4, 6`, some special `a` (for instance `a = −1`) still
  give modular counts, which this statement does not deny.
* Background (informal, not part of the statement): for `p ∤ na`, the count is the number of
  roots of `xⁿ − a` fixed by `Frob_p`, so it is the trace of `Frob_p` on the permutation
  representation of `Gal(xⁿ − a)` on the roots. For `n` a prime `a`, this representation contains
  an irreducible constituent of dimension `φ(d)` for each `d ∣ n`; when `φ(d) ≤ 2` for all `d ∣ n`
  (that is, `n ∣ 4` or `n ∣ 6`) all constituents are Dirichlet characters or odd two-dimensional
  representations induced from `ℚ(i)` or `ℚ(√−3)`, which come from weight-one Eisenstein series and
  theta series. The asker's comment ("The Galois group of `x^4-a` is `D_4`, which has only 1 and 2
  dimensional irreducible representations") and David Loeffler's comments under the question
  point in this direction. Subtracting counts for divisors of `n` (another natural "mild
  modification") removes only the constituents for those divisors, so it does not change which
  `n` work.
-/

namespace OMA.S_mo_481819

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

/-- `a` is free of `n`-th powers: only units `b` have `bⁿ ∣ a`. -/
def NthPowerFree (n : ℕ) (a : ℤ) : Prop :=
  ∀ b : ℤ, b ^ n ∣ a → IsUnit b

/-- Up to an additive constant `c`, the counts `#{x ∈ ℤ/p : xⁿ = a}` agree, for all primes `p`
not dividing some level `N`, with the `p`-th `q`-expansion coefficients of a finite sum of
holomorphic modular forms (of possibly different integer weights) on `Γ₁(N)`. -/
def ModularCount (n : ℕ) (a : ℤ) : Prop :=
  ∃ (c : ℂ) (N : ℕ), 0 < N ∧ ∃ (m : ℕ) (k : Fin m → ℤ)
      (f : (i : Fin m) → ModularForm ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))
        (k i)),
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      (Nat.card {x : ZMod p // x ^ n = (a : ZMod p)} : ℂ) + c =
        ∑ i, (qExpansion 1 (f i)).coeff p

theorem main : ∀ n : ℕ, 4 ≤ n →
    ((∀ a : ℤ, NthPowerFree n a → ModularCount n a) ↔ (n = 4 ∨ n = 6)) := by
  sorry

end OMA.S_mo_481819
