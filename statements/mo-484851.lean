import Mathlib

/-!
# Poisson summation formula for Dirichlet character on congruence class

Source: https://mathoverflow.net/questions/484851 (RGM, 26 December 2024, CC BY-SA 4.0).

Question: "Let `q, r ∈ ℕ`, and `χ` be primitive Dirichlet character mod `q` with `(q,r) ≠ 1`,
`(b,r) = 1`. `F` is a smooth function. Then what we will get after applying the Poisson summation
on the following sum `∑_{n ≡ b (mod r)} χ(n) F(n/X) = ?`"
In the comments the asker adds: "`n` runs over natural numbers", and, after deriving a "Gauss type
sum" for the dual side, "I want simplify the Gauss sum."

`main` states the outcome of Poisson summation in the usual dual form: with `L = lcm(q, r)` and
`e(x) = exp(2πix)`,

  `∑_{n ∈ ℕ, n ≡ b (r)} χ(n) F(n/X) = (X/L) ∑_{k ∈ ℤ} F̂(kX/L) G(k)`,
  `G(k) = ∑_{0 ≤ t < L/r} χ(b + rt) e(k(b + rt)/L)`,

where `F̂(ξ) = ∫ F(x) e(-xξ) dx` is Mathlib's Fourier transform `𝓕`.

Formalization notes:
* Range of `n`. The asker says `n` runs over the natural numbers. Poisson summation needs the
  summand to be defined on all of `ℤ`, so for a sum over `ℕ` the standard setting (and the only
  one in which the question has a clean answer) is a test function supported on the positive
  half-line. `F` is therefore a Schwartz function with `F x = 0` for `x ≤ 0`; this covers the
  usual smooth compactly supported `F` on `(0, ∞)`. Then the terms with `n ≤ 0` vanish and the
  sum over `ℕ` equals the sum over `ℤ`. Plain smoothness would not do: the sum need not converge.
  `n = 0` is included in the sum over `ℕ`; its term is `0` because `F 0 = 0`.
* Hypotheses. Primitivity of `χ`, `gcd(q, r) ≠ 1` and `gcd(b, r) = 1` are the asker's and are
  kept, as are `q, r ≥ 1` and `X > 0`. The identity itself holds without them (they matter only
  for simplifying `G`, see below), so they do not make `main` harder; they are kept so that the
  statement matches the source.
* Gauss-type sum. The residues `a mod L` with `a ≡ b (mod r)` are exactly `a = b + rt`,
  `0 ≤ t < L/r = q / gcd(q, r)`, so `G(k) = ∑_{a mod L, a ≡ b (r)} χ(a) e(ka/L)`, a sum of
  `q / gcd(q, r)` terms rather than one over all `q·r` residues.
* "Simplify the Gauss sum" (asker's comment) has no fixed target and is not part of `main`. For
  primitive `χ`, writing `q = c q'`, `r = c r'` with `c = gcd(q, r)`, one has the duality
  `G(k) = (q'/τ(χ̄)) e(kb/L) ∑_{h mod q, q' ∣ hr' + k} χ̄(h) e(hb/q)` (`τ` the Gauss sum), a sum of
  `c` terms; it reduces further only case by case (for instance when `gcd(c, q') = 1`, where
  `χ` factors over `c` and `q'`). Such an evaluation could be stated separately under a new id.
* The asker's own formula in the comments does not depend on `b`, while `G` does (for `q = 9`,
  `r = 6` and a primitive `χ`, `G(k) ≠ 0` exactly for `k ≡ 1 (mod 3)` when `b = 1` and for
  `k ≡ 2 (mod 3)` when `b = 5`), so `main` does not use that formula.
-/

namespace OMA.S_mo_484851

open scoped SchwartzMap FourierTransform

theorem main : ∀ (q r : ℕ) (b : ℤ) (χ : DirichletCharacter ℂ q) (F : 𝓢(ℝ, ℂ)) (X : ℝ),
    0 < q → 0 < r → χ.IsPrimitive → Nat.gcd q r ≠ 1 → Int.gcd b r = 1 →
    (∀ x : ℝ, x ≤ 0 → F x = 0) → 0 < X →
    let L : ℕ := Nat.lcm q r
    let G : ℤ → ℂ := fun k => ∑ t ∈ Finset.range (L / r),
      χ ((b + r * t : ℤ) : ZMod q) *
        Complex.exp (2 * Real.pi * Complex.I * (((k * (b + r * t) : ℤ) : ℂ) / L))
    (∑' n : ℕ, if (n : ℤ) ≡ b [ZMOD r] then χ (n : ZMod q) * F (n / X) else 0) =
      (X / L : ℂ) * ∑' k : ℤ, 𝓕 (F : ℝ → ℂ) (k * X / L) * G k := by
  sorry

end OMA.S_mo_484851
