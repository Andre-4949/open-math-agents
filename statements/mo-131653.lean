import Mathlib

/-!
# Do the exponent classes mod 8 span the odd mod-2 modular forms of odd level `N`?

Source: https://mathoverflow.net/questions/131653 ("Does this space of mod 2 modular forms admit a
(Z/8)* degree decomposition?", Paul Monsky, 2013-05-23):

> "Fix an odd N>0. Let M consist of all odd elements of Z/2[[x]] that are the mod 2 reductions of
> elements of Z[[x]] arising as the Fourier expansions of modular forms for (Gamma_0)(N); it's
> easy to see that M is closed under addition. For i in {1,3,5,7} let M_i be the subspace of M
> consisting of those g in which all the exponents that appear are congruent to i mod 8.
>
> QUESTION: Do M_1, M_3, M_5 and M_7 span M?"

Stated here: for every odd `N > 0`, every element of `M` lies in the `𝔽₂`-span of
`M_1 ∪ M_3 ∪ M_5 ∪ M_7`.

Formalization notes.
* `x` is `q = e^{2πiτ}`, and "the Fourier expansion" is the `q`-expansion at `∞`
  (`UpperHalfPlane.qExpansion 1`; the width `1` is right because `T = [[1,1],[0,1]] ∈ Γ₀(N)`).
  Modular forms are Mathlib's holomorphic `ModularForm` on `Γ₀(N) ⊆ SL(2, ℤ)`, mapped into
  `GL(2, ℝ)`.
* "Modular forms for `Γ₀(N)`" puts no condition on the weight, so `M` is the union over all
  integer weights `k` (only even `k ≥ 0` contribute nonzero forms). "Elements of `Z[[x]]`": the
  `q`-expansion has rational-integer coefficients `c n`, and `g` is their reduction mod 2.
* "Odd elements of `Z/2[[x]]`": only odd exponents appear in `g` (`IsOddSeries`). The lift `f`
  itself may have nonzero even coefficients, as long as they are even integers, since the post
  imposes oddness on the reduction `g` only.
* `M_i` is `{g ∈ M | every exponent that appears in g is ≡ i (mod 8)}`, with "appears" meaning a
  nonzero coefficient, exactly as in the post.
* "Span" is the `𝔽₂`-linear span (`Submodule.span (ZMod 2)`) of the union of the four `M_i`
  inside `𝔽₂[[x]]`. As the post notes, `M` (hence each `M_i`) is closed under addition (weights
  can be equalized by multiplying with `E₄` and `E₆`, whose reductions are `1`), so this is
  equivalent to "every `g ∈ M` is `g₁ + g₃ + g₅ + g₇` with `gᵢ ∈ M_i`". The span form is used
  because it is the post's own word and does not rely on that closure.
* The question is asked for an arbitrary fixed odd `N`, so `main` quantifies over all odd `N > 0`.
  Remark 1 of the post (the case `N = 1`, where `M` is spanned by the odd powers of
  `x + x⁹ + x²⁵ + ⋯`) is a special case. The post's later "FURTHER QUESTION" (whether a rank
  statement `(*)` about `M(plus)`, `M(minus)` holds for all odd primes `N`) is a different
  question and is not stated here.
* Status (not part of the statement): the thread has no answer, but the claim is a published
  theorem. Deo and Medvedovsky, "Mod-2 Hecke algebras of level 3 and 5", Selecta Math. (N.S.)
  (2024), doi:10.1007/s00029-024-00961-3, arXiv:2208.00429, Theorem 3.4(1) (with its final
  "Moreover" sentence for `A(N, 𝔽_p)` acting on `K(N, 𝔽_p)`), gives for `p = 2` and every level
  `N` prime to 2 a decomposition `K(N, 𝔽₂) = ⊕_{i ∈ (ℤ/8)ˣ} K(N, 𝔽₂)^i`, where `K(N, 𝔽₂)` is the
  space of mod-2 forms of level `Γ₀(N)` (reductions of integral forms of all weights) killed by
  `U₂`, i.e. this `M`, and `K(N, 𝔽₂)^i` is this `M_i`. Its proof (Lemma 3.1, after Jeremy Rouse's
  answer to MathOverflow 202449, a related question by the same asker) twists by the quadratic
  characters mod 8 and removes the extra 2-power level with Hatada, J. Number Theory 87 (2001)
  1-14, Theorem 1.
-/

namespace OMA.S_mo_131653

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

/-- `g ∈ 𝔽₂[[x]]` is the mod-2 reduction of the `q`-expansion at `∞` of a holomorphic modular form
of some integer weight on `Γ₀(N)` whose `q`-expansion has rational-integer coefficients. -/
def IsModTwoReduction (N : ℕ) (g : PowerSeries (ZMod 2)) : Prop :=
  ∃ (k : ℤ) (f : ModularForm ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k)
    (c : ℕ → ℤ),
    (∀ n, PowerSeries.coeff n (qExpansion 1 f) = (c n : ℂ)) ∧
      ∀ n, PowerSeries.coeff n g = (c n : ZMod 2)

/-- `g` is odd: no even exponent appears in `g`. -/
def IsOddSeries (g : PowerSeries (ZMod 2)) : Prop :=
  ∀ n, Even n → PowerSeries.coeff n g = 0

/-- The post's `M`: odd mod-2 reductions of integral `q`-expansions of modular forms on `Γ₀(N)`. -/
def M (N : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {g | IsModTwoReduction N g ∧ IsOddSeries g}

/-- The post's `M_i`: the elements of `M` all of whose exponents are `≡ i (mod 8)`. -/
def Mi (N i : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {g | g ∈ M N ∧ ∀ n, PowerSeries.coeff n g ≠ 0 → n % 8 = i}

theorem main : ∀ N : ℕ, 0 < N → Odd N →
    ∀ g ∈ M N, g ∈ Submodule.span (ZMod 2) (Mi N 1 ∪ Mi N 3 ∪ Mi N 5 ∪ Mi N 7) := by
  sorry

end OMA.S_mo_131653
