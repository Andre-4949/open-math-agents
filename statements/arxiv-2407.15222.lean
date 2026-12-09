import Mathlib

/-!
# Cuspidality from Fourier–Jacobi coefficients (positive weight)

Soumya Das, "Fourier coefficients and cuspidality of modular forms: a new
approach", Conjecture 1.3, https://arxiv.org/abs/2407.15222 (v3, March 2026):

> Let 1 ≤ r ≤ n − 1 and F ∈ M_k^n(Γ). Suppose that for any fixed r as above,
> and for all but finitely many indices M ∈ GL_r(Z)\Λ_r, the FJ-coefficients
> φ_{F,M} are cuspidal. Then F is cuspidal.

We use `s = n - r` and `r`, both positive. The weight is written as `k / 2`
for a natural number `k`, as in Section 2. Rational Fourier frequencies absorb
the cusp width. At infinity the width is the level `N`, so an index `M` occurs
at the frequency `M / N`. The coefficient at `M` is cuspidal when the Fourier
expansions of its Jacobi slash transforms are supported on positive-definite
full indices. These transforms are obtained by embedding the lower-genus
symplectic group and taking the same bottom-right block of the resulting
Fourier expansion, as in Lemma 4.1 and (4.2)–(4.3).

Positive weight (`0 < k`). Section 2 defines `M_k^n(Γ)` for `k ≥ 0`, and the
conjecture itself states no weight bound, so read literally it includes
weight 0. In degree `n ≥ 2` a holomorphic modular form of weight 0 is a
constant (Koecher principle), and a nonzero constant `F = 1` is a
counterexample: its only nonzero Fourier coefficient is at `T = 0`, so only
the index `M = 0` is exceptional, yet `F` is not cuspidal. The literal
version (without `0 < k`) is therefore false for this trivial reason only;
the earlier version of this file encoded it, and its accepted disproof uses
exactly this constant. The hypothesis `0 < k` removes the weight-0 slice and
nothing else. Evidence that the author does not intend weight 0: the
introduction says "We prove this conjecture for Γ = Γ_0^n(N) when r = n − 1",
and the theorem proving it (Theorem 4.6) assumes `k ≥ (n − 1)/2`, which
excludes weight 0 for every `n ≥ 2`. The bound of Theorem 4.6 is not added
here, because the conjecture is stated without it; a reader who wants the
weakest version should replace `0 < k` by `s + r - 1 ≤ k` (weight at least
`(n - 1)/2`).

Status: open as far as we know. Proved cases, both with `r = n - 1`:
`Γ = Sp_n(Z)` with integral weight (Böcherer–Das, Math. Ann. 2014,
Theorem 5.7, cited as [BD14] in the paper) and `Γ = Γ_0^n(N)` with weight
`≥ (n - 1)/2` (Theorem 4.6).

The hypothesis is stated for one fixed `r`, which is the reading of "for any
fixed r as above".
-/

namespace OMA.S_arxiv_2407_15222

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Square (ι R : Type*) := Matrix ι ι R
abbrev SpMatrix (ι R : Type*) := Square (ι ⊕ ι) R

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def siegelSet : Set (Square ι ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

def integralSymplectic (N : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ)) : Prop :=
  ∀ g : symplecticGroup ι ℤ,
    (∀ i j, (N : ℤ) ∣ ((g : SpMatrix ι ℤ) - 1) i j) → g ∈ Γ

noncomputable def denominator (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : Square ι ℂ :=
  g.toBlocks₂₁.map Rat.cast * Z + g.toBlocks₂₂.map Rat.cast

noncomputable def mobius (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : Square ι ℂ :=
  (g.toBlocks₁₁.map Rat.cast * Z + g.toBlocks₁₂.map Rat.cast) * (denominator g Z)⁻¹

noncomputable def factor (k : ℕ) (j : SpMatrix ι ℚ → Square ι ℂ → ℂ)
    (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : ℂ :=
  (denominator g Z).det ^ (k / 2) * if k % 2 = 0 then 1 else j g Z

def HalfIntegral (T : Square ι ℚ) : Prop :=
  T.PosSemidef ∧ (∀ a, ∃ x : ℤ, T a a = x) ∧
    ∀ a b, ∃ x : ℤ, 2 * T a b = x

noncomputable def exponential (T : Square ι ℚ) (Z : Square ι ℂ) : ℂ :=
  Complex.exp ((2 : ℂ) * Real.pi * Complex.I * (T.map Rat.cast * Z).trace)

/-- Slash factors for integral weight and their metaplectic lifts for odd `k`.
The roots at rational cusps may be chosen up to sign. The roots on the
congruence subgroup give the chosen splitting there. -/
def SlashData (k : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ))
    (j : SpMatrix ι ℚ → Square ι ℂ → ℂ) : Prop :=
  k % 2 = 1 →
    (∀ g ∈ symplecticGroup ι ℚ, AnalyticOnNhd ℂ (j g) siegelSet ∧
      ∀ Z ∈ siegelSet, j g Z ^ 2 = (denominator g Z).det) ∧
    (∀ g h : Γ, ∀ Z ∈ siegelSet,
      j (((↑(g * h) : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z =
      j (((↑g : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast)
        (mobius (((↑h : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z) *
      j (((↑h : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z)

/-- The Fourier expansion of `F` and those of its slash transforms at all
rational cusps. The transformation law is the one in Section 2. -/
def IsModularForm (N k : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ))
    (j : SpMatrix ι ℚ → Square ι ℂ → ℂ) (F : Square ι ℂ → ℂ)
    (a : SpMatrix ι ℚ → Square ι ℚ → ℂ) : Prop :=
  SlashData k Γ j ∧ AnalyticOnNhd ℂ F siegelSet ∧
  (∀ g : Γ, ∀ Z ∈ siegelSet,
    let γ : SpMatrix ι ℚ := ((↑g : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast
    F (mobius γ Z) = factor k j γ Z * F Z) ∧
  (∀ g ∈ symplecticGroup ι ℚ, ∃ w : ℕ, 0 < w ∧
    (g = 1 → w = N) ∧ (∀ T, a g T ≠ 0 → HalfIntegral ((w : ℚ) • T)) ∧
    ∀ Z ∈ siegelSet, HasSum (fun T => a g T * exponential T Z)
      ((factor k j g Z)⁻¹ * F (mobius g Z)))

def SiegelCuspidal (a : SpMatrix ι ℚ → Square ι ℚ → ℂ) : Prop :=
  ∀ g ∈ symplecticGroup ι ℚ, ∀ T, a g T ≠ 0 → T.PosDef

end

abbrev Genus (s r : ℕ) := Fin s ⊕ Fin r

def embedded {s r : ℕ} (g : SpMatrix (Fin s) ℚ) : SpMatrix (Genus s r) ℚ :=
  fromBlocks (fromBlocks g.toBlocks₁₁ 0 0 1) (fromBlocks g.toBlocks₁₂ 0 0 0)
    (fromBlocks g.toBlocks₂₁ 0 0 0) (fromBlocks g.toBlocks₂₂ 0 0 1)

def JacobiCuspidal {s r : ℕ} (N : ℕ)
    (a : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℚ → ℂ)
    (M : Square (Fin r) ℚ) : Prop :=
  ∀ g ∈ symplecticGroup (Fin s) ℚ, ∀ T, (N : ℚ) • T.toBlocks₂₂ = M →
    a (embedded (r := r) g) T ≠ 0 → T.PosDef

def SameIndexClass {r : ℕ} (A B : Square (Fin r) ℚ) : Prop :=
  ∃ U : Square (Fin r) ℤ, IsUnit U.det ∧
    B = (U.map (Int.cast : ℤ → ℚ))ᵀ * A * U.map (Int.cast : ℤ → ℚ)

theorem main :
    ∀ (s r N k : ℕ), 0 < s → 0 < r → 0 < N → 0 < k →
      ∀ (Γ : Subgroup (symplecticGroup (Genus s r) ℤ)), integralSymplectic N Γ →
      ∀ (j : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℂ → ℂ)
        (F : Square (Genus s r) ℂ → ℂ)
        (a : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℚ → ℂ),
        IsModularForm N k Γ j F a →
        (∃ E : Finset (Square (Fin r) ℚ), ∀ M, HalfIntegral M →
          (∀ B ∈ E, ¬ SameIndexClass B M) → JacobiCuspidal N a M) →
        SiegelCuspidal a := by
  sorry

end OMA.S_arxiv_2407_15222
