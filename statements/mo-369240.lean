import Mathlib

/-!
# Avoiding several three-variable equations individually in `𝔽_q^n`

Source: https://mathoverflow.net/questions/369240 (Ivan Meir, 15 August 2020).

Question: Ellenberg and Gijswijt showed that if `S ⊆ 𝔽_q^n` contains no non-trivial solution of
one equation `a₁x₁ + a₂x₂ + a₃x₃ = 0` with `a₁ + a₂ + a₃ = 0`, then `|S| < cⁿ` for some `c < q`.
"How do the above bounds for |S| improve if we add additional equations and ask that all of them
individually have no solutions?" The equations `a_{i1}x₁ + a_{i2}x₂ + a_{i3}x₃ = 0`
(`1 ≤ i ≤ m`) have `a_{i1} + a_{i2} + a_{i3} = 0`, all `a_{ij} ≠ 0`, and are distinct up to
multiplication by a constant. "Any guesses, heuristics, plausible conjectures are welcome."

The post gives no precise conjecture. `main` states its yes/no core: adding an equation that
imposes a genuinely new condition strictly lowers the exponential growth constant of the
largest admissible sets. The quantitative part ("how large can `|S|` be") is not formalized.

Formalization notes:
* Non-trivial solution: `x₁, x₂, x₃ ∈ S`, not all equal. Since the coefficients are non-zero and
  sum to zero, two equal entries force the third to be equal too, so this is the same as
  pairwise distinct entries.
* "Distinct up to multiplication by a constant" is not enough for a new condition. The
  avoidance condition is symmetric in `x₁, x₂, x₃`, because only membership in `S` matters. So
  permuting the coefficients of an equation gives an equation that is different up to scaling
  but excludes exactly the same sets. For example, over `𝔽₁₁` the normalized equations
  `x₃ = (1 - t)x₁ + t x₂` for `t ∈ {3, 4, 5, 7, 8, 9}` all exclude the same sets (the earlier
  version of this file proved this). Read literally, then, the bounds need not improve at all.
  `main` therefore requires the added equation to be inequivalent, under scaling and permuting
  the variables, to every equation already present.
* `maxSize F E n` is the largest size of a subset of `F^n` avoiding every equation in `E`.
  `growth F E` is `sup_{n ≥ 1} maxSize F E n ^ (1/n)`. Taking products of admissible sets shows
  that `maxSize` is supermultiplicative in `n`. By Fekete's lemma this supremum is therefore also
  `lim_n maxSize F E n ^ (1/n)`, the best constant `c` with `|S| ≤ c^{n + o(n)}`. It lies in
  `[2, q]`, so the supremum in `ℝ` is of a bounded family.
* `E₁` is non-empty: the question is about adding equations to at least one. For `E₁ = ∅` the
  inequality is the Ellenberg–Gijswijt theorem.
-/

namespace OMA.S_mo_369240

open scoped Classical

/-- An equation `a₀x₀ + a₁x₁ + a₂x₂ = 0` with non-zero coefficients summing to zero. -/
structure Eqn (F : Type) [Field F] where
  a : Fin 3 → F
  ne_zero : ∀ i, a i ≠ 0
  sum_zero : a 0 + a 1 + a 2 = 0

/-- `S` contains a non-trivial solution of `e`: three points of `S`, not all equal, with
`a₀x₀ + a₁x₁ + a₂x₂ = 0`. -/
def HasSolution {F : Type} [Field F] {n : ℕ} (e : Eqn F) (S : Finset (Fin n → F)) : Prop :=
  ∃ x : Fin 3 → Fin n → F, (∀ i, x i ∈ S) ∧ ¬ (x 0 = x 1 ∧ x 1 = x 2) ∧
    e.a 0 • x 0 + e.a 1 • x 1 + e.a 2 • x 2 = 0

/-- `S` contains no non-trivial solution of any equation of `E`. -/
def Avoids {F : Type} [Field F] {n : ℕ} (E : Set (Eqn F)) (S : Finset (Fin n → F)) : Prop :=
  ∀ e ∈ E, ¬ HasSolution e S

/-- The largest size of a subset of `F^n` avoiding every equation of `E`. -/
noncomputable def maxSize (F : Type) [Field F] [Fintype F] (E : Set (Eqn F)) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → F))).filter (Avoids E)).sup Finset.card

/-- The exponential growth constant `sup_{n ≥ 1} maxSize F E n ^ (1/n)`. -/
noncomputable def growth (F : Type) [Field F] [Fintype F] (E : Set (Eqn F)) : ℝ :=
  ⨆ n : ℕ, ((maxSize F E (n + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (n + 1))

/-- `e'` is `e` up to a non-zero scalar and a permutation of the three variables. -/
def Equivalent {F : Type} [Field F] (e e' : Eqn F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ i, e'.a i = c * e.a (σ i)

/-- Adding an equation that is inequivalent to every equation already present strictly lowers
the exponential growth constant. -/
theorem main : ∀ (F : Type) [Field F] [Fintype F] (E₁ E₂ : Set (Eqn F)) (e : Eqn F),
    E₁.Nonempty → E₁ ⊆ E₂ → e ∈ E₂ → (∀ e₁ ∈ E₁, ¬ Equivalent e₁ e) →
    growth F E₂ < growth F E₁ := by
  sorry

end OMA.S_mo_369240
