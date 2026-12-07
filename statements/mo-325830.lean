import Mathlib

/-!
# Gram matrix determinant in dimension 4 and E₈: the root-sum expansion

Source: https://mathoverflow.net/questions/325830, question body (Daniil Rudenko, 2019; revision 3
of 2019-03-31, which replaced `e_L, e_A` by `e_7, e_8` after a comment). The question expands the
Gram determinant
`G_T = det [[1, -cos α₁, -cos α₂, -cos α₃], [-cos α₁, 1, -cos α₆, -cos α₅],`
`[-cos α₂, -cos α₆, 1, -cos α₄], [-cos α₃, -cos α₅, -cos α₄, 1]]`
"by opening all brackets" and writing each cosine through exponentials, and says one gets
`G_T = -(1/8) ∑_{r·e₇ = 0} (-1)^{r·e₈} χ(r) + (1/16) ∑_{r·e₈ ≠ 0, r·e₇ ≠ 0} χ(2r) - 1`,
where `r` runs over the roots of `E₈`, `e₁, …, e₈` are "some pairwise orthogonal roots" and `χ` is
"a character, defined by the rule `χ(2eᵢ) = e^{2iαᵢ}` for `i ≤ 6`, `χ(2e₇) = χ(2e₈) = 1`". It then
asks: "Is there a Lie algebra explanation of that? Do there exist any similar identities for other
root systems?"
Credit: @yhay81

Formalization notes.

* What is stated. The two questions ask for an explanation and for "similar identities"; neither
  has a fixed yes/no target, so neither is stated. `main` states the closed mathematical claim of
  the post, the displayed `E₈` root-sum formula for `G_T`, with three misprints corrected (next
  item). An earlier version of this file stated only the expansion step `cos α = (e^α + e^{-α})/2`
  as printed; that is false for real `α` (an `i` is missing) and was disproved at `α = π`.
* Corrections, all following the asker's own later paper (D. Rudenko, "Rational elliptic surfaces
  and the trigonometry of tetrahedra", arXiv:1908.01141, Invent. Math. 227 (2022) 211–246,
  Lemma 2.8 in arXiv v2, which states this expansion with `L̃(e_{ij}/2)` in the matrix and the
  coefficient `1/2⁶` on the `L̃(2r)` sum):
  (1) `cos α = (e^{iα} + e^{-iα})/2` (Euler); here `G_T` uses `Real.cos` directly.
  (2) The rule is `χ(eᵢ) = e^{2iαᵢ}` (for `i ≤ 6`) and `χ(e₇) = χ(e₈) = 1`, not `χ(2eᵢ) = …`.
      With the printed rule `χ(eᵢ) = ±e^{iαᵢ}`, the roots `(±e_a ± e_b ± e_c ± e_d)/2` contribute
      half-angle terms `e^{i(±α_a ± …)/2}`, which do not occur in `G_T`, so no character satisfying
      the printed rule gives the formula.
  (3) The coefficient of the second sum is `1/64`, not `1/16`.
  An exact Laurent-polynomial computation (writing `aᵢ = e^{iαᵢ}`) confirms the corrected identity
  and shows that the coefficient `1/16` fails for every admissible character.
* "Some pairwise orthogonal roots" is read as `∃ e`: the formula depends on how the eight roots are
  labelled (they carry the structure of an affine 3-space over `𝔽₂` whose planes `P` are the sets
  with `(∑_{p ∈ P} p)/2` a root), and the post leaves the labelling implicit. A witness is
  `e₁, …, e₈ = (ε₁ - ε₂), (ε₃ + ε₄), (ε₅ + ε₆), (ε₇ + ε₈), (ε₅ - ε₆), (ε₃ - ε₄), (ε₇ - ε₈),
  (ε₁ + ε₂)` in the coordinates below.
* "A character" is read as `∃ χ`. The rule fixes `χ` only on the sublattice spanned by the `eᵢ`,
  which has index `16` in `E₈`; the formula holds for some of the extensions and fails for others
  (for the `-cos` matrix of the post one may take `χ(eᵢ/2) = -e^{iαᵢ}`). Every character of the
  `E₈` lattice is the restriction of a character `w ↦ ∏ b_k^{w_k}` of the lattice `(½ℤ)⁸` that
  contains it, because `ℂˣ` is divisible; so `∃ b` below is the same as `∃ χ`.
* Coordinates. `E₈` is the even coordinate system: vectors of `ℝ⁸` whose coordinates are all in
  `ℤ` or all in `ℤ + ½`, with even coordinate sum; the roots are its 240 vectors of squared length
  `2`. A vector `v` is stored in doubled coordinates `w = 2v : Fin 8 → ℤ`, so `r · e` is
  `(∑ w_k w'_k) / 4`, an exact division on the lattice. A root has `|w_k| ≤ 2`, so the roots are
  found among `w ∈ {-2, …, 2}⁸`.
* Status. The corrected identity is a published result (Rudenko, Lemma 2.8), a finite polynomial
  identity; it is a premise of the question, not the question itself.
-/

namespace OMA.S_mo_325830

open Complex

/-- A vector `v` of `ℝ⁸` in doubled coordinates: `w : Vec` stands for `v = w / 2`. -/
abbrev Vec := Fin 8 → ℤ

/-- `w / 2` lies in the `E₈` lattice: all coordinates of `w / 2` are integers, or all are in
`ℤ + ½`, and their sum is even. -/
def InE8 (w : Vec) : Prop :=
  ((∀ k, Even (w k)) ∨ (∀ k, Odd (w k))) ∧ (4 : ℤ) ∣ ∑ k, w k

/-- `w / 2` is a root of `E₈`: a lattice vector of squared length `2`. -/
def IsRoot (w : Vec) : Prop :=
  InE8 w ∧ ∑ k, w k ^ 2 = 8

instance : DecidablePred IsRoot := fun w => by
  unfold IsRoot InE8; infer_instance

/-- The inner product `⟨w / 2, w' / 2⟩ = (∑ w_k w'_k) / 4` (exact on the `E₈` lattice). -/
def ip (w w' : Vec) : ℤ :=
  (∑ k, w k * w' k) / 4

/-- The 240 roots of `E₈` (doubled coordinates). -/
def roots : Finset Vec :=
  (Fintype.piFinset fun _ => ({-2, -1, 0, 1, 2} : Finset ℤ)).filter IsRoot

/-- The character `w / 2 ↦ ∏ b_k ^ {w_k}` of the lattice `(½ℤ)⁸`. -/
noncomputable def chi (b : Fin 8 → ℂ) (w : Vec) : ℂ :=
  ∏ k, b k ^ w k

/-- The Gram matrix of the question, with the entries `-cos αᵢ` placed as printed
(`α₁, …, α₆` are `α 0, …, α 5`). -/
noncomputable def gram (α : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -Real.cos (α 0), -Real.cos (α 1), -Real.cos (α 2);
     -Real.cos (α 0), 1, -Real.cos (α 5), -Real.cos (α 4);
     -Real.cos (α 1), -Real.cos (α 5), 1, -Real.cos (α 3);
     -Real.cos (α 2), -Real.cos (α 4), -Real.cos (α 3), 1]

/-- The right-hand side `-(1/8) ∑_{r·e₇ = 0} (-1)^{r·e₈} χ(r) + (1/64) ∑_{r·e₈ ≠ 0, r·e₇ ≠ 0} χ(2r) - 1`
(`e₁, …, e₈` are `e 0, …, e 7`). -/
noncomputable def rootSum (e : Fin 8 → Vec) (b : Fin 8 → ℂ) : ℂ :=
  -(1 / 8) * ∑ r ∈ roots.filter (fun r => ip r (e 6) = 0), (-1 : ℂ) ^ ip r (e 7) * chi b r
    + (1 / 64) * ∑ r ∈ roots.filter (fun r => ip r (e 7) ≠ 0 ∧ ip r (e 6) ≠ 0), chi b (2 • r)
    - 1

/-- The `E₈` root-sum formula for the `4 × 4` Gram determinant (corrected as in the notes): for
some eight pairwise orthogonal roots `e₁, …, e₈` and all real `α₁, …, α₆`, some character `χ` with
`χ(eᵢ) = e^{2iαᵢ}` (`i ≤ 6`) and `χ(e₇) = χ(e₈) = 1` satisfies
`G_T = -(1/8) ∑_{r·e₇ = 0} (-1)^{r·e₈} χ(r) + (1/64) ∑_{r·e₈ ≠ 0, r·e₇ ≠ 0} χ(2r) - 1`. -/
theorem main :
    ∃ e : Fin 8 → Vec, (∀ i, IsRoot (e i)) ∧ (∀ i j, i ≠ j → ip (e i) (e j) = 0) ∧
      ∀ α : Fin 6 → ℝ, ∃ b : Fin 8 → ℂ, (∀ k, b k ≠ 0) ∧
        (∀ j : Fin 6, chi b (e (Fin.castLE (by norm_num) j)) = exp (2 * α j * I)) ∧
        chi b (e 6) = 1 ∧ chi b (e 7) = 1 ∧
        ((gram α).det : ℂ) = rootSum e b := by
  sorry

end OMA.S_mo_325830
