import Mathlib

/-!
# About Tarski number 7

Source: https://mathoverflow.net/questions/369917 (MSMalekan, 23 August 2020, CC BY-SA 4.0).

Question: "Recall that a group `G` admits a `(m+n)`-paradoxical decomposition if there exist
positive integers `m` and `n`, a partition `{P_1,…,P_m,Q_1,…,Q_n}` of `G` and elements
`x_i, y_j` of `G` such that `G = ⋃_{i=1}^m x_i P_i = ⋃_{j=1}^n y_j Q_j`. The minimal possible
value of `m + n` in a paradoxical decomposition of `G` is the Tarski number of `G`. Let the
Tarski number of a group be 7. Does this group admit (2+5)-paradoxical decomposition,
(3+4)-paradoxical decomposition or both?"

`main` states the (3+4) half of this question: every group with Tarski number 7 admits a
(3+4)-paradoxical decomposition. The (2+5) half is a separate yes/no question (see the notes).

Formalization notes:
* `P G m n` is the definition from the post, with left translations as written there. A
  partition has non-empty, pairwise disjoint pieces covering `G`. The post writes `y_j Q_i`;
  this is read as `y_j Q_j`. At the minimum `m + n = 7`, non-emptiness costs nothing: an empty
  piece could be dropped, which would give a decomposition with 6 pieces.
* `HasTarskiNumberSeven G` says that 7 is the least `m + n` with `P G m n`. Since `G` is
  non-empty, `P G 0 n` and `P G m 0` are false, so `m` and `n` are positive as in the post.
* Why not a disjunction. Each half of a decomposition has at least 2 pieces (a single translate
  `x P` equals `G` only if `P = G`, leaving the other half empty). Swapping the halves turns
  `P G m n` into `P G n m`. So a group with Tarski number 7 always has a (2+5) or a (3+4)
  decomposition, and `P G 2 5 ∨ P G 3 4` is automatic. The earlier version of this file stated
  exactly that disjunction, and its proof is the argument above. What the post asks is which
  of the two occurs. That is two yes/no questions:
  (A) does every group with Tarski number 7 admit a (3+4)-paradoxical decomposition? and
  (B) does every group with Tarski number 7 admit a (2+5)-paradoxical decomposition?
  "Both" is (A) and (B) together. One `main` can carry only one of them. A proof or disproof of
  a conjunction or disjunction would not tell which case occurs, so the two are kept apart.
  This file states (A).
* Why (A) is the one kept here. Ershov, Golan and Sapir (The Tarski numbers of groups, Adv.
  Math. 2015, arXiv:1401.2202, Lemma 4.1(b)) show that the translating elements of each half
  generate an infinite subgroup. For a half with two pieces, `x₁P₁ ∪ x₂P₂ = G` gives
  `P₁ ∪ (x₁⁻¹x₂)P₂ = G`, so `x₁⁻¹x₂` has infinite order. Hence a torsion group has no (2+n)
  decomposition at all (the minimum of `min m n`, their "Tarski half number" in §5.3.2, is at
  least 3). A torsion group with Tarski number 7 would therefore admit (3+4) and not (2+5).
  So (B) would imply that no torsion group has Tarski number 7, while (A) has no such
  known obstruction.
* As the asker notes in a comment on the post, it is open whether any group has Tarski number 7.
  If none exists, `main` holds vacuously. This is part of the question as asked, not an
  artifact of the formalization.
-/

namespace OMA.S_mo_369917

open scoped Pointwise

/-- `G` has an `(m+n)`-paradoxical decomposition: a partition of `G` into non-empty pieces
`A (inl i)` (`i < m`) and `A (inr j)` (`j < n`), and elements `x i`, `y j`, such that the left
translates `x i • A (inl i)` cover `G` and the left translates `y j • A (inr j)` cover `G`. -/
def P (G : Type*) [Group G] (m n : ℕ) : Prop :=
  ∃ (A : Fin m ⊕ Fin n → Set G) (x : Fin m → G) (y : Fin n → G),
    (∀ k, (A k).Nonempty) ∧ Set.univ.PairwiseDisjoint A ∧
    (⋃ k, A k) = Set.univ ∧
    (⋃ i, (x i) • A (Sum.inl i)) = Set.univ ∧
    (⋃ j, (y j) • A (Sum.inr j)) = Set.univ

/-- The Tarski number of `G` is 7: some paradoxical decomposition has `m + n = 7` pieces, and
none has fewer. -/
def HasTarskiNumberSeven (G : Type*) [Group G] : Prop :=
  (∃ m n : ℕ, m + n = 7 ∧ P G m n) ∧
    ∀ m n : ℕ, P G m n → 7 ≤ m + n

/-- Every group with Tarski number 7 admits a (3+4)-paradoxical decomposition. -/
theorem main : ∀ (G : Type*) [Group G], HasTarskiNumberSeven G → P G 3 4 := by
  sorry

end OMA.S_mo_369917
