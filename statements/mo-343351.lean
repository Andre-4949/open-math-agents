import Mathlib

/-!
# Finite abelian groups of cyclicality index 3

Source: https://mathoverflow.net/questions/343351, question body (2019-10-07, never edited; no
answers). The cyclicality index of a group is `CI(G) = 1` if `G` is cyclic and
`CI(G) = max_{H < G} CI(H) + 1` otherwise, with `H` ranging over the proper subgroups. The body
recalls the finite groups with `CI(G) = 2` (Miller–Moreno: the minimal non-cyclic groups), asks
"But what can be told about finite groups `G`, such that `CI(G) = 3`?", and makes one explicit
claim about them: "By the classification of finite abelian groups, one can see, that if `G` is
abelian, it should be either `C_p × C_p × C_p` or `C_p × C_{pq}` or `C_p × C_{p^2}`, where `p`
and `q` are distinct primes." It closes with "Is there a way to fully classify all finite groups
`G`, such that `CI(G) = 3`?".

Stated here: the body's claim about the abelian case, as an iff: a finite abelian group has
`CI = 3` exactly when it is isomorphic to `C_p × C_p × C_p`, `C_p × C_{pq}` or `C_p × C_{p²}` for
distinct primes `p, q`.

Formalization notes.
- `CILe n G` means `CI(G) ≤ n`: `CI(G) ≤ n + 1` iff `G` is cyclic (then `CI(G) = 1`) or every
  proper subgroup has `CI ≤ n` (then `max_{H < G} CI(H) + 1 ≤ n + 1`). For finite `G` the
  recursion is well founded, the max is over a nonempty set (the trivial subgroup is proper when
  `G` is non-cyclic), and `CI(G) = 3` iff `CILe 3 G ∧ ¬ CILe 2 G`. Subgroups are coerced to types
  so that `CILe` applies to them recursively.
- "If `G` is abelian [with `CI(G) = 3`], it should be ..." is the forward direction; the backward
  direction (the three families do have `CI = 3`) is implicit in "classify" and is also true, so
  the iff is stated. `q` is only used by the middle family; it is quantified jointly for brevity
  (a prime `q ≠ p` always exists, so this changes nothing).
- `C_n` is `Multiplicative (ZMod n)`, and "is" means "is isomorphic to" (`≃*`).
- An earlier version of this file stated the background list's class 3 as printed, with
  `r ≡ 1 (mod p)`; that is a slip for `r ≢ 1 (mod p)` (with `r ≡ 1` the presented group is the
  cyclic group `C_p × C_{q^m}`), and it was refuted on that slip alone.

Not stated here.
- The main ask, "is there a way to fully classify all finite groups with `CI(G) = 3`?", has no
  fixed yes/no target: every class of groups is "classified" by its own definition. A full
  classification of the finite groups all of whose second maximal subgroups are cyclic, which is
  the condition `CI(G) ≤ 3`, is announced by L. Ma, W. Meng, W. Ma, "Finite groups whose all second
  maximal subgroups are cyclic", Open Math. 15 (2017) 611–615, doi:10.1515/math-2017-0054.
- The body's non-abelian examples (dihedral groups of order `2pq` and `2p²` have `CI = 3`) and
  the corrected Miller–Moreno list for `CI = 2`.
-/

namespace OMA.S_mo_343351

universe u

/-- `CILe n G`: the cyclicality index of `G` is at most `n`. -/
def CILe : ℕ → (G : Type u) → [Group G] → Prop
  | 0, _, _ => False
  | n + 1, G, _ => IsCyclic G ∨ ∀ H : Subgroup G, H ≠ ⊤ → CILe n H

theorem main : ∀ (G : Type) [CommGroup G] [Finite G],
    (CILe 3 G ∧ ¬ CILe 2 G) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (Nonempty (G ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) ∨
          Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p * q))) ∨
          Nonempty (G ≃* Multiplicative (ZMod p × ZMod (p ^ 2)))) := by
  sorry

end OMA.S_mo_343351
