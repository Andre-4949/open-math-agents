import Mathlib

/-!
# The block maps S_{2^k} → S_{2^{k+1}} land in the even permutations

Source: https://mathoverflow.net/questions/434874 ("Colimits of symmetric groups", Ulrich Pennig,
2022-11-18), a comment (score 3, Mark Wildon) on the question. The question fixes n and considers
the block maps φ_k : S_{n^k} → S_{n^{k+1}}, σ ↦ (σ, ..., σ), the block permutation of a set with
n^{k+1} elements, and their colimit. It asks (revision 2, the latest):

  "Q1: Does the colimit with respect to these maps have a name under which it has been studied
  before?"

  "Q2: How is the above colimit from Q1 related to the groupoid of finite sets with cardinality
  n^k for some k and monoidal structure given by the cartesian product?"

The comment ("One tiny observation") observes that when n = 2 the image of each map φ_k is a
group of even permutations (and deduces that the only homomorphism from the colimit to {+1, -1}
is trivial). This file formalizes that comment, not Q1 or Q2.

Conventions: S_N is Equiv.Perm (Fin N). The n^{k+1} points are identified with n blocks of n^k
points, Fin n × Fin (n^k) ≃ Fin (n * n^k) = Fin (n^{k+1}) (finProdFinEquiv, then finCongr), and
φ_k σ acts as σ on every block (Equiv.prodCongr (Equiv.refl (Fin n)) σ, transported along that
identification). Stated: the sign of φ_k σ is (sign σ)^n for every n, and for n = 2 it is 1,
i.e. every φ_k σ is even.

Credit: @yhay81

Concretely, φ_k σ sends x ∈ Fin (n^{k+1}) to σ (x mod n^k) + n^k * (x / n^k): it is the
restriction to [0, n^{k+1}) of the n^k-periodic permutation of ℤ defined by σ.

Not stated: the deduction about homomorphisms from the colimit to {+1, -1}, and the question's
own Q1 and Q2. Neither has a closed yes/no target, and both are answered on the page:
- Q1 is a literature question. A comment (user43326) points to McDuff–Segal, "Homology fibrations
  and the 'group-completion' theorem", Invent. Math. 31 (1976) 279–284, Example (iv), p. 283:
  for n = p prime, Π = lim Σ_{p^k} "is the group of periodic permutations of ℤ whose period is a
  power of p" (studied by Tornehave and Snaith, p. 284). The same groups for general sequences of
  sizes are "direct limits of symmetric groups with strictly diagonal embeddings"
  (Kroshko–Sushchansky, Arch. Math. 71 (1998) 173–182; Nessonov–Ngo, arXiv:2206.01964).
- Q2 asks "how is it related", which is open-ended. Its standard answer is the same Example (iv):
  for M = ∐_k BΣ_{p^k} under the cartesian product, M_∞ ≃ ℤ × BΠ, and the group completion is
  ΩBM ≃ ℤ × Q[p^{-1}], where Q is a component of Ω^∞S^∞ and M_∞ → ΩBM is a homology
  equivalence. The asker replied that the reference "answers Q2 for prime n as well". This is a
  known 1976 result in homotopy theory, and Mathlib has none of its ingredients (classifying spaces
  of groups as spaces, the plus construction, group completion of topological monoids, Ω^∞S^∞).
-/

namespace OMA.S_mo_434874

open Equiv

/-- The n^{k+1} points as n blocks of n^k points. -/
def blockEquiv (n k : ℕ) : Fin n × Fin (n ^ k) ≃ Fin (n ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' n k).symm)

/-- The block map φ_k : S_{n^k} → S_{n^{k+1}}, σ ↦ (σ, ..., σ). -/
def phi (n k : ℕ) (σ : Perm (Fin (n ^ k))) : Perm (Fin (n ^ (k + 1))) :=
  (blockEquiv n k).permCongr (prodCongr (Equiv.refl (Fin n)) σ)

theorem main :
    (∀ (n k : ℕ) (σ : Perm (Fin (n ^ k))), Perm.sign (phi n k σ) = Perm.sign σ ^ n) ∧
    ∀ (k : ℕ) (σ : Perm (Fin (2 ^ k))), Perm.sign (phi 2 k σ) = 1 := by
  sorry

end OMA.S_mo_434874
