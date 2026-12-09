import Mathlib

/-!
# A complete metrizable vector space of countable dimension is finite-dimensional

Source: https://mathoverflow.net/questions/436010 ("Fréchet and DF spaces", asked 2022-12-06;
three revisions, only typo and tag edits; no answers). The question reads in full: "Is there a
canonical way to make a DF-space Fréchet while keeping the same vectorial structure? Or the
converse? I've been looking in the classical books for locally convex spaces but haven't found
anything."

What this file states is not that question but the key fact of one comment on it (Robert Furber):
"The DF space φ of finitely-supported ℝ-valued sequences has countably-infinite Hamel dimension,
but the Hamel dimension of an infinite-dimensional Fréchet space E is uncountable (if dim(E) were
countable we could express E as the countable union of finite-dimensional subspaces, which are
closed sets with empty interior, contradicting the Baire category theorem). So φ is not linearly
isomorphic to any Fréchet space, even discontinuously."

Stated here for real topological vector spaces whose topology comes from a complete metric
(`MetricSpace E`, `CompleteSpace E`, with continuous addition and scalar multiplication); every
Fréchet space is of this kind (it has a compatible complete metric), so the class is wider than
the Fréchet spaces and the statement is at least as strong as the comment's:
1. if E is spanned by a sequence b : ℕ → E (countable Hamel dimension), then E is
   finite-dimensional;
2. hence there is no linear isomorphism (not necessarily continuous) from φ = `ℕ →₀ ℝ` onto
   such a space.

Relation to the question (why the question itself is not stated). "Is there a canonical way"
asks for a construction, and the post fixes no property that would make one canonical, so it has
no closed yes/no target. Its two existence readings are settled, one on the page and one trivially:
* DF → Fréchet, "does every DF space admit a Fréchet topology on the same vector space?": no.
  φ with its usual (finest locally convex, LB) topology is a DF space, and part 2 says that no
  complete metrizable vector topology at all exists on its vector space. So part 2 is the
  decisive half of the negative answer; only the standard fact "φ is DF" is missing, because
  Mathlib has no notion of DF space.
* Fréchet → DF, "does every Fréchet space admit a DF topology on the same vector space?": yes,
  but trivially and not canonically: every real vector space carries a norm (the ℓ¹ norm of the
  coordinates in a Hamel basis), and every normed space is a DF space (the balls of radius n are
  a fundamental sequence of bounded sets, and metrizable locally convex spaces are
  quasibarrelled). Such a norm has nothing to do with the Fréchet topology.
The other comments: klempner notes that the two classes meet only in the Banach spaces (a
Fréchet DF space is normable); Jochen Wengenroth adds that separable Fréchet and DF spaces have
the same algebraic dimension and can be made algebraically isomorphic, but the two topologies are
then incomparable (closed graph theorem), and concludes "Do not try to make a Fréchet space DF."
The canonical passage between the two classes in the classical literature is the strong dual
(Grothendieck), which does not keep the underlying vector space.

Credit: @yhay81

Not stated: the DF property of φ, the other comments, and the question itself (see above).
-/

namespace OMA.S_mo_436010

theorem main :
    (∀ (E : Type) [MetricSpace E] [CompleteSpace E] [AddCommGroup E] [Module ℝ E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (b : ℕ → E),
        Submodule.span ℝ (Set.range b) = ⊤ → FiniteDimensional ℝ E) ∧
    (∀ (E : Type) [MetricSpace E] [CompleteSpace E] [AddCommGroup E] [Module ℝ E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E],
        IsEmpty ((ℕ →₀ ℝ) ≃ₗ[ℝ] E)) := by
  sorry

end OMA.S_mo_436010
