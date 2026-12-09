import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# `SL₂(ℂ)` meets `a^k = c^k = d^k = 1` in exactly `k³` points

Source: https://mathoverflow.net/questions/314853 (H. A. Helfgott, "Degree of the graph of the
product map", 2018). The question: for a linear algebraic group `G < GL_n ⊂ M_n ≅ 𝔸^{n²}` over an
algebraically closed field (closed in `M_n`, per a comment), let
`V = {(g₁, g₂, g₁g₂) : g₁, g₂ ∈ G}`. The post says `deg V ≤ 2^{n²}` "by Bézout", that "a
variation of the same argument should give a bound of `≤ 2^{dim G}`", and asks: "What is the
true order of `deg(V)`?" No answers. That last sentence names no parameter and no conjectured
value, so it has no closed yes/no target, and it is not stated here.

What is stated here is a count from a comment by Will Sawin (2019-11-24): for `SL₂` embedded by
the `k`-th symmetric power, "`a^k`, `c^k` and `d^k` are all entries ... Setting these equal to 1
is a codimension 3 linear subspace which intersects `SL₂` in `k³` distinct points, as for each
tuple `a, c, d` with `c` nonzero, `b` is uniquely determined by `a, c, d` via `ad − bc = 1`. This
shows the degree is at least `k³`". The asker agreed in the next comment ("that shows that the
degree of `V` itself is `≥ k³`"). Since `dim SL₂ = 3`, this refutes the post's `≤ 2^{dim G}`
bound for `k ≥ 3`, so the closed claim in the post is already answered on the page (negatively).

Remarks (informal, not Lean-checked):
* The count below is in `SL₂` itself. For even `k`, `g` and `-g` satisfy the same conditions and
  have the same `k`-th symmetric power, so the image in `GL_{k+1}` has `k³/2` such points (for odd
  `k`, `k³`). The lower bound still grows like `k³`.
* The post's `deg V ≤ 2^{n²}` holds for `G = GL_n`, but not for every closed `G`: for the finite
  group `G = μ_m ⊂ GL_1`, `V` is `m²` points. With the bound
  `deg f(W) ≤ deg W · mdeg(f)^{dim f(W)}` (Bajpai–Dona–Helfgott, arXiv:2308.09197, Lemma 2.3)
  applied to `(x, y) ↦ (x, y, xy)` on `G × G`, together with the linear projection `V → G × G`,
  one gets `deg(G)² ≤ deg V ≤ deg(G)² · 4^{dim G}`. So up to a factor `4^{dim G}`, `deg V` is of the
  order of `deg(G)²`; Sawin's example works because `deg(Sym^k SL₂)` grows like `k³`.

Conventions: `g = !![a, b; c, d] ∈ SL₂(ℂ)` is `Matrix.SpecialLinearGroup (Fin 2) ℂ`, with
`a = g 0 0`, `b = g 0 1`, `c = g 1 0`, `d = g 1 1`.

Stated here: for every `k ≥ 1`, the set of `g ∈ SL₂(ℂ)` with `a^k = c^k = d^k = 1` has exactly
`k³` elements.

Credit: @yhay81

Not stated here: the symmetric-power embedding and the degree of the graph of the product map
(the question's main ask), and the comment's lower bound derived from this count. Mathlib has no
degree of affine varieties, and the open-ended "true order" has no fixed target.
-/

namespace OMA.S_mo_314853

theorem main : ∀ k : ℕ, 1 ≤ k →
    Nat.card {g : Matrix.SpecialLinearGroup (Fin 2) ℂ //
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ k = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ^ k = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ k = 1} = k ^ 3 := by
  sorry

end OMA.S_mo_314853
