import Mathlib

/-!
# Erdős Problem 662

Source: https://www.erdosproblems.com/662
Credit: @Digital-ZEL

The source is explicitly flagged as ambiguous: the page's commentary says "this does not make
sense as written; there must be at least one typo. Suggestions about what this problem intends
are welcome." (T. F. Bloom). This file states the LITERAL text, not an intended reading; no
published source uses this reading, and it is not an open problem.

* `f t` is the number of triangular-lattice points whose distance from a fixed lattice point is
  positive and at most `t` (cumulative count). This reproduces the source's `f 1 = 6` and
  `f (√3) = 12`. The shells have squared norms 1, 3, 4, 7, 9, … with 6, 6, 6, 12, 6, … points,
  so `f 2 = 18`, `f (√7) = 30` and `f 3 = 36`; a strict count below `3` gives `30`. The page's
  "`f(3) = 18`" matches no count at `3`; it equals the cumulative count at `2`, the third lattice
  distance.
* "the number of distances `d(x_i,x_j) ≤ t`" is read as the number of unordered pairs `{i,j}`
  with that property, compared directly with `f t`, as the page's text does. This total grows
  linearly in `n` (e.g. `n` collinear points at spacing `1` give `n - 1` pairs at distance `1`,
  and an `m × m` rhombus of the triangular lattice gives `3m² - 4m + 1`), while `f t` does not
  depend on `n`; so the statement is false for every `t ≥ 1` for trivial reasons. This is the
  "nonsense as written" that the source page warns about, and a refutation of this file does not
  settle any intended reading of Problem 662.

Coherent repairs, none of which is an open problem (not formalized here):
* Average degree, `2 E_t(X) ≤ f(t) · |X|` for large `1`-separated `X`: true for `1 ≤ t < √2`
  (short-pair graph is plane, so `E_t ≤ 3n - 6`), false for `√2 ≤ t < √3` (square grid has
  average degree → 8 > 6 = f t). See the note linked from the forum thread,
  https://www.ulam.ai/research/erdos662.pdf.
* Per-point degree `≤ f t`: false for `t > 1/(2 sin(π/7)) ≈ 1.152` (centre of a unit-side regular
  heptagon has 7 neighbours), same note.
* Density (points per unit area, as in the forum comments): Thue / Fejes Tóth (1942).
* Two smallest distinct distances, `m₁ + m₂ ≤ 6n`: Vesztergombi, Studia Sci. Math. Hungar. 22
  (1987) 95–101, stated there as suggested by Erdős; refined by Csizmadia, Discrete Math. 194
  (1999) 67–86, doi:10.1016/S0012-365X(98)00116-2.
-/

namespace OMA.S_erdos_662

/-- The sixth root of unity `exp (π i / 3) = 1/2 + (√3/2) i`. -/
noncomputable def omega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The triangular lattice with minimal distance `1`, as a subset of the plane. -/
def triangularLattice : Set ℂ := {z | ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * omega}

/-- `f t`: the number of points of the triangular lattice at positive distance at most `t`
from a fixed lattice point. -/
noncomputable def f (t : ℝ) : ℕ :=
  {z : ℂ | z ∈ triangularLattice ∧ 0 < dist z (0 : ℂ) ∧ dist z (0 : ℂ) ≤ t}.ncard

/-- The literal text of Erdős Problem 662 (Erdős–Lovász–Vesztergombi, [Er97e, p. 532]): for every
`t`, any sufficiently large set of points in the plane whose pairwise distances are at least `1`
has at most `f t` unordered pairs at distance at most `t`. Known to be false as written (see the
module docstring); this is not a theorem of Erdős–Lovász–Vesztergombi. -/
theorem main :
    ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : Fin n → ℂ,
      (∀ i j : Fin n, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2 ∧ dist (x p.1) (x p.2) ≤ t)).card ≤ f t := by
  sorry

end OMA.S_erdos_662
