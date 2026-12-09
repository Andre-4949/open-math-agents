import Mathlib
/-! # Extending metrics from the open cylinder to the three-torus
Source: https://mathoverflow.net/questions/299499 (Junior Soares, May 2018)

Question. On `M = 𝕋² × (-π, π)` (with `𝕋² = S^R × S^r`, `R > r > 0`, and `a > R + r`) take the metric
`g = r² dx² + (R + r cos x)² dy² + θ(x,y,z)² dz²` with `θ : (-π,π)³ → ℝ₊`. The asker proposes, as the torus
analogue of the "cylinder to sphere rule", the "Reformulation": `g` extends to a metric on `𝕋³` if and only if
`|∫_A θ dA| < ∞` and `lim_{(x,y,z) → ±(π,π,π)} θ(x,y,z) = a + r - R`, where `A = (-π,π)³`, and asks whether this
is right. `main` states that reformulation as a claim (so a refutation answers "no").

Formalization notes.
* Coordinates: we work on the angular cover `ℝ × ℝ × ℝ`; `x, y` are the `𝕋²` angles, so `θ` is `2π`-periodic in
  `x` and `y` (`xy θ`) and is given on the slab `|z| < π`. The `𝕋³` closes `z` to a circle by `z ↦ z + 2π`.
* `extendsMetric θ`: the fixed part `r² dx² + (R + r cos x)² dy²` is smooth, `2π`-periodic, independent of `z`
  and nondegenerate because `R > r > 0`, so it extends to `𝕋³` unchanged. A smooth metric on `𝕋³` that agrees with
  `g` on the dense open set `𝕋² × (-π,π)` is, by continuity, diagonal with the same `dx²`, `dy²` coefficients and a
  smooth positive `dz²` coefficient extending `θ²`. Hence `g` extends iff `θ` extends to a smooth, positive
  function that is `2π`-periodic in all three variables; this is also the criterion in the only answer
  (Tim Carson). The radii `R, r, a` therefore do not enter `extendsMetric`; this is a mathematical fact about
  the source's setup, not a simplification, and it is why the proposed limit condition (which involves `a`)
  cannot be the right criterion.
* Smoothness is `∞` (C^∞), as in the cylinder-to-sphere rule the post imitates. (In this Mathlib,
  `(⊤ : WithTop ℕ∞) = ω` would mean analytic.) `θ` is assumed smooth and positive on the slab, since `g` is a
  metric on `M`.
* `|∫_A θ dA| < ∞` for the positive continuous `θ` is `IntegrableOn θ cube`; the limits at `±(π,π,π)` are taken
  within `A = cube`. -/
namespace OMA.S_mo_299499
open Set Filter Topology MeasureTheory
open scoped ContDiff
abbrev E := ℝ × ℝ × ℝ
def slab : Set E := {p | p.2.2 ∈ Ioo (-Real.pi) Real.pi}
def cube : Set E := (Ioo (-Real.pi) Real.pi) ×ˢ (Ioo (-Real.pi) Real.pi) ×ˢ (Ioo (-Real.pi) Real.pi)
def xy (f : E → ℝ) : Prop := ∀ x y z, f (x+2*Real.pi,y,z) = f (x,y,z) ∧ f (x,y+2*Real.pi,z) = f (x,y,z)
def extendsMetric (f : E → ℝ) : Prop := ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ (∀ p, 0 < F p) ∧ xy F ∧ (∀ x y z, F (x,y,z+2*Real.pi) = F (x,y,z)) ∧ EqOn F f slab
theorem main : ∀ R r a : ℝ, 0 < r → r < R → R+r < a → ∀ θ : E → ℝ, ContDiffOn ℝ ∞ θ slab → (∀ p ∈ slab, 0 < θ p) → xy θ → (extendsMetric θ ↔ IntegrableOn θ cube ∧ ∀ s ∈ ({-Real.pi,Real.pi} : Set ℝ), Tendsto θ (𝓝[cube] ((s,s,s) : E)) (𝓝 (a+r-R))) := by sorry
end OMA.S_mo_299499
