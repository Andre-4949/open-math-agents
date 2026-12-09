import Mathlib

/-!
Source: https://mathoverflow.net/questions/461307

Question (second of the post's two questions): with `C` the set of points
constructible by ruler and compass from `(-1,0)` and `(1,0)`, call a
rectifiable curve `γ` connecting points of `C` *visually constructible* if,
for every straight line `L`, "the set `γ ∩ L` is iteratedly constructible
over `C ∪ L` (note that `L` need not be constructible over `C`)". Is Euler's
number `e` the length of a visually constructible curve?

Formalization notes.

* Constructions. An `S`-line passes through two distinct points of `S`, an
  `S`-circle has its centre at a point of `S` and passes through another
  point of `S`, and a point is constructible over `S` when it is a transverse
  intersection of two of these (normals not parallel: `det ≠ 0`). Stage `0`
  is the starting set and stage `i + 1` is the set of points constructible
  over stage `i`, exactly as in the post. `constructible` is the closure of
  `{(-1,0), (1,0)}`.

* Reading of "constructible over `C ∪ L`". Read as a set of points, `C ∪ L`
  contains every point of `L`, so `γ ∩ L ⊆ L` sits in stage `0` and the
  condition holds for every curve: every positive real would be the length
  of a visually constructible curve (an earlier version of this file used
  that reading). The post rules this out ("`V𝔆` contains many transcendental
  numbers, unlike `𝔆`. What do we know about these transcendental numbers?"),
  and in the comments the asker says "I indeed have the belief that visually
  constructible curves must be piecewise algebraic". So here the starting
  data are the points of `C` together with the line `L` as one more line
  that may be intersected at every stage (`closureWith`); the points of `L`
  are not given.

* Curves running along `L`. If `γ` contains a segment of `L`, then `γ ∩ L` is
  uncountable and cannot consist of constructible points; read strictly,
  this would exclude every curve with a straight piece, although the post
  presents visually constructible lengths as a generalisation of the lengths
  of segments. We therefore exempt the points where `γ` runs along `L` (a
  whole neighbourhood of the point in `L` lies on `γ`) and require every
  other point of `γ ∩ L` (crossings, touchings, ends and turning points of
  pieces along `L`) to be constructible over `C` and `L`. With this, every
  segment between points of `C` is visually constructible, while the
  folded or polygonal curves with non-constructible turning points used for
  the earlier version are not. The exemption only adds curves, so `main`
  below is the weaker of the two claims, and a refutation of it refutes the
  strict reading too.

* Curves are maps `γ : ℝ → ℝ²`, continuous on `[0, b]` with `b > 0`, with
  both ends in `C` (they may coincide, e.g. the full unit circle of length
  `2π` that the post mentions), and length = total variation, which is
  finite, so `γ` is rectifiable.

Not stated: the first question (is `V𝔆 ∪ -V𝔆` a vector space over
`𝔆 ∪ -𝔆`?), which is a separate yes/no question with the same definitions.
-/
namespace OMA.S_mo_461307

open Set
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def dot (p q : Plane) : ℝ := p 0 * q 0 + p 1 * q 1

def det (p q : Plane) : ℝ := p 0 * q 1 - p 1 * q 0

/-- `S`-lines and `S`-circles, each with a normal vector field. -/
inductive Primitive (S : Set Plane) : Set Plane → (Plane → Plane) → Prop
  | line (p q : Plane) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      Primitive S {x | det (q - p) (x - p) = 0}
        (fun _ => point (-(q - p) 1) ((q - p) 0))
  | circle (p q : Plane) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
      Primitive S {x | dot (x - p) (x - p) = dot (q - p) (q - p)}
        (fun x => x - p)

def next (S : Set Plane) : Set Plane :=
  {x | ∃ A B : Set Plane, ∃ nA nB : Plane → Plane,
    Primitive S A nA ∧ Primitive S B nB ∧ x ∈ A ∧ x ∈ B ∧ det (nA x) (nB x) ≠ 0}

def stage (S : Set Plane) : ℕ → Set Plane
  | 0 => S
  | n + 1 => next (stage S n)

def closureOf (S : Set Plane) : Set Plane := ⋃ n : ℕ, stage S n

/-- The constructible points `C`. -/
def constructible : Set Plane := closureOf {point (-1) 0, point 1 0}

/-- The line through `p` and `q` (for `p ≠ q`). -/
def line (p q : Plane) : Set Plane := {x | det (q - p) (x - p) = 0}

/-- `S`-lines, `S`-circles, and the extra given line through `p` and `q`. -/
def PrimitiveWith (p q : Plane) (S : Set Plane) (A : Set Plane) (nA : Plane → Plane) :
    Prop :=
  Primitive S A nA ∨ (A = line p q ∧ nA = fun _ => point (-(q - p) 1) ((q - p) 0))

def nextWith (p q : Plane) (S : Set Plane) : Set Plane :=
  {x | ∃ A B : Set Plane, ∃ nA nB : Plane → Plane,
    PrimitiveWith p q S A nA ∧ PrimitiveWith p q S B nB ∧ x ∈ A ∧ x ∈ B ∧
      det (nA x) (nB x) ≠ 0}

def stageWith (p q : Plane) (S : Set Plane) : ℕ → Set Plane
  | 0 => S
  | n + 1 => nextWith p q (stageWith p q S n)

/-- Points iteratedly constructible over the points `S` and the line through `p`, `q`. -/
def closureWith (p q : Plane) (S : Set Plane) : Set Plane := ⋃ n : ℕ, stageWith p q S n

/-- `r` is the length of a visually constructible curve. -/
def VisuallyConstructible (r : ℝ) : Prop :=
  ∃ b > (0 : ℝ), ∃ γ : ℝ → Plane,
    ContinuousOn γ (Icc 0 b) ∧ γ 0 ∈ constructible ∧ γ b ∈ constructible ∧
    eVariationOn γ (Icc 0 b) = ENNReal.ofReal r ∧
    ∀ p q : Plane, p ≠ q → ∀ x ∈ γ '' Icc 0 b ∩ line p q,
      (∃ ε > (0 : ℝ), ∀ y ∈ line p q, dist y x < ε → y ∈ γ '' Icc 0 b) ∨
        x ∈ closureWith p q constructible

/-- Euler's number is the length of a visually constructible curve. -/
theorem main : VisuallyConstructible (Real.exp 1) := by
  sorry

end
end OMA.S_mo_461307
