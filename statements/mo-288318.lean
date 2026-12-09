import Mathlib

/-!
# King's orbit-closure criterion for semistability beyond affine varieties

Source: https://mathoverflow.net/questions/288318, question body (one revision, no answers, no
comments). The question recalls the semistability criterion of A. D. King (Quart. J. Math.
Oxford (2) 45 (1994) 515–530, Lemma 2.2) for a reductive group `G` acting on an affine variety
`X` with a linearization `L`: a point `x` is semistable (some invariant section of `L^r`,
`r ≥ 1`, is nonzero at `x`) if and only if for a nonzero lift `x̂` of `x` the orbit closure
`closure (G • x̂)` is disjoint from the zero section. It asks: "Is this criterion also valid in
the general case?", i.e. for an arbitrary complex algebraic variety `X`.
Credit: @kent234535

Two misprints in the post, and how they are read here:
* The post puts the lift in `L` itself. King lifts to the total space of the DUAL `L⁻¹`: "On the
  total space of `L⁻¹`, written explicitly as `X × k`, `G` acts by `g • (x, z) = (g • x,
  χ⁻¹(g) z)`. An invariant section of `Lⁿ` is then a function `f(x) zⁿ`" (King, §2, before
  Def. 2.1), and Lemma 2.2 lifts `x` to `(x, z) ∈ X × k`. With lifts in `L` the post's
  "Proposition" is false already for affine `X` (`X = ℂ`, `t • y = t y`, `L` trivial with
  character `t`: `x = 1` is semistable via `f = y`, but the orbit `(t, t z)` of a lift in `L`
  tends to the zero section as `t → 0`). The question cites the result as King's theorem for
  affine `X`, so the intended reading is the dual one. The previous version of this file
  formalized the literal reading (a configuration on `ℙ¹` with lifts in `O(1)`); see the
  review issue lefttosolve2/open-math-agents#232196.
* The post writes `r ≥ 0`; with `r = 0` the constant section `1` makes every point
  semistable. King's Definition 2.1 has `n ≥ 1`, which is used here.

What is stated. Mathlib has no actions of reductive group schemes and no linearized line
bundles, so `main` states the corrected criterion in King's own setting with ONE relaxation:
`X` is allowed to be any `ℂˣ`-stable Zariski-open subset of `ℂⁿ` (a quasi-affine variety)
instead of `ℂⁿ` itself. Precisely:
* `G = ℂˣ` (a torus, hence reductive) acts linearly on `ℂⁿ`; every linear `ℂˣ`-action is
  diagonalizable, so after a linear change of coordinates it is `t • y = (t ^ wᵢ * yᵢ)ᵢ`
  for integer weights `w` (`act`). A linear change of coordinates preserves Zariski-open sets
  and regular functions, so this is no loss of generality.
* `L` is the trivial line bundle on `X` with the lift of the action given by the character
  `χ(t) = t ^ m` (every character of `ℂˣ` has this form). As in King, an invariant section of
  `L^r` is a regular function `f` on `X` that is a relative invariant of weight `χ^r`:
  `f (t • y) = t ^ (m r) * f y` (`IsRelInv`). `x` is semistable if such an `f` with `r ≥ 1`
  has `f x ≠ 0` (`Semistable`, King's Def. 2.1 (i)).
* A function on `X` is regular (`IsRegularOn`) if every point of `X` has a representation
  `f = p / q` by polynomials, valid on all of `X ∩ {q ≠ 0}`, with `q x ≠ 0`. Shrinking the
  neighbourhood in the classical definition (Hartshorne I.3) to a basic open set `{h ≠ 0}`
  and replacing `p / q` by `p h / (q h)` shows that this is the classical notion.
* The total space of `L⁻¹` is `X × ℂ`, with `t • (y, c) = (t • y, t ^ (-m) * c)`. The orbit
  closure is the Zariski closure in `X × ℂ`, i.e. the common zero set (`zariskiClosure`) in
  `ℂⁿ × ℂ` of all polynomials vanishing on the orbit, intersected with `X × ℂ`. For an orbit
  (a constructible set) Zariski and analytic closures agree, so nothing depends on this
  choice. `LiftCriterion` says this closure misses the zero section `X × {0}` for every lift
  `(x, z)`, `z ≠ 0` (for one `z` it is the same, since scaling `z` commutes with the action).

`main` claims the equivalence for every such `X`, weight vector, character and point. A
counterexample here is a counterexample to the post's general claim; a proof of `main` would
only cover quasi-affine `X` with a `ℂˣ`-action. For `X = ℂⁿ` the equivalence is King's
Lemma 2.2. The direction "semistable → criterion" holds for every `X` (the function
`f(y) cⁿ` separates the orbit closure from the zero section), so the content of `main` is the
converse.

Status (false; settled). For `n = 2`, `w = (1, 1)`, `m = -1`, `X = ℂ² ∖ {0}`, `x = (1, 0)`:
the orbit `{((t, 0), t z)}` of a lift lies in the Zariski-closed set `y₂ = 0, z y₁ = c`, which
misses `X × {0}`, so the criterion holds at `x`; but a regular function on `ℂ² ∖ {0}` with
`f (t y) = t ^ (-r) f y`, `r ≥ 1`, vanishes (on the line `y₂ = 1` it is entire and tends to `0`
at infinity, so it is `0` by Liouville; then `f (1, u) = 0` for `u ≠ 0`, and `f (1, 0) = 0` by
continuity), so `x` is not semistable. The `ℂˣ`-action there is free and `L` is ample, so the
failure is not an artefact of a degenerate group or bundle. For projective `X` with `L` ample
the criterion does hold (affine-cone argument), so "general case" fails exactly beyond that
setting. The post has no answers or comments.
-/

namespace OMA.S_mo_288318

open MvPolynomial

/-- The diagonal `ℂˣ`-action on `ℂⁿ` with integer weights `w`. -/
def act {n : ℕ} (w : Fin n → ℤ) (t : ℂˣ) (y : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ((t ^ w i : ℂˣ) : ℂ) * y i

/-- `X ⊆ ℂⁿ` is Zariski-open: the complement of the common zero set of a family of
polynomials. -/
def IsZariskiOpen {n : ℕ} (X : Set (Fin n → ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) ℂ), X = {y | ∃ p ∈ S, eval y p ≠ 0}

/-- `f` is a regular function on `X`: near every point of `X` it is a quotient of
polynomials. -/
def IsRegularOn {n : ℕ} (X : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ x ∈ X, ∃ p q : MvPolynomial (Fin n) ℂ, eval x q ≠ 0 ∧
    ∀ y ∈ X, eval y q ≠ 0 → f y = eval y p / eval y q

/-- `f` is a relative invariant of weight `χ ^ r` on `X`, where `χ(t) = t ^ m`; equivalently an
invariant section of `L ^ r`. -/
def IsRelInv {n : ℕ} (w : Fin n → ℤ) (m : ℤ) (r : ℕ) (X : Set (Fin n → ℂ))
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ t : ℂˣ, ∀ y ∈ X, f (act w t y) = ((t ^ (m * r) : ℂˣ) : ℂ) * f y

/-- King's Definition 2.1 (i): `x` is `χ`-semistable. -/
def Semistable {n : ℕ} (w : Fin n → ℤ) (m : ℤ) (X : Set (Fin n → ℂ)) (x : Fin n → ℂ) :
    Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ ∃ f, IsRegularOn X f ∧ IsRelInv w m r X f ∧ f x ≠ 0

/-- The lifted action on the total space `ℂⁿ × ℂ` of `L⁻¹`. -/
def liftAct {n : ℕ} (w : Fin n → ℤ) (m : ℤ) (t : ℂˣ) (v : (Fin n → ℂ) × ℂ) :
    (Fin n → ℂ) × ℂ :=
  (act w t v.1, ((t ^ (-m) : ℂˣ) : ℂ) * v.2)

/-- Evaluation of a polynomial in `n + 1` variables at `(y, c)`: the last variable is the
fibre coordinate. -/
noncomputable def evalTot {n : ℕ} (v : (Fin n → ℂ) × ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) : ℂ :=
  eval (Fin.snoc v.1 v.2) P

/-- The Zariski closure in `ℂⁿ × ℂ`. -/
def zariskiClosure {n : ℕ} (A : Set ((Fin n → ℂ) × ℂ)) : Set ((Fin n → ℂ) × ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (n + 1)) ℂ, (∀ a ∈ A, evalTot a P = 0) → evalTot v P = 0}

/-- The orbit-closure criterion with lifts in `L⁻¹` (King's Lemma 2.2 (i)): for every lift
`(x, z)`, `z ≠ 0`, the closure in `X × ℂ` of its orbit misses the zero section `X × {0}`. -/
def LiftCriterion {n : ℕ} (w : Fin n → ℤ) (m : ℤ) (X : Set (Fin n → ℂ)) (x : Fin n → ℂ) :
    Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ y ∈ X,
    (y, (0 : ℂ)) ∉ zariskiClosure (Set.range fun t : ℂˣ => liftAct w m t (x, z))

/-- King's criterion for every `ℂˣ`-stable Zariski-open `X ⊆ ℂⁿ` (quasi-affine), every weight
vector and character, and every point of `X`. -/
theorem main :
    ∀ (n : ℕ) (w : Fin n → ℤ) (m : ℤ) (X : Set (Fin n → ℂ)), IsZariskiOpen X →
      (∀ t : ℂˣ, ∀ y ∈ X, act w t y ∈ X) →
      ∀ x ∈ X, (Semistable w m X x ↔ LiftCriterion w m X x) := by
  sorry

end OMA.S_mo_288318
