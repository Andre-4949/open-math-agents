import Mathlib

/-!
# Elementary function relative to erf

Source: https://mathoverflow.net/questions/202174, question body (Bjørn Kjos-Hanssen, 2015). The
question defines the modified Bessel function `I₀` and the error function `erf`, says both are
believed non-elementary, and asks:

> is either `I₀` or `erf` elementary "relative to" the other? That is, if we were to add one of
> them to our repertoire of "elementary" functions, would the other one become "elementary"?

The thread has no answers. A comment (Suvrit) guesses "yes", motivated by the hypergeometric forms
`I₀(z) = M(1/2, 1, 2z) e^{-z}` and `erf(z) = 2z M(1/2, 3/2, -z²)/√π` that the question's Edit
quotes; the Edit restates the question for those two `₁F₁` series.
Credit: @yhay81

Formalization notes.

* The claim. `main` is the question's own disjunction: `I₀` is elementary relative to `erf`, or
  `erf` is elementary relative to `I₀`. A proof answers "yes", a disproof (`¬ main`) "no to both".
  Each direction is one yes/no question, so the disjunction loses nothing the source asks for
  (the source does not ask "which"). Informally the first disjunct is false (see below), so `main`
  is, in effect, the second direction.
* Normalisations. The question writes `I₀(z) = (1/π) ∫_0^{2π} e^{z cos θ} dθ`, which is twice the
  standard `I₀`; with that definition the quoted identity `I₀(z) = M(1/2,1,2z) e^{-z}` is off by
  a factor 2 (an earlier version of this file stated that identity, and it was disproved at
  `z = 0`). Here `besselI0` is the standard `(1/π) ∫_0^π e^{x cos θ} dθ`. A nonzero constant
  factor on either function does not change any of the questions below (multiply by a constant),
  so the post's normalisation slip does not affect its question.
* "Elementary functions." There is no single definition. The model here is syntactic: an
  `ElemExpr` is built from real constants, the variable, `+`, `·`, `/`, `exp`, `log`, `sin`,
  `cos`, `arctan`, and one extra unary function `F` (the function added "to our repertoire"),
  which may be applied to any subexpression, so compositions are allowed. Subtraction, powers,
  `n`-th roots (as `exp (log u / n)`, with a sign on intervals where `u < 0`), `tan`, hyperbolic
  functions and inverse trigonometric functions (`arcsin u = arctan (u / √(1 - u²))`, etc.) are
  all expressible. General algebraic functions (roots of polynomials that are not solvable by
  radicals), which Liouville's notion of an elementary function also admits, are not included.
* Values. Expressions are evaluated with Mathlib's total functions (`x / 0 = 0`,
  `log x = log |x|`, `log 0 = 0`). `g` is elementary relative to `F` if some expression agrees
  with `g` on some nonempty open interval. Agreement on an interval (a germ), not on all of `ℝ`, is
  the usual notion for elementary functions, which are in general only defined piecewise or as
  branches. The junk values add nothing on intervals (informal argument, by induction on the
  expression): on a dense open set every expression is locally a genuine elementary expression
  (`log |u|` is `log u` or `log (-u)` there, and `u / v` is the constant `0` where `v` vanishes
  identically).
* Real variable. The question's setting (probability densities and distribution functions) is
  real; both `I₀` and `erf` are entire, so the real germs determine the complex functions.
* What is known (not used in the statement). `erf` is Liouvillian (an integral of `exp (-x²)`),
  and so is every function elementary relative to `erf` (`erf (g)` has derivative
  `2 g' exp (-g²) / √π`). `I₀(x) = J₀(i x)` and the Bessel equation of order `ν` has no nonzero
  Liouvillian solution when `2ν` is not an odd integer (Sebbar–Wone, arXiv:1804.01815, Thm. 3.18),
  so `I₀` should not be elementary relative to `erf`. For the other direction (`erf` from `I₀`
  composed with elementary functions) no result was found when this file was written.
-/

namespace OMA.S_mo_202174

open Real

/-- The modified Bessel function of the first kind of order zero, standard normalisation:
`I₀(x) = (1/π) ∫_0^π e^{x cos θ} dθ`. -/
noncomputable def besselI0 (x : ℝ) : ℝ :=
  (1 / π) * ∫ θ in (0 : ℝ)..π, exp (x * cos θ)

/-- The error function `erf(x) = (2/√π) ∫_0^x e^{-t²} dt`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- Expressions for elementary functions of one real variable, with one extra unary function
symbol `ext` (the function added to the repertoire). -/
inductive ElemExpr : Type
  | const (c : ℝ)
  | var
  | add (e₁ e₂ : ElemExpr)
  | mul (e₁ e₂ : ElemExpr)
  | div (e₁ e₂ : ElemExpr)
  | exp (e : ElemExpr)
  | log (e : ElemExpr)
  | sin (e : ElemExpr)
  | cos (e : ElemExpr)
  | arctan (e : ElemExpr)
  | ext (e : ElemExpr)

/-- The value of an expression at `x`, with `ext` interpreted as `F`. -/
noncomputable def ElemExpr.eval (F : ℝ → ℝ) : ElemExpr → ℝ → ℝ
  | .const c, _ => c
  | .var, x => x
  | .add e₁ e₂, x => e₁.eval F x + e₂.eval F x
  | .mul e₁ e₂, x => e₁.eval F x * e₂.eval F x
  | .div e₁ e₂, x => e₁.eval F x / e₂.eval F x
  | .exp e, x => Real.exp (e.eval F x)
  | .log e, x => Real.log (e.eval F x)
  | .sin e, x => Real.sin (e.eval F x)
  | .cos e, x => Real.cos (e.eval F x)
  | .arctan e, x => Real.arctan (e.eval F x)
  | .ext e, x => F (e.eval F x)

/-- `g` is elementary relative to `F`: some elementary expression that may use `F` agrees with
`g` on a nonempty open interval. -/
def ElementaryRelativeTo (F g : ℝ → ℝ) : Prop :=
  ∃ e : ElemExpr, ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, e.eval F x = g x

/-- Is either `I₀` or `erf` elementary relative to the other? -/
theorem main : ElementaryRelativeTo erf besselI0 ∨ ElementaryRelativeTo besselI0 erf := by
  sorry

end OMA.S_mo_202174
