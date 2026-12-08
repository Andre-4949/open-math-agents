import Mathlib

/-!
# A327597: a(n) = numerator((a(n-1) + a(n-2) + 1)/a(n-1)), with a(1)=1, a(2)=2.

Source: https://oeis.org/A327597 (entry by Vimal Vinod, Sep 2019; edit history at
https://oeis.org/history?seq=A327597)

Data: 1, 2, 2, 5, 8, 7, 16, 3, 20, 6, 9, 16, 13, 30, 22, 53, 76, 65, 142, 104, ...

The entry has two conjectural comments, both added by the author in Sep 2019:

1. "As n goes to infinity, 32 < (a(n+1) + a(n))/(a(n+1) - a(n)) < 32.35 (conjectured)."
2. "The average reduction 0.621 < a(n)/(a(n-1)+a(n-2)+1) < 0.622 (conjectured); the average
   reduction is the average of the individual reductions (The change from the numerator to the
   numerator in the simplest form): a(3)/(a(2)+a(1)+1) -> 2/(2+1+1) -> 0.5, ...
   That number is the average of these to ~ 100000 terms (There was some fluctuation to take
   into account)."

This file states conjecture 2 only.

## Formalization notes

* Indexing: `term k = a(k + 1)`, so `term 0 = 1`, `term 1 = 2`, and
  `term (k + 2) = u / gcd(u, term (k + 1))` with `u = term (k + 1) + term k + 1`, which is the
  numerator of `u / term (k + 1)` in lowest terms (the denominator is positive).
* "Individual reduction" `k` is `a(k+3) / (a(k+2) + a(k+1) + 1) = term (k+2) / (u)`, exactly
  the entry's worked list, which starts with `a(3)/(a(2)+a(1)+1) = 0.5` (`k = 0`). It equals
  `1 / gcd(u, term (k + 1))`.
* "The average reduction" is read as the limit of the running (Cesàro) means of the individual
  reductions, and the conjecture as: this limit exists and lies in the open interval
  `(0.621, 0.622)`. The entry speaks of "the average" as one number, estimated "to ~ 100000
  terms" with "some fluctuation", which is how one describes an estimate of a limit. A weaker
  reading, "the running mean is eventually in `(0.621, 0.622)`", would not ask for convergence;
  it is implied by this statement.
* Conjecture 1 is not stated here. Read literally ("as n goes to infinity", the quantity lies
  in the window), it says that `32 < (a(n+1)+a(n))/(a(n+1)-a(n)) < 32.35` for all large `n`,
  which is false: the quantity is negative whenever the sequence decreases (e.g. `a(7) = 16`,
  `a(8) = 3`), and a merged Lean disproof of the previous version of this file shows that the
  lower bound never holds at two consecutive indices. Its likely intended meaning, a growth
  rate `r = lim a(n)^(1/n)` with `32 < (r+1)/(r-1) < 32.35`, is a different claim; it conflicts
  with the entry's own FORMULA line "a(n) ~ (1 + 1/c)^n where 17.8 < c < 18.5", which gives
  `(r+1)/(r-1) = 2c + 1 ∈ (36.6, 38)`. It belongs under its own id, if at all.
* The previous version of this file stated the conjunction of both conjectures, so the
  disproof of the literal reading of conjecture 1 also marked conjecture 2 as resolved.
-/

namespace OMA.S_oeis_a327597

open Filter

/-- A327597, with the first term at index zero: `term k = a(k + 1)`. The numerator of
`(term (k+1) + term k + 1) / term (k+1)` in lowest terms is obtained by dividing by the gcd. -/
def term : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    let u := term (n + 1) + term n + 1
    u / Nat.gcd u (term (n + 1))

/-- The `k`-th individual reduction `a(k+3) / (a(k+2) + a(k+1) + 1)`. -/
noncomputable def reduction (k : ℕ) : ℝ :=
  (term (k + 2) : ℝ) / ((term (k + 1) : ℝ) + term k + 1)

/-- The mean of the first `n` individual reductions. -/
noncomputable def meanReduction (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, reduction k) / n

/-- Vinod's average-reduction conjecture: the mean of the individual reductions converges, and
its limit lies strictly between `0.621` and `0.622`. -/
theorem main :
    ∃ c : ℝ, (621 : ℝ) / 1000 < c ∧ c < (622 : ℝ) / 1000 ∧
      Tendsto meanReduction atTop (nhds c) := by
  sorry

end OMA.S_oeis_a327597
