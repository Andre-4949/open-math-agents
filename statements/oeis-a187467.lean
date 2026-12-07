import Mathlib

/-!
# A187467 / A101050: is `509203 = prime 42228` the smallest prime Riesel number?

Source: https://oeis.org/A187467 (comment by T. D. Noe, Mar 23 2011, revision #9)
Credit: @trnorga

A187467 is "Least k > 1 such that prime(k)*2^n - 1 is prime, or zero if never prime." Its comment
reads:

> It is conjectured that a(42228) is the first 0 term. This corresponds to the first Riesel
> number, 509203, which happens to be prime. See A101036.

## Formalization notes

* **The comment's indices are transposed.** `509203` is the `42228`-th prime, so the stated reason
  ("509203 is a Riesel number", i.e. `509203 * 2 ^ k - 1` is composite for every `k`) concerns the
  *prime index* `42228` with the exponent varying. That is the transposed sequence
  A101050 ("Least k such that prime(n)*2^k-1 is prime, or -1 if no such k exists"), where it gives
  `A101050(42228) = -1`. For A187467 itself (where `n` is the *exponent*) `a(42228) = 0` would mean
  that `prime k * 2 ^ 42228 - 1` is composite for every `k ≥ 2`. Nothing in the comment supports
  that, and it is false: `553649 * 2 ^ 42228 - 1` is prime, and `553649 = prime 45601`. An earlier
  version of this file stated the literal reading `a 42228 = 0 ∧ ∀ n, 1 ≤ n → n < 42228 → a n ≠ 0`,
  and that version was disproved by exactly this witness.
* We therefore state the conjecture the comment's own justification supports: in A101050's
  indexing, `42228` is the first index with no exponent, i.e.
  - `prime 42228 * 2 ^ k - 1` is never prime (this part is a theorem: `509203` has the covering
    set `{3, 5, 7, 13, 17, 241}` with period `24`, Riesel 1956), and
  - for every `n` with `1 ≤ n < 42228` some `prime n * 2 ^ k - 1` is prime.
  Since `prime n` for `n < 42228` runs exactly over the primes below `509203`, the statement says
  "`509203` is the smallest prime Riesel number". This is the Riesel problem (is `509203` the
  smallest Riesel number?) restricted to prime multipliers. It is open: W. Keller's status page
  (last modified 29 Jul 2026) lists 41 unresolved `k < 509203`, of which 22 are prime, the
  smallest being `23669`.
* The exponent `k` ranges over all of `ℕ`, as in A101050 (whose `a(2) = 0` comes from
  `3 * 2 ^ 0 - 1 = 2`). Requiring `k ≥ 1`, as in the usual definition of Riesel numbers, gives an
  equivalent statement: `p * 2 ^ 0 - 1 = p - 1` is prime only for `p = 3`, and `3 * 2 - 1 = 5` is
  prime too.
* `prime k` counts from `prime 1 = 2`, as on OEIS. `prime 0` is a junk value and never used.
-/

namespace OMA.S_oeis_a187467

/-- The `k`-th prime, counting from `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- `n` has an exponent in A101050: some `prime n * 2 ^ k - 1` is prime (A101050(n) ≠ -1). -/
def HasExponent (n : ℕ) : Prop := ∃ k : ℕ, (prime n * 2 ^ k - 1).Prime

/-- The intended conjecture behind the A187467 comment, in A101050's indexing: `42228` (the index
of the prime `509203`) is the first index without an exponent, i.e. `509203` is the smallest prime
Riesel number. -/
theorem main : ¬ HasExponent 42228 ∧ ∀ n : ℕ, 1 ≤ n → n < 42228 → HasExponent n := by
  sorry

end OMA.S_oeis_a187467
