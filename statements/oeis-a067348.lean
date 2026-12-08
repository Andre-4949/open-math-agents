import Mathlib

/-!
# A067348: Even numbers n such that binomial(n, [n/2]) is divisible by n.

Source: https://oeis.org/A067348
Credit: @journeyseeker29-dotcom

A067348 lists the even numbers `n` such that `n ∣ binomial(n, ⌊n/2⌋)`:
2, 12, 30, 56, 84, 90, 132, 154, 182, 220, 252, 280, ...

Conjecture (Ralf Stephan, Mar 15 2004, as recorded in the entry, unchanged in substance since
revision #2 of Jun 2004): "Conjecture: sequence contains most of 2*A000384(k). Exceptions are
k = 8, 18, 20, 23, 35, ..."
Here `A000384(k) = k * (2k - 1)` is the `k`-th hexagonal number.

## Formalization notes

* `2 * A000384(k) = 2k(2k - 1)` is always even, so membership in A067348 is just
  `2k(2k - 1) ∣ binomial(2k(2k - 1), k(2k - 1))` (here `⌊n/2⌋ = k(2k - 1)` exactly).
* `Contains most of` is not quantified in the source, and the word is ambiguous: in plain English
  `most` means `a majority`, while in number theory it is sometimes used for `almost all`
  (density one). The source gives no hint which is meant (in another entry, A097704, the same
  author writes "most" in quotes). Since the claim is ambiguous we state the *weaker*
  plain reading, so that a refutation of this statement really contradicts the source: from some
  cut-off `N₀` on, among the indices `1 ≤ k ≤ N` the exceptions are fewer than half
  (`2 * #exceptions < N`), i.e. the terms are a strict majority at every large cut-off.
* The `almost all` reading (exceptions of natural density zero) is strictly stronger; it implies
  this statement. The previous version of this file stated it, and it is false: the disproof
  merged in PR #211076 shows that the exception ratio is at least `1/400000` at infinitely many
  cut-offs. That result refutes the density-one reading only, not this one.
* Other majority readings considered: `limsup (exceptions/N) < 1/2` (upper density of exceptions
  below one half) is slightly stronger than this statement (it forbids the ratio from approaching
  `1/2`); `liminf (exceptions/N) < 1/2` is weaker, but only asks for a majority at infinitely many
  cut-offs, which does not match "contains most of". `∀ N ≥ 1` instead of `∃ N₀, ∀ N ≥ N₀` would
  add a finite check that the source does not ask for.
* The listed exceptions end with `...` and the source does not claim there are finitely many, so
  the `finitely many exceptions` reading is not used.
* Indices start at `k = 1` (`A000384(0) = 0` gives `n = 0`, which is not a term).
* Sanity check against the data: `k = 1, 2, 3, 4` give `2, 12, 30, 56` (terms), and `k = 8`
  gives `240`, which is not a term, matching the listed exception.
-/

namespace OMA.S_oeis_a067348

/-- `n` is a term of A067348: `n` is even and `n ∣ binomial(n, ⌊n/2⌋)`. -/
abbrev IsTerm (n : ℕ) : Prop :=
  Even n ∧ n ∣ Nat.choose n (n / 2)

/-- `A000384(k) = k * (2k - 1)`, the `k`-th hexagonal number. -/
def hex (k : ℕ) : ℕ := k * (2 * k - 1)

/-- Stephan's conjecture, majority reading: for every large enough `N`, fewer than half of the
indices `1 ≤ k ≤ N` are exceptions, i.e. `2 * A000384(k)` is a term of A067348 for a strict
majority of `k ≤ N`. -/
theorem main :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 * ((Finset.Icc 1 N).filter (fun k => ¬ IsTerm (2 * hex k))).card < N := by
  sorry

end OMA.S_oeis_a067348
