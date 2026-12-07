import Mathlib

/-!
# A237424: maximal sets of positive integers with nondecreasing-digit products

Source: https://oeis.org/A237424 (comment by David Applegate, Feb 12 2014)

A237424 lists the numbers `(10^a + 10^b + 1)/3` with `a ≥ b ≥ 0`. The product of any two (not
necessarily distinct) terms has its decimal digits in nondecreasing order. The entry says:

> Conjecture: This sequence is in a sense the maximally dense sequence with this nondecreasing
> products property. That is, it appears that every maximal sequence is either (i) A237424, (ii) a
> finite set of "extra" terms plus A237424 restricted to b=0 (which is A093137), or (iii) a finite
> set of "extra" terms plus A237424 restricted to a=b (which is A067275). (There might be one more
> case, not yet identified.) - David Applegate, Feb 12 2014

The last sentence has been part of the comment in every revision since it was added (2014).

Formalization notes.
* A sequence "with this property" is a set `s` of positive integers such that `a * b` has
  nondecreasing decimal digits for all `a, b ∈ s`, including `a = b`. Zero is left out: `0 * x = 0`,
  so `0` would belong to every maximal set. "Maximal" means maximal for inclusion.
* `whole` is A237424. `leftFamily` is A093137 = `{(10^k + 2)/3}` (`b = 0`) and `rightFamily` is
  `{(2 * 10^k + 1)/3}` (`a = b`), which is A067275 without its initial term `0`. Case (ii) is read
  as `s = e ∪ leftFamily` with `e` finite, and (iii) as `s = e ∪ rightFamily`.
* The hedge. The comment does not claim that (i)–(iii) are all the cases: it allows "one more case,
  not yet identified". It is read here as: there is one fixed set `F` such that every other maximal
  set is a finite set of extra terms plus `F`. `F` may be any set, so this is the weakest reading of
  "one more case" of the shape of (ii) and (iii). It also covers a single extra sequence
  (`e = ∅`), and `F` need not be used at all. The claim without the hedge (the former statement) is
  false: the extension to a maximal set of `{2} ∪ A093137 ∪ A067275` is none of (i)–(iii).
* Only infinite maximal sets are considered. Every case in the comment is infinite, and the comment
  is about "maximally dense" sequences. Finite maximal sets do exist: for example `{13, 106}`
  (`13 * 13 = 169`, `13 * 106 = 1378`, `106 * 106 = 11236`). Every positive `y` other than 13, 43
  and 106 makes `13 * y` or `106 * y` fail, and `43 * 43 = 1849` fails. That was found by an exact
  finite-automaton enumeration and a direct search up to `10^7`, not in Lean. Without this
  restriction the claim would fail for a reason the comment does not consider.
* Expected answer. Computations suggest that `F = A093137 ∪ A067275` works. Terms of the families
  checked up to 25 digits and A237424 terms with `a ≤ 40`: the only positive integers outside A237424
  that are compatible with all of A093137 are 2 and 16…67, and they are also compatible with all of
  A067275. Those checks also suggest that case (ii) never occurs. The statement is the conjecture as
  hedged in the source, not this sharper four-family form.
-/

namespace OMA.S_oeis_a237424

def repunit : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 10 * repunit k

/-- Decimal digits in little-endian order. Leading zero padding is allowed. -/
def IncreasingDigits (n : ℕ) : Prop :=
  ∃ ds : List ℕ, Nat.ofDigits 10 ds = n ∧ (∀ a ∈ ds, a < 10) ∧
    ds.Pairwise (fun a b => b ≤ a)

def HasProperty (s : Set ℕ) : Prop :=
  (∀ a ∈ s, 0 < a) ∧ ∀ a ∈ s, ∀ b ∈ s, IncreasingDigits (a*b)

def whole : Set ℕ := {a | ∃ i j : ℕ, 3*a = 10^i + 10^j + 1}

-- (10^k + 2)/3 and (2*10^k + 1)/3, respectively.
def leftFamily : Set ℕ := Set.range (fun k => 1 + 3 * repunit k)

def rightFamily : Set ℕ := Set.range (fun k => 1 + 6 * repunit k)

/-- Applegate's conjecture in A237424 with its hedge: every infinite maximal set is (i), (ii),
(iii), or a finite set plus one further fixed set `F`. -/
theorem main :
    ∃ F : Set ℕ, ∀ s : Set ℕ, Maximal HasProperty s → s.Infinite →
      s = whole ∨ (∃ e : Set ℕ, e.Finite ∧ s = e ∪ leftFamily) ∨
        (∃ e : Set ℕ, e.Finite ∧ s = e ∪ rightFamily) ∨
        (∃ e : Set ℕ, e.Finite ∧ s = e ∪ F) := by
  sorry

end OMA.S_oeis_a237424
