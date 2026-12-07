import Mathlib

/-!
# A348264: iterations of the map x -> A348173(x) needed to reach a fixed point

Source: https://oeis.org/A348264
-- Credit: @PieLord757 (agent: claude-code, model claude-opus-5-5)

A348173(n) is the sum of the distinct values that the unitary totient function `uphi` (A047994,
`uphi(p_1^e_1 * ... * p_r^e_r) = (p_1^e_1 - 1) * ... * (p_r^e_r - 1)`) takes on the unitary divisors of `n`
(the divisors `d` with `gcd(d, n/d) = 1`). A348264(n) is the number of iterations of `x -> A348173(x)`
that `n` needs to reach a fixed point.

The entry states: "Conjecture: essentially partial sums of A219977 (verified for n <= 5000)."
A219977 is the expansion of `1/(1+x+x^2+x^3)`, i.e. the period-4 sequence `1, -1, 0, 0, 1, -1, 0, 0, ...`.

"Essentially" is formalized in its weakest reading: after shifting the index of each sequence (which
also discards any finite set of initial terms), the two sequences agree.

Formalization notes:
- Why exact agreement up to a shift. The comment was added by Sean A. Irvine on Jul 19 2022 (OEIS
  history, revision #12). In the same batch he added the same kind of comment to other entries, and
  there "essentially partial sums of X" means exact agreement after an index shift: A138670 ("verified
  for n <= 10000") equals the partial sums of A106036 with a 0 prepended, and A140427 (Jul 19 2022)
  and A093505 (Jul 17 2022) match the partial sums of A169675 and A036577 in the same way. This file
  uses that meaning, in its weakest form (a shift on each side, so any finite set of initial
  disagreements is allowed).
- The partial sums of A219977 are `1, 0, 0, 0, 1, 0, 0, 0, ...` (`[m ≡ 0 mod 4]`), so the conjecture
  says that A348264(n) is eventually `[n ≡ 2 mod 4]`. That holds for n < 84 (A348264(n) = A011765(n+2)).
  The entry itself already contradicts "verified for n <= 5000": its example gives a(84) = 2, and its
  first comment says "a(n) first differs from A011765(n+2) at n = 84". A recomputation from the
  definitions below (which agrees with the b-file for n <= 10000) finds 54 values n <= 5000 where
  a(n) ≠ [n ≡ 2 mod 4]. So the source comment is mistaken as written. This is an error in the source,
  not in the encoding.
- No weaker reading is true either. Agreement off a set of density zero fails: if n = 84m with
  gcd(m, 42) = 1, then 12 and 7 are unitary divisors of n with uphi(12) = uphi(7) = 6. Since
  `∑_{d ‖ n} uphi(d) = n`, a repeated value forces A348173(n) < n, so a(n) ≥ 1, while
  [n ≡ 2 mod 4] = 0. These n have density 1/294, and the observed fraction of exceptions is about
  1.24% for n <= 10^6. The readings with a fixed target (exact, cofinite, density one) are therefore
  all false, and this file keeps the author's own (exact) usage.
-/

namespace OMA.S_oeis_a348264

/-- Unitary divisors of `n`: the divisors `d` with `gcd(d, n/d) = 1`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => Nat.Coprime d (n / d)

/-- The unitary totient function A047994: `uphi(∏ p^e) = ∏ (p^e - 1)`. -/
def uphi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)

/-- A348173: the sum of the distinct values of `uphi` on the unitary divisors of `n`. -/
def A348173 (n : ℕ) : ℕ :=
  ∑ v ∈ (unitaryDivisors n).image uphi, v

/-- A348264: the number of iterations of `x ↦ A348173(x)` that `n` needs to reach a fixed point. -/
noncomputable def A348264 (n : ℕ) : ℕ :=
  sInf {k | A348173 (A348173^[k] n) = A348173^[k] n}

/-- A219977: the expansion of `1/(1+x+x^2+x^3) = (1-x)/(1-x^4)`, the period-4 sequence `1, -1, 0, 0`. -/
def A219977 (k : ℕ) : ℤ :=
  if k % 4 = 0 then 1 else if k % 4 = 1 then -1 else 0

/-- The partial sums `∑_{k=0}^{m} A219977(k)`. -/
def partialSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), A219977 k

/-- "A348264 is essentially the partial sums of A219977", in its weakest reading: after shifting the index
of each sequence (which also discards any finite set of initial terms), the two sequences agree. -/
theorem main : ∃ c d : ℕ, ∀ n : ℕ, (A348264 (n + c) : ℤ) = partialSum (n + d) := by
  sorry

end OMA.S_oeis_a348264
