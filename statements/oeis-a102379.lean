import Mathlib

/-!
# A102379: minimum number of nodes in a height-ratio-balanced binary tree of order 1/2 and height n.

Source: https://oeis.org/A102379

`a(1) = 0`, `a(n) = a(n-1) + a(⌊n/2⌋) + 1` (the formula in the entry):
0, 1, 2, 4, 6, 9, 12, 17, 22, 29, 36, 46, ...

Conjecture (George Beck, Jul 23 2022, comment in the entry, unchanged since revision #19):
"Let b(n) be the number of fixed points of the set of binary partitions of n under Glaisher's
function that proves Euler's odd-distinct theorem. Then b(1) = 1 and for n > 1,
b(2*n) = b(2*n+1) = 2*a(n)." (In the edit history, Beck adds: "I checked up to n = 24.")

## Formalization notes

* A *binary partition* of `n` is a partition of `n` all of whose parts are powers of two
  (`1, 2, 4, ...`). We use Mathlib's `Nat.Partition n` and require every part to be `2 ^ k`
  (`k ≤ n` is automatic, since a part is at most `n < 2 ^ (n + 1)`).
* *Glaisher's function that proves Euler's odd-distinct theorem* is Glaisher's bijection between
  partitions into odd parts and partitions into distinct parts: from distinct to odd, split every
  even part into two equal halves until all parts are odd (`2^e·m ↦ 2^e` copies of `m`); from odd
  to distinct, write the multiplicity `c` of each odd part `m` in binary and replace the `c` copies
  of `m` by the parts `m·2^j`, `j` running over the binary digits of `c`.
* The bijection is only defined on odd and distinct partitions, but the conjecture counts fixed
  points among *all* binary partitions, so the function must be extended. The source does not say
  how. We use the extension that applies the bijection (in the appropriate direction) to odd and to
  distinct partitions and leaves every other partition unchanged. A partition that is both odd and
  distinct is sent to itself by either direction, so the order of the two tests does not matter.
* Why this extension: among binary partitions of `n`, the only one into odd parts is `1 + ... + 1`
  and the only one into distinct parts is the binary expansion of `n`; for `n ≥ 2` they differ and
  the bijection swaps them. So *any* extension that agrees with Glaisher's bijection on odd and
  distinct partitions has `b(n) ≤ (number of binary partitions of n) - 2` for `n ≥ 2`, while
  `2 * a(n)` is exactly that number minus 2 for both `2n` and `2n + 1` (this follows from the
  recurrences of A018819 and A102379). Beck's conjecture therefore holds for an extension iff it
  fixes every binary partition that is neither odd nor distinct. The extension used here does, and
  it matches every value Beck reports. (`b(1) = 1` also matches: the partition `1` is both odd and
  distinct, so it is fixed.)
* The previous version of this file used another extension: write the multiplicity of the part
  `2^i` in binary, view the bits as a 0/1 matrix (cell `(i, j)` = bit `j`), and transpose. That is
  a genuine involution extending Glaisher's bijection, but it moves almost every binary partition
  (it has no fixed point at all when `n ≡ 2, 3 (mod 4)`), so its fixed-point count disagrees with
  Beck's values from `n = 6` on (`0` instead of `2 * a(3) = 4`), well inside the range `n ≤ 24`
  that Beck reports checking. It cannot be the function the source means.
* With this reading the conjecture is an elementary identity rather than an open problem (see the
  previous note); it is stated here because it is what the source says.
* `treeCount` is the recurrence from the entry (`a(1) = 0`, `a(n) = a(n-1) + a(⌊n/2⌋) + 1`);
  the value at `0` is never used.
-/

namespace OMA.S_oeis_a102379

/-- The published recurrence for the minimum size of a height-ratio-balanced tree. -/
def treeCount (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0
  else treeCount (n - 1) + treeCount (n / 2) + 1
termination_by n
decreasing_by all_goals omega

/-- Glaisher, distinct to odd, on one part: split an even part into two equal halves, repeatedly,
until all parts are odd (`2^e * m ↦ 2^e` copies of `m`). -/
def splitPart (x : ℕ) : Multiset ℕ :=
  if _h : x ≠ 0 ∧ x % 2 = 0 then splitPart (x / 2) + splitPart (x / 2) else {x}
termination_by x
decreasing_by all_goals omega

/-- Glaisher, distinct to odd: apply `splitPart` to every part. -/
def toOdd (p : Multiset ℕ) : Multiset ℕ := p.bind splitPart

/-- Glaisher, odd to distinct: for each part size `m` occurring `c` times, replace those copies
by the parts `m * 2^j`, `j` running over the binary digits of `c`. -/
def toDistinct (p : Multiset ℕ) : Multiset ℕ :=
  p.dedup.bind fun m => (((p.count m).bitIndices.map fun j => m * 2 ^ j : List ℕ) : Multiset ℕ)

/-- Glaisher's function, extended to all partitions: the bijection on odd partitions and on
distinct partitions, the identity elsewhere. -/
def glaisher (p : Multiset ℕ) : Multiset ℕ :=
  if ∀ x ∈ p, x % 2 = 1 then toDistinct p
  else if p.Nodup then toOdd p
  else p

/-- `b(n)`: the number of binary partitions of `n` fixed by Glaisher's function. -/
def fixedCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter fun p =>
    (∀ x ∈ p.parts, x ∈ (Finset.range (n + 1)).image (2 ^ ·)) ∧
      glaisher p.parts = p.parts).card

/-- Beck's conjecture: `b(1) = 1` and `b(2n) = b(2n+1) = 2 a(n)` for `n > 1`. -/
theorem main : fixedCount 1 = 1 ∧
    ∀ n, 1 < n →
      fixedCount (2*n) = 2 * treeCount n ∧ fixedCount (2*n+1) = 2 * treeCount n := by
  sorry

end OMA.S_oeis_a102379
