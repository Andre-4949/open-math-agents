import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Bits
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

/-!
# Do identical isometry groups transfer NP-hardness? MathOverflow 47956

Source: https://mathoverflow.net/questions/47956 (Nathaniel Johnston; no answers,
only comments).

The question: "Consider two norms N1 and N2 on the space of n-by-n complex
matrices. N1 and N2 have the same isometry group and computing N1 is NP-HARD.
Does it follow that computing N2 is NP-HARD as well?"

The dimension varies. We use the rational threshold decision formulation of
norm evaluation and polynomial-time many-one reductions. Input matrices have
Gaussian rational entries and are encoded densely in row-major order. All
isometries here are bijective complex-linear maps. The source allows arbitrary
vector-space norms on matrices without requiring submultiplicativity.

Formalization notes.

* The question is posed against the background assumption P ≠ NP. Its
  motivation ("these norms are efficiently computable if and only if
  p = 1, 2, ∞") cites Hendrickx–Olshevsky, arXiv:0908.1397, whose hardness
  conclusion is "unless P = NP". The asker's goal ("conclude that the rest of
  the norms are NP-HARD as well") only has content if P ≠ NP: if P = NP, every
  norm family's threshold language is NP-hard, because it is nonempty (the
  0 × 0 query with threshold 0 lies in it) and not everything (the empty
  string is not an encoding).
* Write `Y` for the unconditional "yes" claim
  `∀ N M, isNorm N → isNorm M → sameIsometries N M →
     hard (thresholdLanguage N) → hard (thresholdLanguage M)`.
  Since P = NP implies `Y`, the claim `P ≠ NP → Y` is equivalent to `Y`, so
  putting P ≠ NP in front of the "yes" claim changes nothing. Relative to
  P ≠ NP, the "yes" answer is `Y` and the "no" answer is `P ≠ NP → ¬ Y`. A
  "no" answer cannot refute `Y`, because `¬ Y` already implies P ≠ NP.
* This file states the "no" answer, `P ≠ NP → ¬ Y`, with the negation pushed
  inside. A proof is the answer "no": assuming P ≠ NP, exhibit two norm
  families with the same isometry groups such that the first is NP-hard and
  the second is not. For example, any unconditional pair with the second
  threshold language in `inP` would do. A disproof must prove P ≠ NP together
  with `Y`. The thread points both ways: a comment (Qiaochu Yuan) sketches a
  norm with trivial isometry group that "should be easily computable", while
  the asker expects every such norm to be NP-hard.
* P is read in the same TM2 model as `inNP`: `inP L` asks for a
  polynomial-time decider with one-bit output, and P ≠ NP is
  `∃ L, inNP L ∧ ¬ inP L`. Polynomial-time TM2 machines and ordinary Turing
  machines simulate each other with polynomial overhead, so this is the usual
  P ≠ NP. `hard` does not require membership in NP, and a threshold language
  need not lie in NP.
-/

namespace OMA.S_mo_47956

abbrev Bits := List Bool
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Family := (n : ℕ) → Mat n → ℝ

def isNorm (N : Family) : Prop :=
  ∀ n, (∀ A, 0 ≤ N n A) ∧ (∀ A, N n A = 0 ↔ A = 0) ∧
    (∀ A B, N n (A + B) ≤ N n A + N n B) ∧
    ∀ (c : ℂ) A, N n (c • A) = ‖c‖ * N n A

def sameIsometries (N M : Family) : Prop :=
  ∀ n (T : Mat n ≃ₗ[ℂ] Mat n),
    (∀ A, N n (T A) = N n A) ↔ (∀ A, M n (T A) = M n A)

def framed (s : Bits) : Bits := List.replicate s.length true ++ [false] ++ s

def ratBits (r : ℚ) : Bits :=
  [decide (r.num < 0)] ++ framed r.num.natAbs.bits ++ framed r.den.bits

structure Query where
  dim : ℕ
  entry : Fin dim → Fin dim → ℚ × ℚ
  threshold : ℚ

def encode (q : Query) : Bits :=
  framed q.dim.bits ++ (List.ofFn (fun i : Fin q.dim =>
    (List.ofFn (fun j : Fin q.dim =>
      ratBits (q.entry i j).1 ++ ratBits (q.entry i j).2)).flatten)).flatten ++
    ratBits q.threshold

def thresholdLanguage (N : Family) : Set Bits :=
  {s | ∃ q : Query, encode q = s ∧ (q.threshold : ℝ) ≤
    N q.dim (fun i j => ((q.entry i j).1 : ℂ) + ((q.entry i j).2 : ℂ) * Complex.I)}

def poly {α β : Type} (ea : α → Bits) (eb : β → Bits) (f : α → β) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime ea eb f)

def inP (L : Set Bits) : Prop :=
  ∃ d : Bits → Bool, poly id (fun b => [b]) d ∧ ∀ x, x ∈ L ↔ d x = true

def inNP (L : Set Bits) : Prop :=
  ∃ (v : Bits × Bits → Bool) (k c : ℕ),
    poly (fun p => framed p.1 ++ p.2) (fun b => [b]) v ∧
    ∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ c * (x.length + 1)^k ∧ v (x,w) = true

def hard (H : Set Bits) : Prop :=
  ∀ L : Set Bits, inNP L →
    ∃ r : Bits → Bits, poly id id r ∧ ∀ x, x ∈ L ↔ r x ∈ H

theorem main :
    (∃ L : Set Bits, inNP L ∧ ¬ inP L) →
      ∃ N M : Family, isNorm N ∧ isNorm M ∧ sameIsometries N M ∧
        hard (thresholdLanguage N) ∧ ¬ hard (thresholdLanguage M) := by
  sorry

end OMA.S_mo_47956
