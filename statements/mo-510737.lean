import Mathlib

/-!
# Can this twisted 2D discrete Fourier convolution be computed efficiently?

Source: https://mathoverflow.net/questions/510737
Credit: @marcusbuffett

Question (as posted). For two `n × n` blocks of integers `X`, `Y` (indices mod `n`), the
ordinary convolution `Z_{a,b} = ∑_{i,j} X_{i,j} Y_{a-i,b-j}` takes about `n² log n` time with
a 2D FFT. For the twisted convolution
  `Z_{a,b} = ∑_{i,j = 0}^{n-1} ω^{j a} X_{i,j} Y_{a-i,b-j}`,
where `ω` is an `n`-th root of unity: "Can I still do that efficiently using some FFT
technique, in say `n² log(n)^k` time for some fixed `k`?"

Formalization notes.
* Model of computation. Mathlib has no notion of running time, so this file defines the
  standard model of algebraic complexity: straight-line programs (arithmetic circuits) over
  `ℂ`. The registers start with the `2n²` inputs; each instruction appends one register that
  is an arbitrary complex constant, or the sum or the product of two earlier registers.
  The cost is the number of instructions. Reading the inputs and choosing which registers are
  the outputs are free. This is the model in which the question's own benchmark holds: the
  2D FFT computes the ordinary convolution with `O(n² log n)` operations (for every `n`, via
  Bluestein's chirp-z reduction). Subtraction is `x + (-1)·y`, so it needs no own instruction;
  divisions are not allowed (for bilinear outputs such as these, Strassen's
  division-elimination removes them at a constant-factor cost).
* Non-uniformity. `main` asks for one program per `n`, with no requirement that the program be
  produced by an algorithm from `n`. This is the usual convention in algebraic complexity
  (e.g. the matrix multiplication exponent is defined this way). A uniform algorithm gives
  such programs, so a negative answer to `main` answers the post negatively; a proof of `main`
  would give the circuits without an algorithm to build them.
* Bit costs. The post says "integers"; on a word RAM / bit model the honest analogue would
  have to bound integer sizes too. The algebraic model ignores them, as the post's own
  `n² log n` count for the FFT (which uses complex roots of unity on integer data) does.
* The root of unity. The case `ω = 1` is the ordinary convolution, which the post already
  handles, so the question is about a primitive root. The file uses `ω = exp(2πi/n)`. Any
  other primitive root is `exp(2πi c/n)` with `c` a unit mod `n`, and multiplying the first
  index of `X`, `Y` and `Z` by `c⁻¹` (a free permutation of registers that commutes with
  convolution in the first index) turns one twist into the other, so the choice does not
  matter. Exponents `j.val * a.val` match `ω^{ja}` because `ω^n = 1`.
* Indices. Indices are `Fin n`, whose subtraction is subtraction mod `n`, as in the post.
* Inputs. `Computes` asks for the right outputs on all integer blocks, as in the post. A
  program computes polynomials, and polynomials that agree on `ℤ^{2n²}` agree on `ℂ^{2n²}`, so
  this is the same as correctness on complex inputs.
* "In `n² log(n)^k` time for some fixed `k`" is read as `O(n² (log n)^k)`: one `k` and one
  constant `C` for all `n ≥ 2` (for `n = 1` the logarithm is `0`).
* Status. The comments under the post (user45564, and the OP: "My starting point was matrix
  multiplication, so I already have an equivalence") point out that the problem is
  equivalent to `n × n` matrix multiplication: a DFT in the second coordinate followed by a
  reindexing of each array (`O(n² log n)` operations, invertible with the same cost) turns
  the twisted convolution into one square matrix product and back. So `main` holds iff
  complex `n × n` matrices can be multiplied with `O(n² (log n)^k)` arithmetic operations,
  which would give matrix multiplication exponent `2` and is open.
-/

namespace OMA.S_mo_510737

/-- One instruction of a straight-line program over `ℂ`: a constant, or the sum or the
product of two earlier registers (given by their positions). -/
inductive Instr where
  | const (z : ℂ)
  | add (i j : ℕ)
  | mul (i j : ℕ)

/-- The value an instruction writes, given the registers so far (a missing register reads 0). -/
noncomputable def Instr.eval (regs : List ℂ) : Instr → ℂ
  | .const z => z
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0

/-- All registers after running `prog`: the inputs, then one register per instruction. -/
noncomputable def run (inputs : List ℂ) (prog : List Instr) : List ℂ :=
  prog.foldl (fun regs ins => regs ++ [ins.eval regs]) inputs

/-- Input layout: the entries of `X` row by row, then the entries of `Y` row by row. -/
def encode {n : ℕ} (X Y : Fin n → Fin n → ℂ) : List ℂ :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (X i)) ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (Y i))

/-- The primitive `n`-th root of unity `exp(2πi/n)`. -/
noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

/-- The twisted convolution `Z_{a,b} = ∑_{i,j} ω^{j a} X_{i,j} Y_{a-i,b-j}`, indices mod `n`. -/
noncomputable def twistedConv {n : ℕ} (X Y : Fin n → Fin n → ℂ) (a b : Fin n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, rootOfUnity n ^ (j.val * a.val) * X i j * Y (a - i) (b - j)

/-- The program `prog`, read at the registers `out a b`, computes the twisted convolution of
any two `n × n` blocks of integers. -/
def Computes (n : ℕ) (prog : List Instr) (out : Fin n → Fin n → ℕ) : Prop :=
  ∀ (X Y : Fin n → Fin n → ℤ) (a b : Fin n),
    (run (encode (fun i j => (X i j : ℂ)) (fun i j => (Y i j : ℂ))) prog).getD (out a b) 0 =
      twistedConv (fun i j => (X i j : ℂ)) (fun i j => (Y i j : ℂ)) a b

/-- There is a fixed `k` such that the twisted convolution of `n × n` blocks can be computed
with `O(n² (log n)^k)` arithmetic operations. -/
theorem main :
    ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, 2 ≤ n →
      ∃ (prog : List Instr) (out : Fin n → Fin n → ℕ),
        Computes n prog out ∧ (prog.length : ℝ) ≤ C * n ^ 2 * Real.log n ^ k := by
  sorry

end OMA.S_mo_510737
