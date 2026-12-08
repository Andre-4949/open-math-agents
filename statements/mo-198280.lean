import Mathlib

/-!
# Adding a row to a uniformly random standard Young tableau

Source: https://mathoverflow.net/questions/198280
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

Alex R. attaches a new first row of width `μ ≥ λ₁` to a partition `λ`, giving
`ν = μ ∪ λ`, and recalls `f_ν = f_λ · (|λ|+μ)!/|λ|! · 1/∏ⱼ h(1,j)`.

Question 1 (as edited in revision 3): "Is there a direct way to go from uniformly
random `T_λ` to `T_{λ∪μ}`? In other words, given an SYT `t ∈ T_λ`, is it possible
to construct a uniformly random `q ∈ T_{μ∪λ}`? OR, is it possible to go from
uniformly random `q` to uniformly random `t` by killing off row `μ` and then
applying a flattening procedure to the rest of the entries?"

Question 2: "it looks like there's a bijection between `T_{μ∪λ}` and the pair
`(T_λ, H)` where `H` is some space of multiplicities with
`|H| = (|λ|+μ)!/|λ|! · 1/∏ⱼ h(1,j)`."

The post has no answers and no comments.

Formalization notes.

* A partition is a list of positive, weakly decreasing row lengths `rows`; the
  new first row has length `width ≥` every row. `tableaux rows` is the set of
  standard Young tableaux: a labelling of the cells (listed row by row, left to
  right) by `0, …, n-1` that increases along rows and down columns.
* First conjunct (Question 1). Killing the first row of `q ∈ T_ν` leaves a
  standard filling of `λ` by `n - μ` of the labels; "flattening" it is
  standardization (relabel by rank). `StdLower width rows q t` says that `t` is
  that flattening: the cell `(i,j)` of `λ` and the cell `(i+1,j)` of `ν`
  correspond, and labels compare the same way in `t` and in `q`. It is the
  graph of a function `T_ν → T_λ`. The pushforward of the uniform distribution
  on `T_ν` is uniform on `T_λ` exactly when every fibre has `f_ν / f_λ`
  elements, which is `RestrictionUniform`, stated without division as
  `f_λ · #fibre(t) = f_ν`. The first conjunct says this fails for some shape.
* Why this reading of "a direct way". With no link between `t` and `q`, the
  forward half is trivially possible: ignore `t` and sample `q` on its own. A
  correspondence with auxiliary uniform seeds,
  `T_λ × A ≃ T_ν × B`, exists as soon as `f_λ |A| = f_ν |B|`, so a bare
  existence claim of that form only restates the counting identity. The only
  construction-independent link the post names is the "OR" alternative: `q`
  restricts and flattens to `t`. Under that link the forward half is
  equivalent to `RestrictionUniform`: if a random `q` with `StdLower q t` is
  uniform whenever `t` is uniform, then `P(q) = K(t,q)/f_λ`, so
  `K(t,q) = f_λ/f_ν` on the fibre of `t`, so every fibre has `f_ν/f_λ` elements.
  Conversely, uniform fibres let one pick `q` uniformly in the fibre of `t`.
  So the first conjunct answers both halves of Question 1 under that link.
* Whether a "natural" construction exists that does not satisfy the link is
  not a yes/no question. An answer of that kind follows from the
  Novelli–Pak–Stoyanovskii bijection: run its transposed version (rows from the
  bottom, right to left) and stop before the first row. The first-row stages
  then give a bijection `T_λ × {ordered μ-tuples of distinct labels} ≃
  T_ν × {hook data on the first row}`. That map is a specific algorithm, and its
  bijectivity is a consequence of the NPS theorem, so it is not stated here.
* For `λ = (2,1)` and `μ = 2` the counts are `f_λ = 2` and `f_ν = f_{(2,2,1)} = 5`,
  so no fibre size and no factor `k` can work. This one example refutes both
  `RestrictionUniform` and the product in Question 2. Restriction also fails
  when `f_λ ∣ f_ν`, for example `λ = (2,1)`, `μ = 3` (`f = 2, 16`, fibres 7 and 9).
* Second conjunct (Question 2): the factorization `T_ν ≃ T_λ × Fin k` is not
  possible for every shape. This conjunct is unchanged from the earlier
  version. Logically it implies the first conjunct (uniform fibres of size `k`
  would give `T_ν ≃ T_λ × Fin k`), but the two conjuncts record the two
  questions separately.
* The earlier first conjunct, `T_λ × Fin (f_ν/g) ≃ T_ν × Fin (f_λ/g)` with
  `g = gcd(f_λ, f_ν)`, holds for any two finite types, since both sides have
  `f_λ f_ν / g` elements. It said nothing about tableaux, so it was replaced.
-/

namespace OMA.S_mo_198280

/-- An enumeration of the cells of a fixed Young diagram, in (row,column) coordinates. -/
abbrev CellLayout (n : ℕ) := Fin n → ℕ × ℕ

/-- The labels 1 through n, zero-indexed in Lean, strictly increasing within rows and columns. -/
def standard {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ((c i).1 = (c j).1 ∧ (c i).2 < (c j).2) ∨
         ((c i).2 = (c j).2 ∧ (c i).1 < (c j).1) → p i < p j

instance {n : ℕ} (c : CellLayout n) (p : Equiv.Perm (Fin n)) : Decidable (standard c p) :=
  by unfold standard; infer_instance

def fillings {n : ℕ} (c : CellLayout n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (standard c)

/-- Cells are listed by row, from left to right in each row. -/
def cells (rows : List ℕ) : List (ℕ × ℕ) :=
  rows.zipIdx.flatMap fun (width,i) => (List.range width).map fun j => (i,j)

def tableaux (rows : List ℕ) := ↥(fillings (cells rows).get)

instance (rows : List ℕ) : Fintype (tableaux rows) := inferInstanceAs (Fintype (↥(fillings _)))

/-- `t` is the flattening of `q` with its first row removed: the cell `(i,j)` of `rows`
corresponds to the cell `(i+1,j)` of `width :: rows`, and labels compare alike. -/
def StdLower (width : ℕ) (rows : List ℕ) (q : tableaux (width :: rows)) (t : tableaux rows) :
    Prop :=
  ∀ (a b : Fin (cells rows).length) (a' b' : Fin (cells (width :: rows)).length),
    (cells (width :: rows)).get a' = (((cells rows).get a).1 + 1, ((cells rows).get a).2) →
    (cells (width :: rows)).get b' = (((cells rows).get b).1 + 1, ((cells rows).get b).2) →
    (t.1 a < t.1 b ↔ q.1 a' < q.1 b')

instance (width : ℕ) (rows : List ℕ) (q : tableaux (width :: rows)) (t : tableaux rows) :
    Decidable (StdLower width rows q t) :=
  by unfold StdLower; infer_instance

/-- Killing the first row and flattening sends the uniform distribution on the larger
tableaux to the uniform distribution on the smaller ones: every fibre has `f_ν / f_λ`
elements. -/
def RestrictionUniform (width : ℕ) (rows : List ℕ) : Prop :=
  ∀ t : tableaux rows,
    Fintype.card (tableaux rows) * (Finset.univ.filter fun q => StdLower width rows q t).card =
      Fintype.card (tableaux (width :: rows))

theorem main :
    ¬ (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      RestrictionUniform width rows) ∧
    ¬ (∀ (rows : List ℕ) (width : ℕ), (∀ a ∈ rows, 0 < a) → 0 < width → rows.Pairwise (· ≥ ·) → (∀ a ∈ rows, a ≤ width) →
      ∃ k : ℕ, Nonempty (tableaux (width :: rows) ≃ tableaux rows × Fin k)) := by
  sorry

end OMA.S_mo_198280
