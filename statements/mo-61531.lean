import Mathlib

/-!
# Two vertex-disjoint cycles of half length in cubic graphs

Source: https://mathoverflow.net/questions/61531
Credit: @romechenko

The question (one revision, no answers): "Finding a connected 2-factor
that contains every node in cubic graphs is NP-complete since it is
equivalent to the Hamiltonian cycle problem. I'm interested in the
complexity of finding vertex disjoint 2-factors with equal cardinality
in cubic graphs. [...] Also, What is the complexity of finding vertex
disjoint 2-factors with equal cardinality in planar cubic bipartite
graphs? Is it NP-complete?" The asker's only comment: "NP-completeness
refers to the decision version of the problem."

Formalization notes.
* Reading of "vertex disjoint 2-factors with equal cardinality". Two
  2-factors in the usual (spanning) sense cannot be vertex disjoint, so
  the phrase needs a reading. The asker cross-posted the same text two
  days later as cstheory.stackexchange.com/questions/6107 ("I posted
  this on mathoverflow but with no luck"). There a commenter asked
  whether a single 2-factor split into two equal groups of cycles was
  meant, another said the asker "wants to find two vertex-disjoint
  (|V|/2)-cycles", and the asker then edited the question (revision 3)
  to "finding two vertex-disjoint (|V|/2)-cycles in cubic graphs" and
  "(|V|/2)-cycles with equal cardinality in planar cubic bipartite
  graphs". This file uses that clarified reading: `G` has two
  vertex-disjoint cycles, each of length (= number of vertices) `n / 2`.
  Together they cover all `n` vertices, so they form a 2-factor with
  exactly two cycles of equal length.
* The earlier version of this file let the two vertex sets miss
  vertices and allowed several cycles per side. Then every large enough
  cubic graph is a YES instance (Erdős–Pósa plus pigeonhole on unions
  of disjoint cycles), so that `main` was equivalent to P = NP.
* The other reading ("one 2-factor whose cycles split into two groups of
  `n / 2` vertices each") is a different problem on small graphs
  (12-vertex cubic graphs separate the two), and the asker's edit chose
  the two-cycle reading, so it is not used.
* Graphs need not be connected; neither question asks for it.
* `Planar` is a straight-line crossing-free drawing (equivalent to
  planarity by Fáry's theorem); `Bipartite` is 2-colourability.
* NP-completeness uses polynomial-time many-one reductions of Boolean
  strings, with the Turing machines of `Turing.TM2ComputableInPolyTime`.
* Status: known, not open. An accepted answer on cstheory 6107 proves
  NP-completeness for cubic graphs, and a comment there notes that two
  disjoint copies of a Hamiltonian-cycle instance already work. The same
  two-copy reduction, from Hamiltonicity of 2-connected cubic planar
  bipartite graphs (Akiyama–Nishizeki–Saito, J. Inf. Process. 3 (1980)
  73–76), gives the planar bipartite case.
-/

namespace OMA.S_mo_61531

def pairCode (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x ++ y

def PolyTime {A : Type} (encode : A → List Bool) (f : List Bool → A) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime id encode f)

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (accept : List Bool → Bool),
    PolyTime (fun b => [b]) accept ∧
    ∀ x, x ∈ L ↔ ∃ y : List Bool, y.length ≤ p.eval x.length ∧ accept (pairCode x y) = true

def IsNPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ ∀ K : Set (List Bool), InNP K →
    ∃ reduce : List Bool → List Bool, PolyTime id reduce ∧ ∀ x, x ∈ K ↔ reduce x ∈ L

noncomputable def graphCode {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

def Regular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).ncard = d

/-- `G` has two vertex-disjoint cycles, each of length `n / 2`. -/
def TwoHalfCycles {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v), c.IsCycle ∧ d.IsCycle ∧
    2 * c.length = n ∧ 2 * d.length = n ∧ Disjoint c.support.toFinset d.support.toFinset

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Bool, ∀ a b, G.Adj a b → f a ≠ f b

theorem main :
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ TwoHalfCycles G} ∧
    IsNPComplete {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), x = graphCode G ∧
      Regular G 3 ∧ Planar G ∧ Bipartite G ∧ TwoHalfCycles G} := by
  sorry

end OMA.S_mo_61531
