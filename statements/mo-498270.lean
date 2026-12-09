import Mathlib

/-!
# Relative homotopy versus relative cohomology for maps of CW pairs

Source: https://mathoverflow.net/questions/498270 (Mark Grant, 25 July 2025; CC BY-SA 4.0)

The question (MathOverflow 498270, one revision, no answers) reads:
  Let `f : (X,A) → (Y,B)` be a map of CW pairs such that `π_i(f) : π_i(X,A) → π_i(Y,B)` is an
  isomorphism for `i < n` and an epimorphism for `i = n` (and for any choice of basepoint
  `a ∈ A`). Is it then true that for any local coefficient system `𝒢` on `Y` the induced map of
  relative cohomology groups with local coefficients
  `f^* : H^i(Y,B;𝒢) → H^i(X,A;f^*𝒢)` is an isomorphism for `i < n` and a monomorphism for
  `i = n`? I'd like a proof or a reference (or a counter-example!).

Non-degeneracy hypotheses. Relative homotopy groups are only defined at basepoints of `A`, and
a relative cube based at `a` lies in the path component of `a`. So without further hypotheses
the homotopy conditions say nothing when `A = ∅`, or about path components of `X` that miss
`A` or path components of `Y` that miss `B`. A first version of this statement had no such
hypotheses, and its accepted refutation used `X = ∅`, `Y` a point, `A = B = ∅`; another
refutation uses `X = A` a point, `Y` two points and `B` one of them (`H^0` fails). Neither says
anything about the homotopy-theoretic content of the question. `main` therefore also assumes
that `A` is nonempty and that every point of `X` (resp. `Y`) is joined by a path to a point of
`A` (resp. `B`). These hypotheses are not in the post. In the reading where the post's `i`
starts at `0` (with `π_0(X,A) = π_0(X)/π_0(A)`), they are stronger than the `i = 0` condition.
They only exclude trivial failures, and they make the claim weaker, so a refutation of `main`
refutes every reading of the post.

Status (known, false, informal). The answer is still "no". Let `p : S¹ → S¹` be `z ↦ z²`,
`X = Y = S¹`, `B = {1}` and `A = p⁻¹(B) = {1, -1}`, with two `0`-cells and two `1`-cells on
`X` and one of each on `Y` (`p` is cellular). A covering map has the homotopy lifting property,
so by Hatcher, Algebraic Topology, Theorem 4.41, `p_* : π_k(X, A, x₀) → π_k(Y, B, 1)` is a
bijection for every `k ≥ 1` and both basepoints `x₀ ∈ A`. So the hypotheses hold for every `n`.
With constant coefficients `ℤ`, cellular cochains give `H¹(Y,B) ≅ ℤ` and `H¹(X,A) ≅ ℤ²`, and
no homomorphism `ℤ → ℤ²` is onto. So `f^*` is not an isomorphism in degree `1`. In the indexing
below this refutes `main` at `n = 1`. This argument has not been formalized: Mathlib has no
ready-made CW structure on the circle, no covering-space computation of these relative homotopy sets,
and no computation of singular cohomology.
-/

namespace OMA.S_mo_498270

open CategoryTheory
open scoped unitInterval

universe u v w

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Cube (i : ℕ) := Fin i → I

/-- The distinguished face is the last coordinate equal to one.
All the other faces are fixed at the basepoint. -/
def IsRelativeCube (A : Set X) (a : X) {j : ℕ} (g : Cube (j + 1) → X) : Prop :=
  (∀ x, x (Fin.last j) = 1 → g x ∈ A) ∧
  (∀ x, (x (Fin.last j) = 0 ∨ ∃ k : Fin j, x k.castSucc = 0 ∨ x k.castSucc = 1) → g x = a)

abbrev RelativeCube (A : Set X) (a : X) (j : ℕ) :=
  {g : C(Cube (j + 1), X) // IsRelativeCube A a g}

def RelativeCubeHomotopic {A : Set X} {a : X} {j : ℕ} (g h : RelativeCube A a j) : Prop :=
  ∃ H : ContinuousMap.Homotopy g.val h.val, ∀ t, IsRelativeCube A a (fun x => H (t, x))

/-- Based relative homotopy in degree `j + 1`. -/
def RelativePi (A : Set X) (a : A) (j : ℕ) :=
  Quot (RelativeCubeHomotopic (A := A) (a := a.val) (j := j))

def RelativeCube.map {A : Set X} {B : Set Y} {a : A} {j : ℕ}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (g : RelativeCube A a.val j) :
    RelativeCube B (f a) j :=
  ⟨f.comp g.val, fun x hx => hf (g.property.1 x hx),
    fun x hx => congrArg f (g.property.2 x hx)⟩

def relativePiMap {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (a : A) (j : ℕ) : RelativePi A a j → RelativePi B ⟨f a, hf a.property⟩ j :=
  Quot.lift (fun g => Quot.mk _ (g.map f hf)) (by
    intro g h hab
    obtain ⟨H, hH⟩ := hab
    apply Quot.sound
    exact ⟨(ContinuousMap.Homotopy.refl f).comp H, fun t =>
      ⟨fun x hx => hf ((hH t).1 x hx), fun x hx => congrArg f ((hH t).2 x hx)⟩⟩)

abbrev LocalSystem (Y : Type v) [TopologicalSpace Y] :=
  FundamentalGroupoid Y ⥤ AddCommGrpCat.{w}

abbrev Simplex (i : ℕ) := stdSimplex ℝ (Fin (i + 1))

noncomputable def face {i : ℕ} (k : Fin (i + 2)) : C(Simplex i, Simplex (i + 1)) :=
  ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩

def firstVertex (i : ℕ) : Simplex i := stdSimplex.vertex (0 : Fin (i + 1))

def simplexSegment {i : ℕ} (a b : Simplex i) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, by
    apply (convex_stdSimplex ℝ _).segment_subset a.property b.property
    rw [← Path.range_segment]
    exact ⟨t, rfl⟩⟩
  continuous_toFun := (Path.segment a.val b.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a.val b.val).source
  target' := Subtype.ext (Path.segment a.val b.val).target

/-- The coefficients on the domain of `g` are the pullback of `G`. -/
abbrev Cochains (G : LocalSystem.{v,w} Y) (g : C(X, Y)) (i : ℕ) :=
  (s : C(Simplex i, X)) → G.obj ⟨g (s (firstVertex i))⟩

/-- Transport from vertex zero of a face back to vertex zero of the simplex.
For faces other than face zero this is transport along a constant path. -/
noncomputable def faceTransport (G : LocalSystem.{v,w} Y) (g : C(X, Y))
    {i : ℕ} (s : C(Simplex (i + 1), X)) (k : Fin (i + 2)) :
    G.obj ⟨g (s (face k (firstVertex i)))⟩ ⟶ G.obj ⟨g (s (firstVertex (i + 1)))⟩ :=
  G.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
    ((simplexSegment (face k (firstVertex i)) (firstVertex (i + 1))).map
      (g.comp s).continuous)))

noncomputable def coboundary (G : LocalSystem.{v,w} Y) (g : C(X, Y)) (i : ℕ) :
    Cochains G g i →+ Cochains G g (i + 1) where
  toFun c s := ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
    (faceTransport G g s k).hom (c (s.comp (face k)))
  map_zero' := by funext s; simp
  map_add' c d := by
    funext s
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

def relativeCochains (G : LocalSystem.{v,w} Y) (g : C(X, Y)) (A : Set X) (i : ℕ) :
    AddSubgroup (Cochains G g i) where
  carrier := {c | ∀ (s : C(Simplex i, X)), Set.range s ⊆ A → c s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hc hd := fun s hs => by simp [hc s hs, hd s hs]
  neg_mem' hc := fun s hs => by simp [hc s hs]

noncomputable def relativeCocycles (G : LocalSystem.{v,w} Y) (g : C(X, Y))
    (A : Set X) (i : ℕ) : AddSubgroup (Cochains G g i) :=
  relativeCochains G g A i ⊓ (coboundary G g i).ker

noncomputable def relativeCoboundaries (G : LocalSystem.{v,w} Y) (g : C(X, Y))
    (A : Set X) : (i : ℕ) → AddSubgroup (Cochains G g i)
  | 0 => ⊥
  | i + 1 => (relativeCochains G g A i).map (coboundary G g i)

/-- Singular cohomology of the pair, with the specified pulled-back coefficients. -/
abbrev RelativeCohomology (G : LocalSystem.{v,w} Y) (g : C(X, Y)) (A : Set X) (i : ℕ) :=
  (relativeCocycles G g A i) ⧸
    ((relativeCoboundaries G g A i).comap (relativeCocycles G g A i).subtype)

section Pullback

variable {Z : Type*} [TopologicalSpace Z]

def cochainPullback (G : LocalSystem.{v,w} Y) (g : C(X, Y)) (f : C(Z, X)) (i : ℕ) :
    Cochains G g i →+ Cochains G (g.comp f) i where
  toFun c s := c (f.comp s)
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def cocyclePullback (G : LocalSystem.{v,w} Y) (g : C(X, Y))
    {A : Set X} {D : Set Z} (f : C(Z, X)) (hf : Set.MapsTo f D A) (i : ℕ) :
    relativeCocycles G g A i →+ relativeCocycles G (g.comp f) D i where
  toFun c := ⟨cochainPullback G g f i c.val, by
    obtain ⟨hc, hz⟩ := c.property
    refine ⟨fun s hs => hc (f.comp s) ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hf (hs ⟨x, rfl⟩)
    · funext s
      exact congrFun hz (f.comp s)⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

noncomputable def cohomologyPullback (G : LocalSystem.{v,w} Y) (g : C(X, Y))
    {A : Set X} {D : Set Z} (f : C(Z, X)) (hf : Set.MapsTo f D A) (i : ℕ) :
    RelativeCohomology G g A i →+ RelativeCohomology G (g.comp f) D i := by
  apply QuotientAddGroup.map _ _ (cocyclePullback G g f hf i)
  intro c hc
  cases i with
  | zero =>
    change c.val ∈ (⊥ : AddSubgroup (Cochains G g 0)) at hc
    have h : c = 0 := Subtype.ext (AddSubgroup.mem_bot.mp hc)
    subst c
    exact AddSubgroup.zero_mem _
  | succ i =>
    change ∃ b ∈ relativeCochains G g A i, coboundary G g i b = c.val at hc
    obtain ⟨b, hb, hbc⟩ := hc
    change ∃ b' ∈ relativeCochains G (g.comp f) D i,
      coboundary G (g.comp f) i b' = cochainPullback G g f (i + 1) c.val
    refine ⟨cochainPullback G g f i b, ?_, ?_⟩
    · intro s hs
      apply hb (f.comp s)
      rintro _ ⟨x, rfl⟩
      exact hf (hs ⟨x, rfl⟩)
    · funext s
      exact congrFun hbc (f.comp s)

end Pullback

/--
Mark Grant asks whether a map of CW pairs that gives relative homotopy isomorphisms
below degree `n` and a surjection in degree `n`, at every basepoint in `A`,
induces relative cohomology isomorphisms below `n` and an injection in degree `n`
for every local system on `Y`. https://mathoverflow.net/questions/498270

The opening phrase about CW pairs uses Hausdorff CW complexes with subcomplexes.
The phrase about relative homotopy at a basepoint uses the standard positive-degree
cubical convention, with a pointed set in degree one. See Hatcher, Algebraic
Topology, §4.1. https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf#page=7
Thus `n + 1` is the positive cutoff and `j + 1` is a homotopy degree. Bijection
and surjection express the stated properties of the induced homotopy maps on
underlying sets. The sentence about local coefficients uses functors
from the fundamental groupoid to abelian groups and the singular cochain model
based at the first vertex. Cohomology degrees start at zero.

For the control calculation, include a circle as the second factor of a torus.
Take `A` to be its basepoint and `B` the first factor. Projection gives the inverse
on relative homotopy in every positive degree, since the first-coordinate
cube can contract to the basepoint by sliding its free face. With constant
integer coefficients the relative cellular calculation compares one torus
two-cell with zero circle two-cells. The torus attaching word has exponent
sum zero on the surviving edge, so the degree-two map has source ℤ and target 0.
An integer check of the relative cellular matrices gave cohomology ranks
`(0, 1, 1)` for the torus pair and `(0, 1, 0)` for the circle pair in degrees zero
through two. It compared the restriction of the surviving edge generator with
the restriction of the two-cell generator, which is zero.

The hypotheses `hA`, `hX` and `hY` are not in the post; they exclude the empty pair and path
components that the homotopy conditions cannot see. See the module header.
-/
theorem main : ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [Topology.CWComplex (Set.univ : Set X)]
    [Topology.CWComplex (Set.univ : Set Y)]
    (A : Topology.CWComplex.Subcomplex (Set.univ : Set X))
    (B : Topology.CWComplex.Subcomplex (Set.univ : Set Y))
    (f : C(X, Y)) (hf : Set.MapsTo f (A : Set X) (B : Set Y))
    (hA : (A : Set X).Nonempty)
    (hX : ∀ x : X, ∃ a ∈ (A : Set X), Joined x a)
    (hY : ∀ y : Y, ∃ b ∈ (B : Set Y), Joined y b) (n : ℕ)
    (hiso : ∀ (a : (A : Set X)) (j : ℕ), j + 1 < n + 1 →
      Function.Bijective (relativePiMap f hf a j))
    (hsurj : ∀ a : (A : Set X), Function.Surjective (relativePiMap f hf a n))
    (G : LocalSystem.{v,w} Y),
    (∀ i < n + 1, Function.Bijective (cohomologyPullback G (ContinuousMap.id Y) f hf i)) ∧
    Function.Injective (cohomologyPullback G (ContinuousMap.id Y) f hf (n + 1)) := by
  sorry

end OMA.S_mo_498270
