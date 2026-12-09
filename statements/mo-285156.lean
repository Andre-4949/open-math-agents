import Mathlib

/-!
# Fibre Galois groups of a cover of `Y × S` over a connected base (complex/topological form)

Source: https://mathoverflow.net/questions/285156 ("Variation of Galois groups of a cover in
families", 2017-11-03, 0 answers). The question: "Fix an étale cover of `Y × S`, where `S` is
connected. We pull-back along inclusions of points into `S` to get a family of étale covers of
`Y`. Are the Galois groups of these covers isomorphic?"

Clarifications on the page:
* Jason Starr: "Perhaps you mean, for every geometric point `Spec κ → S`, you compute the Galois
  group of the finite etale cover of `κ`-schemes `X_κ → Y ×_{Spec k} Spec κ`." The asker replied
  "That is indeed what I mean". With non-geometric points the answer is no (the comment of
  PrimeRibeyeDeal: the cover of the `t`-line given by `X⁴ + X³ + X² + X + t` over `ℚ` has generic
  Galois group `S₄`, but the fibre at `t = 1` has Galois group `C₄`).
* The asker, after that comment: "If we require everything to be over the complexes is the
  situation simpler?"

Stated here: the question over `ℂ` (the asker's follow-up), with geometric points (the reading the
asker confirmed), in topological form. A connected complex variety `S` has path-connected
analytification, and by the Riemann existence theorem (SGA 1, Exp. XII) finite étale covers of a
complex variety are the same as finite covering spaces of its analytification, with the étale
Galois group of a cover equal to its topological monodromy group (the image of `π₁` in the
permutations of a fibre, which is the Galois group of the Galois closure of a connected cover).
So the statement takes:
* `Y`, `S` topological spaces, `S` path-connected, and `p : E → Y × S` a covering map with finite
  fibres (the finite étale cover of `Y × S`);
* the pull-back of `p` along `Y ≅ Y × {s} ⊆ Y × S` and its monodromy group at a base point `y₀`,
  i.e. the image of `π₁(Y, y₀) → π₁(Y × S, (y₀, s)) → Perm (p ⁻¹' {(y₀, s)})` (`fibreMonodromy`);
* "isomorphic" as abstract groups.
The topological form is more general than the variety case (any `Y`, any path-connected `S`), so a
proof answers the question over `ℂ`; a counterexample to it need not come from varieties.

Formalization notes:
* Points of `S` over `ℂ` are `ℂ`-points; other geometric points `Spec κ → S` (`κ ⊇ ℂ`
  algebraically closed) give the same groups in characteristic 0, which is not encoded here.
* If `Y` is disconnected, the monodromy group at `y₀` sees only the component of `y₀`; the post
  does not say which "Galois group" it means for a disconnected cover, and taking every
  `y₀ : Y` covers every component.
* The answer is known to depend on the setting, so this is not stated as open: over `ℂ` (and in
  characteristic 0) it is yes, because `π₁(Y × S) = π₁(Y) × π₁(S)`, so loops in `Y × {s}` and paths
  in `{y₀} × S` commute up to homotopy, and transport along a path from `s` to `s'` conjugates one
  monodromy group onto the other. In characteristic `p` with `Y` not proper it is no in general
  (the Artin–Schreier cover `z ^ p - z = s * y` of `𝔸¹ × 𝔸¹`: trivial monodromy at `s = 0`,
  `ℤ/p` at `s ≠ 0`), and with non-geometric points it is no (the comment's example above).

Credit: @yhay81 (earlier version: the Galois group of `X⁴ + X³ + X² + X + 1` over `ℚ` is cyclic
of order 4, the fibre at `t = 1` in the comment's example).
-/

namespace OMA.S_mo_285156

/-- The monodromy group at `y₀` of the pull-back of the covering `p : E → Y × S` to `Y × {s}`:
the image of `π₁(Y, y₀)` in the permutations of the fibre `p ⁻¹' {(y₀, s)}`. -/
noncomputable def fibreMonodromy {Y S E : Type} [TopologicalSpace Y] [TopologicalSpace S]
    [TopologicalSpace E] {p : E → Y × S} (cov : IsCoveringMap p) (y₀ : Y) (s : S) :
    Subgroup (Equiv.Perm (p ⁻¹' {(y₀, s)})) :=
  ((cov.monodromyPerm (y₀, s)).comp
    (FundamentalGroup.map ⟨fun y => (y, s), by fun_prop⟩ y₀)).range

theorem main :
    ∀ (Y S E : Type) [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace E]
      [PathConnectedSpace S] (p : E → Y × S) (cov : IsCoveringMap p),
      (∀ x : Y × S, (p ⁻¹' {x}).Finite) →
      ∀ (y₀ : Y) (s s' : S), Nonempty (fibreMonodromy cov y₀ s ≃* fibreMonodromy cov y₀ s') := by
  sorry

end OMA.S_mo_285156
