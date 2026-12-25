/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.PlanarApproximation
import LGTLean.States.PEPS.SubvolumeGauge

/-!
# Gauge-invariant projected entangled pair states near a gauge-invariant state

Let `Ω` be a normalized state on the links of the `L × L` square lattice, invariant under operators
`Θ x g` on the links at the vertex `x`, such as the gauge transformations at `x`. Let these
commute for different vertices, be closed under the adjoint, and commute with the cutoff of the
links to a finite set `s` of states. If a projected entangled pair state with bond dimensions at
most `b`, on the states in `s`, is within `ε < 1` of `Ω`, then **a projected entangled pair state
that is invariant under all `Θ x g`, with bond dimensions at most `|s|⁴ b`, is within `ε` of
`Ω`** (`LGT.LocalCutoff.HasNearbyPEPS.exists_invariant`).

*Proof.* The projection onto the invariant vectors is the product of the projections for the single
vertices. The links at a vertex `x` belong to `x` and to the vertices on the left and below, so
that the projection for `x` multiplies the bond dimensions of the two edges from `x` to these
vertices by the square of the number `|s|²` of states at a vertex. An edge is used for one vertex
`x` only. This is `LGT.LocalCutoff.HasNearbySitePEPS.exists_invariant` for the links.

The number `|s|⁴` is not optimal: the operators act on one of the two links of a neighbor only, so
that `|s|²` would do.
-/

open ManyBody Matrix LGT.FluxTail LGT.LocalCutoff LGT.PEPS TNLean.PEPS TNLean.PEPS.Approximation
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### The links at a vertex -/

namespace PlanarLinks

variable {L : ℕ}

/-- The vertex of the tensor network at which the gauge transformation at `x` is applied. -/
def hub (hL : 0 < L) (x : Fin (L + 1) × Fin (L + 1)) : SquareLatticeVertex L L :=
  (⟨min x.1 (L - 1), by omega⟩, ⟨min x.2 (L - 1), by omega⟩)

/-- The other vertices that carry a link at `x`. -/
def wings (hL : 0 < L) (x : Fin (L + 1) × Fin (L + 1)) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun u ↦ u ≠ hub hL x ∧ rectangleSiteEquiv L L u ∈ vertices (vertexStar x)

theorem adj_hub_of_mem_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : u ∈ wings hL x) :
    (squareLatticeGraph L L).Adj (hub hL x) u := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
  rw [mem_vertices_star] at h2
  have h3 := u.1.isLt
  have h4 := u.2.isLt
  have h5 : ¬((u.1 : ℕ) = min (x.1 : ℕ) (L - 1) ∧ (u.2 : ℕ) = min (x.2 : ℕ) (L - 1)) := fun h ↦
    h1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rw [squareLatticeGraph_adj]
  unfold squareLatticeHorizontalNeighbor squareLatticeVerticalNeighbor
  simp only [hub, Fin.ext_iff]
  omega

/-- A vertex with wings is the point `x` itself, and a wing has a smaller sum of coordinates. -/
theorem coord_of_mem_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : u ∈ wings hL x) :
    ((hub hL x).1 : ℕ) = x.1 ∧ ((hub hL x).2 : ℕ) = x.2 ∧
      (u.1 : ℕ) + u.2 + 1 = (x.1 : ℕ) + x.2 := by
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hu
  rw [mem_vertices_star] at h2
  have h3 := u.1.isLt
  have h4 := u.2.isLt
  have h5 : ¬((u.1 : ℕ) = min (x.1 : ℕ) (L - 1) ∧ (u.2 : ℕ) = min (x.2 : ℕ) (L - 1)) := fun h ↦
    h1 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  simp only [hub]
  omega

theorem mem_insert_hub_wings (hL : 0 < L) {x : Fin (L + 1) × Fin (L + 1)}
    {u : SquareLatticeVertex L L} (hu : rectangleSiteEquiv L L u ∈ vertices (vertexStar x)) :
    u ∈ insert (hub hL x) (wings hL x) := by
  by_cases h : u = hub hL x
  · exact Finset.mem_insert.2 (Or.inl h)
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hu⟩)

/-- **An edge is used for one vertex `x` only.** -/
theorem eq_of_isSpoke (hL : 0 < L) {x y : Fin (L + 1) × Fin (L + 1)}
    {e : Edge (squareLatticeGraph L L)} (hx : IsSpoke (hub hL x) (wings hL x) e)
    (hy : IsSpoke (hub hL y) (wings hL y) e) : x = y := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  · obtain ⟨a1, a2, a3⟩ := coord_of_mem_wings hL h2
    obtain ⟨b1, b2, b3⟩ := coord_of_mem_wings hL h4
    rw [← h1] at a1 a2
    rw [← h3] at b1 b2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-! ### The approximation -/

/-- **A gauge-invariant projected entangled pair state near a gauge-invariant state.** Let `Θ x g`
be bounded operators on the links at the vertices `x` that commute for different vertices, are
closed under the adjoint for every `x`, and commute with the cutoff of the links to the states in
`s`. Let `Ω` be a normalized vector that they leave invariant. If a multiple of a projected
entangled pair state on the states in `s` with bond dimensions at most `A L^c` is a unit vector
within `ε < 1` of `Ω`, then there is a multiple `χ` of one with bond dimensions at most
`|s|⁴ A L^c` that is a unit vector within `ε` of `Ω` and **invariant under all `Θ x g`**. -/
theorem _root_.LGT.LocalCutoff.HasNearbyPEPS.exists_invariant {κ : Type} {γ : Type*}
    (hL : 0 < L) {s : Finset κ} {A c ε : ℝ} {Ω : ConfigL2 (Link L) κ}
    (h : HasNearbyPEPS s A c ε Ω) (hΩ : ‖Ω‖ = 1) (hε : ε < 1)
    {Θ : Fin (L + 1) × Fin (L + 1) → γ → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    (hmem : ∀ x g, Θ x g ∈ (configNet (Link L) κ).region (vertexStar x))
    (hadj : ∀ x g, ∃ g', ContinuousLinearMap.adjoint (Θ x g) = Θ x g')
    (hcomm : ∀ x y, x ≠ y → ∀ g g', Commute (Θ x g) (Θ y g'))
    (hcut : ∀ x g ψ, cut (Set.range (boxConfig fun _ : Link L ↦ s)) (Θ x g ψ) =
      Θ x g (cut (Set.range (boxConfig fun _ : Link L ↦ s)) ψ))
    (hinv : ∀ x g, Θ x g Ω = Ω) :
    ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s))
      (B : Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ 2)) (z : ℂ), ‖χ‖ = 1 ∧
      ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ ε ∧ blockVector χ = z • pepsVector B ∧
      (∀ e, 0 < B.bondDim e) ∧
      (∀ e, (B.bondDim e : ℝ) ≤ (Fintype.card ↥s : ℝ) ^ 4 * A * (L : ℝ) ^ c) ∧
      ∀ x g, Θ x g (boxIncl (boxConfig fun _ : Link L ↦ s) χ) =
        boxIncl (boxConfig fun _ : Link L ↦ s) χ := by
  have _ : Nonempty (Link L) := ⟨((⟨0, hL⟩, ⟨0, hL⟩), 0)⟩
  obtain ⟨χ, B, z, h1, h2, -, h3, h4, h5, h6⟩ := HasNearbySitePEPS.exists_invariant h
    (fun v ↦ (card_links_eq v).le) hΩ hε (fun _ _ _ ↦ trivial) (S := vertexStar) (hub hL)
    (wings hL) (fun x u hu ↦ adj_hub_of_mem_wings hL hu) (fun _ _ _ ↦ eq_of_isSpoke hL)
    (fun x e he ↦ mem_insert_hub_wings hL (Finset.mem_image_of_mem _ he)) hmem hadj hcomm hcut
    (fun _ _ _ _ _ _ ↦ Iff.rfl) hinv
  exact ⟨χ, B, z, h1, h2, by rw [← embedVector_linkLabel, h3], h4, h5, h6⟩

end PlanarLinks

end LGT

end
