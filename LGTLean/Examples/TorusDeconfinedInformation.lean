/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusRectangle
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.PureGauge.DeconfinedInformation

/-!
# The topological term of a finite gauge theory in an annulus on the torus

On the `L × L` torus let `W` be the `l + 1` vertices of a straight segment. The links between `W`
and its complement are the links of an 't Hooft loop, a thin annulus around the segment for
`l + 2 ≤ L`. Let `C` be the link that starts at the first vertex of the segment on one side, `A` the
one at the last vertex on the same side, and `B` all others: two arcs that separate `A` from `C`, at
the distance `l`.

**Theorem** (`LGT.SquareTorus.log_card_center_le_conditionalMutualInformation`). For every finite
gauge group `G`, every normalized gauge-invariant wave function that vanishes off the flat
configurations satisfies `I(A : C | B) ≥ log |Z(G)|`, for every `L` and `1 ≤ l < L`. These wave
functions are the ground states of the quantum double, the deconfined fixed point of the lattice
gauge theory, all of them. For `ℤ_N` the bound is `log N`
(`LGT.SquareTorus.log_le_conditionalMutualInformation_zmod`).

The closed path is the boundary of the strip of `l` plaquettes on this side of the segment. It
passes the 't Hooft loop at `C` and at `A` only.
-/

open ManyBody

noncomputable section

namespace LGT

namespace SquareTorus

variable {L : ℕ}

theorem mem_links_sidePath {a : Bool} {x : ZMod L × ZMod L} {r : Bool} :
    ∀ {n : ℕ} {e : (ZMod L × ZMod L) × Bool}, e ∈ (sidePath a x r n).links →
      ∃ i < n, e = sideLink a x r i
  | 0, e, h => by simp [sidePath, Lattice.Path.links] at h
  | n + 1, e, h => by
    rw [sidePath, Lattice.Path.links_append, Lattice.Path.links_cast, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨i, hi, h1⟩ := mem_links_sidePath h
      exact ⟨i, by omega, h1⟩
    · exact ⟨n, by omega, by simpa [Lattice.Path.links] using h⟩

theorem links_rungPath (a : Bool) (x : ZMod L × ZMod L) (n : ℕ) :
    (rungPath a x n).links = {rungLink a x n} := by
  rw [rungPath, Lattice.Path.links_cast]
  simp [Lattice.Path.links]

/-- In a flat configuration the holonomies along the two sides of a strip agree up to the rungs. -/
theorem holonomy_sidePath_mul_rungLink {G : Type*} [Group G] {g : (ZMod L × ZMod L) × Bool → G}
    (hg : GroupElement.IsFlat (squareTorusPlaquettes L) g) (a : Bool) (x : ZMod L × ZMod L) :
    ∀ n : ℕ, (sidePath a x false n).holonomy g * g (rungLink a x n) =
      g (rungLink a x 0) * (sidePath a x true n).holonomy g
  | 0 => by simp
  | n + 1 => by
    have h1 : g (sideLink a x false n) * g (rungLink a x (n + 1)) =
        g (rungLink a x n) * g (sideLink a x true n) := by
      have h2 := hg (side a x false n)
      change (squarePlaquette (side a x false n)).holonomy g = 1 at h2
      rw [holonomy_squarePlaquette, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      have h3 (v : ZMod L × ZMod L) : v + unitVec false = (v.1 + 1, v.2) := by
        ext <;> simp [unitVec]
      have h4 (v : ZMod L × ZMod L) : v + unitVec true = (v.1, v.2 + 1) := by
        ext <;> simp [unitVec]
      rw [sideLink, rungLink, rungLink, sideLink, side_succ, side_true]
      cases a
      · simpa only [Bool.not_false, h3, h4] using h2
      · simpa only [Bool.not_true, h3, h4] using h2.symm
    rw [holonomy_sidePath_succ, holonomy_sidePath_succ, mul_assoc, h1, ← mul_assoc,
      holonomy_sidePath_mul_rungLink hg a x n, mul_assoc]

/-- The vertices of a segment. -/
def segment (a : Bool) (x : ZMod L × ZMod L) (l : ℕ) : Finset (ZMod L × ZMod L) :=
  (Finset.range (l + 1)).image (side a x false)

theorem side_true_notMem_segment (hL : 2 ≤ L) (a : Bool) (x : ZMod L × ZMod L) (l i : ℕ) :
    side a x true i ∉ segment a x l := by
  have : Fact (1 < L) := ⟨by omega⟩
  simp only [segment, Finset.mem_image, not_exists, not_and]
  intro j _ h
  cases a <;> simp [side, unitVec, Prod.ext_iff] at h

variable [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The topological term in an annulus on the torus.** Let `W` be a segment of `l + 1` vertices on
the `L × L` torus, `1 ≤ l < L`. Let `C` and `A` be the links that leave its first and its last
vertex on one side, and `B` the other links between `W` and its complement. Let `Ω` be a normalized
wave function that is gauge invariant and vanishes off the flat configurations, a ground state of
the quantum double of the finite group `G`. Then `I(A : C | B) ≥ log |Z(G)|`. -/
theorem log_card_center_le_conditionalMutualInformation {l : ℕ} (hl : 1 ≤ l) (hlL : l < L)
    (a : Bool) (x : ZMod L × ZMod L)
    {Ω : EuclideanSpace ℂ (Config fun _ : (ZMod L × ZMod L) × Bool ↦ G)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G),
      Ω (GroupElement.gaugeAct (Λ := squareTorus L) k g) = Ω g)
    (hflat : ∀ g, Ω g ≠ 0 → GroupElement.IsFlat (squareTorusPlaquettes L) g) :
    Real.log (Nat.card (Subgroup.center G)) ≤
      conditionalMutualInformation (fun _ : (ZMod L × ZMod L) × Bool ↦ G) Ω
        {rungLink a x l} {rungLink a x 0}
        ((squareTorus L).crossing (segment a x l) \ {rungLink a x l, rungLink a x 0}) := by
  have hne : rungLink a x l ≠ rungLink a x 0 := fun h ↦ by
    have h1 : ((l : ℕ) : ZMod L) = 0 := by
      cases a <;> simpa [rungLink, side, Prod.ext_iff] using h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd hl h1) (by omega)
  have hF {i : ℕ} (hi : i ≤ l) : side a x false i ∈ segment a x l :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have hT := side_true_notMem_segment (by omega : 2 ≤ L) a x l
  have hsF {i : ℕ} (hi : i < l) :
      sideLink a x false i ∉ (squareTorus L).crossing (segment a x l) := by
    rw [Lattice.mem_crossing, not_not, squareTorus_dst]
    refine iff_of_true (hF hi.le) ?_
    have h1 := hF (i := i + 1) hi
    rwa [side_succ] at h1
  have hsT (i : ℕ) : sideLink a x true i ∉ (squareTorus L).crossing (segment a x l) := by
    rw [Lattice.mem_crossing, not_not, squareTorus_dst]
    refine iff_of_false (hT i) ?_
    have h1 := hT (i + 1)
    rwa [side_succ] at h1
  have hr {i : ℕ} (hi : i ≤ l) : rungLink a x i ∈ (squareTorus L).crossing (segment a x l) := by
    rw [Lattice.mem_crossing, squareTorus_dst]
    intro h
    have h1 := h.1 (hF hi)
    have h2 := hT i
    rw [side_true] at h2
    exact h2 h1
  refine GroupElement.log_card_center_le_conditionalMutualInformation (Λ := squareTorus L)
    (W := segment a x l) ?_ ?_ ?_ ?_ hΩ (fun z g ↦ hinv _ g) (hF (Nat.zero_le l)) (hT 0)
    (rungPath a x 0) ((sidePath a x true l).append
      ((rungPath a x l).reverse.append (sidePath a x false l).reverse)) ?_ ?_ fun g hg ↦ ?_
  · simp
  · simpa using hne
  · simp
  · intro e he
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [links_rungPath, Finset.disjoint_singleton_left]
    simp [hne.symm]
  · refine Finset.disjoint_left.2 fun e he he' ↦ ?_
    have h1 : e ∈ (squareTorus L).crossing (segment a x l) ∧ e ≠ rungLink a x l := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or] at he'
      rcases he' with h | rfl
      exacts [⟨h.1, h.2.1⟩, ⟨hr (Nat.zero_le l), hne.symm⟩]
    rw [Lattice.Path.links_append, Lattice.Path.links_append, Lattice.Path.links_reverse,
      Lattice.Path.links_reverse, links_rungPath, Finset.mem_union, Finset.mem_union,
      Finset.mem_singleton] at he
    rcases he with he | he | he
    · obtain ⟨i, -, rfl⟩ := mem_links_sidePath he
      exact hsT i h1.1
    · exact h1.2 he
    · obtain ⟨i, hi, rfl⟩ := mem_links_sidePath he
      exact hsF hi h1.1
  · rw [Lattice.Path.holonomy_append, Lattice.Path.holonomy_append, Lattice.Path.holonomy_append,
      Lattice.Path.holonomy_reverse, Lattice.Path.holonomy_reverse, holonomy_rungPath,
      holonomy_rungPath, ← mul_assoc, ← holonomy_sidePath_mul_rungLink (hflat g hg) a x l]
    group

/-- **`ℤ_N` on the torus at the deconfined fixed point**: `I(A : C | B) ≥ log N` in the annulus of
`LGT.SquareTorus.log_card_center_le_conditionalMutualInformation`, for every normalized
gauge-invariant wave function that vanishes off the flat configurations. -/
theorem log_le_conditionalMutualInformation_zmod {N : ℕ} [NeZero N] {l : ℕ} (hl : 1 ≤ l)
    (hlL : l < L) (a : Bool) (x : ZMod L × ZMod L)
    {Ω : EuclideanSpace ℂ (Config fun _ : (ZMod L × ZMod L) × Bool ↦ Multiplicative (ZMod N))}
    (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ (k : ZMod L × ZMod L → Multiplicative (ZMod N)) (g : (ZMod L × ZMod L) × Bool →
      Multiplicative (ZMod N)), Ω (GroupElement.gaugeAct (Λ := squareTorus L) k g) = Ω g)
    (hflat : ∀ g, Ω g ≠ 0 → GroupElement.IsFlat (squareTorusPlaquettes L) g) :
    Real.log N ≤
      conditionalMutualInformation (fun _ : (ZMod L × ZMod L) × Bool ↦ Multiplicative (ZMod N)) Ω
        {rungLink a x l} {rungLink a x 0}
        ((squareTorus L).crossing (segment a x l) \ {rungLink a x l, rungLink a x 0}) := by
  have h1 := log_card_center_le_conditionalMutualInformation hl hlL a x hΩ hinv hflat
  have h2 : Nat.card (Subgroup.center (Multiplicative (ZMod N))) = N := by
    rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  rwa [h2] at h1

end SquareTorus

end LGT

end
