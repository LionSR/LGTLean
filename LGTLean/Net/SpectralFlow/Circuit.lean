/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correlations
import QICLean.Circuit.Model.Unitary

/-!
# States prepared by circuits of finite depth have a finite correlation range

A circuit geometry `Γ : QuantumCircuit.Geometry V` lists the cells, that is, the sets of sites on
which a single gate may act, and the cost of each. The depth of a circuit is the number of layers
with a gate of positive cost, and its gate count is the sum of the costs of its gates. Let `g` be a
pseudodistance on the finite set `V` of sites (`Geometry V D m`) such that any two sites of a cell
have distance at most `s` (`CellDiameterLE g Γ s`), and let all cells have positive cost.

`ClustersAt g x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all contractions `A`, `B`
supported in regions at distance more than `d`. If the unit vector `x` is obtained from a product
vector by a unitary circuit of depth at most `t`, then its correlations vanish beyond distance
`2 t s`: `ClustersAt g x (2 t s) 0`.

The factorization of expectation values in regions with disjoint backward light cones is
`QuantumCircuit.IsPreparedInDepth.dotProduct_mul_eq` in `QICLean.Circuit.Model.Unitary`. Here the
light cones are bounded in terms of the distance.

## Main definitions

* `ManyBody.SpectralFlow.CellDiameterLE`: the bound on the diameter of the cells.

## Main results

* `ManyBody.SpectralFlow.clustersAt_of_prepared`: the statement above.
-/

open Finset Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {m s t : ℕ} {D : ℝ}
  {g : ManyBody.SpectralFlow.Geometry V D m} {Γ : QuantumCircuit.Geometry V}
  {x : EuclideanSpace ℂ (Config X)}

/-- Any two sites of a cell of the circuit geometry `Γ` have distance at most `s`. -/
def CellDiameterLE (g : ManyBody.SpectralFlow.Geometry V D m)
    (Γ : QuantumCircuit.Geometry V) (s : ℕ) : Prop :=
  ∀ b, ∀ u ∈ Γ.cell b, ∀ v ∈ Γ.cell b, g.dist u v ≤ s

omit [DecidableEq V] in
theorem CellDiameterLE.mono (h : CellDiameterLE g Γ s) (hst : s ≤ t) :
    CellDiameterLE g Γ t := fun b u hu v hv ↦ (h b u hu v hv).trans hst

/-- If the cells have diameter at most `s`, then a site reached from the region `R` in `t` steps,
each of which adds all cells that meet the region, has distance at most `t s` from some site of
`R`. -/
theorem CellDiameterLE.exists_near [Fintype Γ.Cell] (h : CellDiameterLE g Γ s)
    (R : Finset V) (t : ℕ) (u : V) (hu : u ∈ Γ.neighbourhood^[t] R) :
    ∃ v ∈ R, g.dist u v ≤ t * s := by
  induction t generalizing u with
  | zero => exact ⟨u, hu, by rw [g.refl]; exact Nat.zero_le _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hu
    rcases mem_union.1 hu with hu | hu
    · obtain ⟨v, hv, hv'⟩ := ih u hu
      exact ⟨v, hv, hv'.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    obtain ⟨b, hb, hu⟩ := mem_biUnion.1 hu
    obtain ⟨w, hw⟩ := (mem_filter.1 hb).2
    obtain ⟨v, hv, hv'⟩ := ih w (mem_inter.1 hw).2
    refine ⟨v, hv, (g.triangle u w v).trans ?_⟩
    rw [Nat.succ_mul, add_comm _ s]
    exact Nat.add_le_add (h b u hu w (mem_inter.1 hw).1) hv'

/-- **Exact clustering.** Let the cells of `Γ` have diameter at most `s` and positive cost, and let
the unit vector `x` be prepared from a product vector by a unitary circuit of depth at most `t`.
Then the connected correlations of `x` between regions at distance more than `2 t s` vanish. -/
theorem clustersAt_of_prepared [Finite Γ.Cell] (h : CellDiameterLE g Γ s) (hpos : ∀ b, 0 < Γ.cost b)
    (hp : IsPreparedInDepth Γ t x.ofLp) (hx : ‖x‖ = 1) :
    ClustersAt g x (2 * (t * s)) 0 := by
  let _ := Fintype.ofFinite Γ.Cell
  intro R S hsep A hA B hB _ _
  have hd : Disjoint (Γ.neighbourhood^[t] R) (Γ.neighbourhood^[t] S) := by
    refine disjoint_left.2 fun u hu hv ↦ ?_
    obtain ⟨v, hv, h1⟩ := h.exists_near S t u hv
    obtain ⟨w, hw, h2⟩ := h.exists_near R t u hu
    have := g.triangle w u v
    have := g.symm w u
    have := hsep w hw v hv
    omega
  have hn : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hx]
    simp
  have he (F : Matrix (Config X) (Config X) ℂ) :
      expect x F = star x.ofLp ⬝ᵥ (F *ᵥ x.ofLp) := by
    rw [expect, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [he, he, he, hp.dotProduct_mul_eq hpos hn hd hA hB, sub_self, norm_zero]

end ManyBody.SpectralFlow

end
