/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correlations
import QICLean.Circuit.Model.Unitary

/-!
# Finite-depth circuits have a finite correlation range

We use QICLean's gate cells, costs and preparation from arbitrary product vectors.
We apply `QuantumCircuit.IsPreparedInDepth.dotProduct_mul_eq` from
`QICLean.Circuit.Model.Unitary` to give a distance criterion on any of our finite geometries.

This belongs with the geometry and circuit tools in QICLean once their interface settles.
-/

open Finset Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {m s t : ℕ} {D : ℝ}
  {g : ManyBody.SpectralFlow.Geometry V D m} {Γ : QuantumCircuit.Geometry V}
  {x : EuclideanSpace ℂ (Config X)}

/-- Every pair in every gate cell has distance at most `s`. -/
def CellDiameterLE (g : ManyBody.SpectralFlow.Geometry V D m)
    (Γ : QuantumCircuit.Geometry V) (s : ℕ) : Prop :=
  ∀ b, ∀ u ∈ Γ.cell b, ∀ v ∈ Γ.cell b, g.dist u v ≤ s

omit [DecidableEq V] in
theorem CellDiameterLE.mono (h : CellDiameterLE g Γ s) (hst : s ≤ t) :
    CellDiameterLE g Γ t := fun b u hu v hv ↦ (h b u hu v hv).trans hst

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

/-- **Exact clustering** outside twice the depth times the maximum gate diameter. -/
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
