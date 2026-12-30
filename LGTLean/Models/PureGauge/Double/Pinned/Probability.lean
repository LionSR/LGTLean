/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Project
import LGTLean.Net.Syndrome.Pure
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# Probabilities for a partially gauged vacuum

Each independent pin costs one factor of the group order in probability.
In the squared norm one of the factors is cancelled by the increase
in orbit size. The inner product on nested supports does this directly.
-/

open Matrix Finset LGT.GroupElement ManyBody ManyBody.Syndrome
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}
variable [DecidableEq V] [DecidableEq E] [Fintype E]
  [Fintype G] {z : EuclideanSpace ℂ (E → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

local notation "ℋ" => EuclideanSpace ℂ (E → G)
local notation "q" => Fintype.card G

theorem probability [DecidableEq G] [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j))
    (hd : Disjoint T R)
    (hW : ∀ v ∈ T, ∀ u ∈ W, vertexAverage Λ v u = u) (hw : wave G Λ R ∈ W) :
    (W.starProjectionMatrix * density G Λ (T ∪ R)).trace.re =
      (q : ℝ)⁻¹ ^ debit R T := by
  have he : (W.starProjectionMatrix * density G Λ (T ∪ R)).trace =
      (q : ℂ)⁻¹ ^ debit R T * (density G Λ (T ∪ R)).trace := by
    rw [density, pure_trace, trace_vecMulVec]
    change _ = _ * ⟪state G Λ (T ∪ R), state G Λ (T ∪ R)⟫_ℂ
    rw [state, map_smul, project hΛ hd hW hw, inner_smul_right, inner_smul_right,
      inner_smul_left, nested (subset_union_right (s₁ := T) (s₂ := R)),
      inner_smul_right, inner_smul_left]
    ring
  rw [he, trace_density, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, Complex.ofReal_re]

variable [DecidableEq G] [Fintype V]

theorem ground_wave (plaq : P → Σ v : V, Λ.Path v v) : wave G Λ ∅ ∈ doubleCode G plaq := by
  rw [mem_doubleCode]
  simpa only [wave, WithLp.ofLp_toLp, funext (fun x : E → G ↦ propext
    (empty (Λ := Λ) (x := x)))] using vacuum_ground G plaq

theorem ground_star (hz : z ∈ doubleCode G plaq) (v : V) : vertexAverage Λ v z = z := by
  ext x
  rw [vertexAverage_apply]
  have he := (mem_doubleCode.1 hz).gauge
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := G)) _

/-- Exact ground-space probability for any connected lattice,
including the one-vertex case and arbitrary plaquette families. -/
theorem ground (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (S : Finset V) :
    ((doubleCode G plaq).starProjectionMatrix * density G Λ S).trace.re =
      (q : ℝ)⁻¹ ^ (S.card - 1) := by
  have h := probability hΛ (disjoint_empty_right S) (fun v _ _ hz ↦ ground_star hz v)
    (ground_wave (G := G) plaq)
  simpa [debit] using h

theorem weight (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (S : Finset V) :
    ‖(doubleCode G plaq).starProjection (state G Λ S)‖ ^ 2 =
      (q : ℝ)⁻¹ ^ (S.card - 1) := by
  rw [← pure_weight]
  exact ground hΛ S

end LGT.QuantumDouble.Pinned

end
