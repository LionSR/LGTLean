/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Gauss
import LGTLean.Net.Syndrome.Levels

/-!
# The joint defect law for arbitrary finite groups

At a nonempty set of pins the observed process has independent
proper marginals. The correction to the full moment costs only
the group order. No commutative group structure is required.
-/

open Matrix Finset LGT.GroupElement ManyBody ManyBody.Syndrome
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}
variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [Fintype G] [DecidableEq G] {z : EuclideanSpace ℂ (E → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

local notation "ℋ" => EuclideanSpace ℂ (E → G)
local notation "q" => Fintype.card G

variable [DecidableEq P]

local notation "Q" => (check G plaq)
local notation "sites" => (Sum.inl : V → V ⊕ P)

omit [DecidableEq E] [Fintype V] [Fintype E] [DecidableEq G] in
private theorem cancel (hs : S.Nonempty) (ht : T ⊆ S) :
    (q : ℝ) ^ S.card * ((q : ℝ)⁻¹ ^ debit (S \ T) T) =
      (q : ℝ) ^ (S.card - T.card) + if T = S then (q : ℝ) - 1 else 0 := by
  have hq : (q : ℝ) ≠ 0 := by positivity
  by_cases he : T = S
  · subst T
    rw [debit, Finset.sdiff_self, ite_eq_left rfl, ite_eq_left rfl,
      Nat.sub_self, pow_zero, inv_pow]
    have h := pow_ne_zero (S.card - 1) hq
    conv_lhs => lhs; rw [← Nat.sub_add_cancel (card_pos.2 hs), pow_succ']
    rw [mul_assoc, mul_inv_cancel₀ h]
    ring
  have hr : S \ T ≠ ∅ := fun h ↦ he (Subset.antisymm ht (sdiff_eq_empty_iff_subset.1 h))
  rw [debit, ite_eq_right hr, Nat.sub_zero, ite_eq_right he, add_zero, inv_pow]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel (card_le_card ht), pow_add]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]

omit [Fintype V] in
/-- The full law in any simultaneous eigenbasis of the checks. -/
theorem neutral [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hs : S.Nonempty)
    (y : Outcomes Q) : Neutral (prob y.U (density G Λ S)) y.bad (S.image sites) q := by
  refine ⟨Fintype.card_pos, y.support (checks G plaq) (fun _ hj ↦ off hj), ?_⟩
  intro R hR
  have hc := card_sdiff_of_subset hR
  obtain ⟨T, ht, rfl⟩ := subset_image_iff.1 hR
  have he : T.image sites = S.image sites ↔ T = S :=
    (image_injective (Sum.inl_injective (β := P) (α := V))).eq_iff
  rw [← y.clean_weight (checks G plaq), joint hΛ ht, hc,
    card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inl_injective]
  simpa only [he] using cancel (G := G) hs ht

end LGT.QuantumDouble.Pinned

end
