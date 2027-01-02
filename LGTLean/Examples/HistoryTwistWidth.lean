/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTwistWindow
import LGTLean.Net.TwistRatio

/-!
# Width of the finite-volume twist crossover

At two couplings on the same finite torus, bound the weight of the high-density
tail at the smaller coupling and of the low-density tail at the larger one. In
the product of the bounds the partition sums cancel. Thus the transition between
two fixed quantiles has width at most a constant over the spacetime volume. Its
location requires the separate comparison with the infinite-volume pressure.
-/

open Filter Topology Finset

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts HomogeneousClusters

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r K : ℕ}
    [NeZero ℓ] [NeZero r] {a b c ε : ℝ} {γ γ' : Fin 2 → Dual G} {k k' : Dual G}

/-- Product bound for the tails at two distinct magnetic couplings. -/
private theorem MeshControl.product_le (hmb : MeshControl G ℓ r a b)
    (hmc : MeshControl G ℓ r a c) (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c)
    (h1 : 1 ≤ K) (hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (h : γ ≠ 1 ∨ k ≠ 1) (γ' : Fin 2 → Dual G) (k' : Dual G)
    (hε : mixedBound (Fintype.card G) (2 * ℓ) K ≤ ε) :
    max (SpaceTime.prob (M := 2 * ℓ) (T := 2 * ℓ * r) (Dual G) (Fintype.card G) a b r
      (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty) - ε) 0 *
    max (1 - SpaceTime.prob (M := 2 * ℓ) (T := 2 * ℓ * r) (Dual G) (Fintype.card G) a c r
      (fun O ↦ (slitSpins γ' (fun _ ↦ k') O).Nonempty) - ε) 0 ≤
      (4 * (Fintype.card G : ℝ) ^ 3) ^ 2 *
        Real.exp (-((meshCoupling r c - meshCoupling r b) * (2 * ℓ) ^ 3 / 2)) := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  have hx : 0 < x := by unfold x; positivity
  let Z := fun t ↦ ∑ g : Site ℓ r → G, tilted x (meshCoupling r t) g
  have hZb : 0 < Z b := sum_tilted_pos hx _
  have hZc : 0 < Z c := sum_tilted_pos hx _
  have hbc' : meshCoupling r b ≤ meshCoupling r c := by
    unfold meshCoupling
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by gcongr)) hr.le
  let d := (meshCoupling r c - meshCoupling r b) * (2 * ℓ) ^ 3
  let p := Real.exp (-(d * (3 / 4))) * Z c / Z b
  let q := Real.exp (d / 4) * Z b / Z c
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hP := hmb.compatible_le ha hb h1 (by omega) hL h (ε := p) (by
    refine (sum_high_le hx.le hbc').trans ?_
    change Real.exp (-(d * (3 / 4))) * Z c ≤ (p + _) * Z b
    rw [add_mul, show p * Z b = Real.exp (-(d * (3 / 4))) * Z c from
      div_mul_cancel₀ _ hZb.ne']
    exact le_add_of_nonneg_right (by positivity))
  have hQ := hmc.incompatible_le ha (hb.trans_le hbc) h1 hn hL γ' k' (ε := q) (by
    refine (sum_low_le hx.le hbc').trans ?_
    change Real.exp (d / 4) * Z b ≤ (q + _) * Z c
    rw [add_mul, show q * Z c = Real.exp (d / 4) * Z b from
      div_mul_cancel₀ _ hZc.ne']
    exact le_add_of_nonneg_right (by positivity))
  let C := 4 * (Fintype.card G : ℝ) ^ 3
  have hC : 0 ≤ C := by unfold C; positivity
  refine (mul_le_mul (max_le (sub_le_iff_le_add.mpr (hP.trans (add_le_add le_rfl hε)))
      (mul_nonneg hC hp)) (max_le (sub_le_iff_le_add.mpr (hQ.trans (add_le_add le_rfl hε)))
      (mul_nonneg hC hq)) (le_max_right _ _) (mul_nonneg hC hp)).trans_eq ?_
  have hpq : p * q = Real.exp (-(d / 2)) := by
    rw [show -(d / 2) = -(d * (3 / 4)) + d / 4 by ring, Real.exp_add]
    unfold p q
    field_simp
  rw [mul_mul_mul_comm, hpq, sq]

/-- **Thermal rounding bound.** The two spacetime twists may differ. The
magnetic couplings and the size are fixed before the limit in time. -/
theorem twistRatio_product_le (ha : 0 < a) (hb : 0 < b) (hbc : b ≤ c)
    (hmb : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a b)
    (hmc : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a c)
    (h1 : 1 ≤ K) (hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (h : γ ≠ 1 ∨ k ≠ 1) (γ' : Fin 2 → Dual G) (k' : Dual G)
    (hε : mixedBound (Fintype.card G) (2 * ℓ) K ≤ ε) :
    max (twistRatio (2 * ℓ) γ k a b - ε) 0 * max (1 - twistRatio (2 * ℓ) γ' k' a c - ε) 0 ≤
      (4 * (Fintype.card G : ℝ) ^ 3) ^ 2 * Real.exp (-((c - b) * (2 * ℓ) ^ 3 / 2)) := by
  have hU := (ratio_limit (ℓ := ℓ) (γ := γ) (k := k) a hb).sub_const ε
  have hV := ((ratio_limit (ℓ := ℓ) (γ := γ') (k := k') a
    (hb.trans_le hbc)).const_sub 1).sub_const ε
  have ht := ((tendsto_meshCoupling c).sub (tendsto_meshCoupling b)).mul_const ((2 * ℓ : ℝ) ^ 3)
  refine le_of_tendsto_of_tendsto
    ((hU.max (tendsto_const_nhds (x := 0))).mul (hV.max (tendsto_const_nhds (x := 0))))
    ((ht.div_const 2).neg.rexp.const_mul ((4 * (Fintype.card G : ℝ) ^ 3) ^ 2)) ?_
  filter_upwards [hmb, hmc, eventually_gt_atTop 0] with r hm hm' hr
  have : NeZero r := ⟨hr.ne'⟩
  simp only [dite_eq_right hr.ne']
  exact MeshControl.product_le hm hm' ha hb hbc h1 hn hL h γ' k' hε

end LGT.HistoryCells

end
