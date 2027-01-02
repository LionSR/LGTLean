/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldChains

/-!
# The energies of the regimes, for short steps

For half a slab let `α` and `γ` be the couplings of the links and vertices, `β` that of the flat
plaquettes and `η` that of the aligned links, and let `q` be the order of the group. Per plaquette
confinement has the weight `2 α + γ`, topological order `β + γ`, and the Higgs regime `β + 2 η`.
The energy inequality `LGT.MatterCells.HasEnergy` holds

* `LGT.MatterCells.eventually_hasEnergy_two`: if both regimes are allowed, for short steps, if
  `β + log q < 2 α`;
* `LGT.MatterCells.hasEnergy_higgs`: **if only the Higgs regime is allowed**, for all steps, if
  `γ + 4 log q ≤ 2 η` and `2 α + γ + 4 log q ≤ β + 2 η`;
* `LGT.MatterCells.eventually_hasEnergy_confinement`: **if only confinement is allowed**, for short
  steps, if `β + 4 log q < 2 α` and `β + 2 η + 4 log q < 2 α + γ`.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.MatterCells

variable {G : Type*} [Group G] [Fintype G] {ℓ : ℕ} [NeZero ℓ] {α β γ η : ℝ}

/-- For short steps the weight `(1 + α/r)² (1 + γ/r)` is larger than `e^{u/r}`, if
`u < 2 α + γ`. -/
theorem eventually_exp_le {u : ℝ} (h : u < 2 * α + γ) :
    ∀ᶠ r : ℕ in atTop, Real.exp (u / r) ≤ (1 + α / r) ^ 2 * (1 + γ / r) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + α * s) ^ 2 * (1 + γ * s) - Real.exp (u * s))
      (2 * α + γ - u) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + α * s) ^ 2) (2 * α) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1).fun_pow 2
      simpa using this
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (u * s)) u 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul u).exp
      simpa using this
    have h4 : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul γ).const_add 1
      simpa using this
    have h5 := (h2.fun_mul h4).fun_sub h3
    simpa using h5
  have h4 := VariableRates.eventually_pos h1 (by simp) (by linarith)
  have h5 := (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually h4
  filter_upwards [h5] with r h6
  simp only [comp_apply] at h6
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linarith

theorem exp_half_sq (β r : ℝ) : Real.exp (β / (2 * r)) ^ 2 = Real.exp (β / r) := by
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  rw [mul_comm 2 r, ← div_div]
  ring

theorem exp_quarter_pow (η r : ℝ) :
    (Real.exp (η / (4 * r)) ^ 4) ^ 2 = Real.exp (2 * η / r) := by
  rw [← pow_mul, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  rw [mul_comm 4 r, ← div_div]
  ring

theorem exp_gain_pow (x r : ℝ) : Real.exp (x / r) ^ 4 = Real.exp (4 * x / r) := by
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **Both regimes are allowed.** -/
theorem eventually_hasEnergy_two (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hα0 : 0 ≤ α)
    (h : β + Real.log (Fintype.card G) < 2 * α) :
    ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun _ ↦ True) α β γ η r := by
  have hlq : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
  filter_upwards [eventually_exp_le (α := α) (γ := 0)
    (u := β + Real.log (Fintype.card G)) (by linarith)] with r h1
  rw [zero_div, add_zero, mul_one] at h1
  intro A B Λ w H S U hS p
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hα1 : 0 ≤ α / r := by positivity
  refine share_twoKind_le (one_le_pow₀ (Real.one_le_exp (by positivity)))
    (one_le_pow₀ (Real.one_le_exp (by positivity))) (by linarith [H.links]) H.vertices H.order_le
      H.confinement_le H.higgs_le (by rw [H.gain]; exact Real.one_le_exp (by positivity)) H.gain_le
        H.gain_le_vertex ?_ hS p
  rw [exp_half_sq, H.gain, ← Real.exp_add, ← add_div]
  exact h1.trans (pow_le_pow_left₀ (by linarith) H.links 2)

/-- **Only the Higgs regime is allowed.** -/
theorem hasEnergy_higgs (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hη : 0 ≤ η)
    (h1 : γ + 4 * Real.log (Fintype.card G) ≤ 2 * η)
    (h2 : 2 * α + γ + 4 * Real.log (Fintype.card G) ≤ β + 2 * η) {r : ℝ} (hr : 0 ≤ r) :
    HasEnergy G ℓ (RegimeKind fun κ ↦ κ = true) α β γ η r := by
  have hlq : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
  intro A B Λ w H S U hS p
  have hα1 : 0 ≤ α / r := by positivity
  have hγ1 : 0 ≤ γ / r := by positivity
  have hw1 : 1 ≤ w := by rw [H.gain]; exact Real.one_le_exp (by positivity)
  have hw0 : 0 ≤ w ^ 4 := by positivity
  obtain ⟨e, he, e1, e2, -, e4⟩ := H.factor
  have f1 : ∀ x : ℝ, 1 + x / r ≤ Real.exp (x / r) := fun x ↦ by
    linarith [Real.add_one_le_exp (x / r)]
  have hw : w ^ 4 = Real.exp (4 * Real.log (Fintype.card G) / r) := by rw [H.gain, exp_gain_pow]
  refine share_higgs_le (one_le_pow₀ (Real.one_le_exp (by positivity)))
    (one_le_pow₀ (Real.one_le_exp (by positivity))) (by linarith [H.links]) H.vertices ?_ ?_
      H.higgs_le hw1 H.gain_le hS p
  · have h3 : (1 + γ / r) * w ^ 4 ≤ (Real.exp (η / (4 * r)) ^ 4) ^ 2 := by
      calc _ ≤ Real.exp (γ / r) * w ^ 4 := mul_le_mul_of_nonneg_right (f1 γ) hw0
        _ = Real.exp ((γ + 4 * Real.log (Fintype.card G)) / r) := by
            rw [hw, ← Real.exp_add, add_div]
        _ ≤ _ := by
            rw [exp_quarter_pow]
            exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right h1 hr)
    calc _ = Real.exp (β / (2 * r)) ^ 2 * B * w ^ 4 := by ring
      _ ≤ Real.exp (β / (2 * r)) ^ 2 * (1 + γ / r) * e * w ^ 4 :=
          mul_le_mul_of_nonneg_right e2 hw0
      _ = Real.exp (β / (2 * r)) ^ 2 * ((1 + γ / r) * w ^ 4) * e := by ring
      _ ≤ Real.exp (β / (2 * r)) ^ 2 * (Real.exp (η / (4 * r)) ^ 4) ^ 2 * e := by gcongr
      _ ≤ Λ := e4
  · have h3 : (1 + α / r) ^ 2 * (1 + γ / r) * w ^ 4 ≤
        Real.exp (β / (2 * r)) ^ 2 * (Real.exp (η / (4 * r)) ^ 4) ^ 2 := by
      calc _ ≤ Real.exp (α / r) ^ 2 * Real.exp (γ / r) * w ^ 4 := by
            have := f1 α
            have := f1 γ
            gcongr
        _ = Real.exp ((2 * α + γ + 4 * Real.log (Fintype.card G)) / r) := by
            rw [hw, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1
            push_cast
            ring
        _ ≤ Real.exp ((β + 2 * η) / r) := Real.exp_le_exp.2 (div_le_div_of_nonneg_right h2 hr)
        _ = _ := by rw [exp_half_sq, exp_quarter_pow, ← Real.exp_add, add_div]
    calc _ = A ^ 2 * B * w ^ 4 := by ring
      _ ≤ (1 + α / r) ^ 2 * (1 + γ / r) * e * w ^ 4 := mul_le_mul_of_nonneg_right e1 hw0
      _ = (1 + α / r) ^ 2 * (1 + γ / r) * w ^ 4 * e := by ring
      _ ≤ Real.exp (β / (2 * r)) ^ 2 * (Real.exp (η / (4 * r)) ^ 4) ^ 2 * e := by gcongr
      _ ≤ Λ := e4

/-- **Only confinement is allowed.** -/
theorem eventually_hasEnergy_confinement (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hη : 0 ≤ η)
    (h1 : β + 4 * Real.log (Fintype.card G) < 2 * α)
    (h2 : β + 2 * η + 4 * Real.log (Fintype.card G) < 2 * α + γ) :
    ∀ᶠ r : ℕ in atTop, HasEnergy G ℓ (RegimeKind fun κ ↦ κ = false) α β γ η r := by
  have hlq : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
  filter_upwards [eventually_exp_le (α := α) (γ := 0)
    (u := β + 4 * Real.log (Fintype.card G)) (by linarith), eventually_exp_le h2] with r h3 h4
  rw [zero_div, add_zero, mul_one] at h3
  intro A B Λ w H S U hS p
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hα1 : 0 ≤ α / r := by positivity
  have hγ1 : 0 ≤ γ / r := by positivity
  have hw : w ^ 4 = Real.exp (4 * Real.log (Fintype.card G) / r) := by rw [H.gain, exp_gain_pow]
  have hA2 : (1 + α / r) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) H.links 2
  refine share_confinement_le (one_le_pow₀ (Real.one_le_exp (by positivity)))
    (one_le_pow₀ (Real.one_le_exp (by positivity))) (by linarith [H.links]) H.vertices ?_
      H.confinement_le ?_ (by rw [H.gain]; exact Real.one_le_exp (by positivity)) H.gain_le_vertex
        hS p
  · rw [exp_half_sq, hw, ← Real.exp_add, ← add_div]
    exact h3.trans hA2
  · rw [exp_half_sq, hw, exp_quarter_pow, ← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div]
    rw [show β + 4 * Real.log (Fintype.card G) + 2 * η =
      β + 2 * η + 4 * Real.log (Fintype.card G) by ring]
    refine h4.trans (le_trans ?_ H.confinement_le)
    have := H.vertices_ge
    gcongr

end LGT.MatterCells

end
