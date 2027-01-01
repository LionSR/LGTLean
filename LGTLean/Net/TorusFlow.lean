/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelTorusOrder
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flows of bounded energy between two points of the torus in at least three dimensions

A flow on the links of the torus `(ℤ/L)^d` from the density `ρ` to the density `ρ'` is a function
`f` of the links with divergence `ρ - ρ'`, and its energy is `Σ_e f_e²` (`LGT.HasFlow`).

**Main result** (`LGT.exists_torusFlow`). For `d ≥ 3`, every `L` and all `x`, `y` there is a flow
from the point `x` to the point `y` with the energy at most `64 d²`. The bound does not depend on
`L` and on the distance: the simple random walk is transient.

*Proof.* The unit mass at `x` is spread uniformly over boxes with the corner `x` whose sides are
extended one after the other, from `m` to `m + 1`. One extension needs a flow with the energy at
most `m^{-d}` (`LGT.hasFlow_boxDensity`), and `Σ_m m^{-d/2} < ∞` for `d ≥ 3`. The last box is the
whole torus, for every `x`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT

variable {d L : ℕ} [NeZero L]

/-- There is a flow from the density `ρ` to `ρ'` whose square root of the energy is at most `c`. -/
def HasFlow (c : ℝ) (ρ ρ' : (Fin d → ZMod L) → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ ((Fin d → ZMod L) × Fin d), ‖f‖ ≤ c ∧ ∀ s : (Fin d → ZMod L) → ℂ,
    ∑ e, (f e : ℂ) * (s (torusSrc e) - s (torusDst e)) = ∑ v, ((ρ v - ρ' v : ℝ) : ℂ) * s v

namespace HasFlow

variable {c c' : ℝ} {ρ ρ' ρ'' : (Fin d → ZMod L) → ℝ}

theorem refl (ρ : (Fin d → ZMod L) → ℝ) : HasFlow 0 ρ ρ :=
  ⟨0, by simp, fun s ↦ by simp⟩

theorem mono (h : HasFlow c ρ ρ') (hc : c ≤ c') : HasFlow c' ρ ρ' := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf.trans hc, h⟩

theorem trans (h : HasFlow c ρ ρ') (h' : HasFlow c' ρ' ρ'') : HasFlow (c + c') ρ ρ'' := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨f', hf', h'⟩ := h'
  refine ⟨f + f', (norm_add_le _ _).trans (add_le_add hf hf'), fun s ↦ ?_⟩
  simp only [PiLp.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, h, h']
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  push_cast
  ring

theorem symm (h : HasFlow c ρ ρ') : HasFlow c ρ' ρ := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨-f, by rwa [norm_neg], fun s ↦ ?_⟩
  simp only [PiLp.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, h]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  push_cast
  ring

/-- A chain of flows. -/
theorem chain {ρ : ℕ → (Fin d → ZMod L) → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (h : ∀ k < n, HasFlow (c k) (ρ k) (ρ (k + 1))) :
    HasFlow (∑ k ∈ range n, c k) (ρ 0) (ρ n) := by
  induction n with
  | zero => simpa using refl (ρ 0)
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun k hk ↦ h k (hk.trans n.lt_succ_self)).trans (h n n.lt_succ_self)

end HasFlow

/-! ### One extension of a box -/

/-- The uniform density on `{0, …, m - 1}`. -/
def segDensity (L m : ℕ) (u : ZMod L) : ℝ := if u.val < m then 1 / (m : ℝ) else 0

/-- The flow from the uniform density on `m` points to that on `m + 1` points. -/
def segFlow (L m : ℕ) (u : ZMod L) : ℝ :=
  if u.val < m then ((u.val : ℝ) + 1) / (m * (m + 1)) else 0

theorem segFlow_sub {m : ℕ} (hm : 0 < m) (hmL : m < L) (u : ZMod L) :
    segFlow L m u - segFlow L m (u - 1) = segDensity L m u - segDensity L (m + 1) u := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hL1 : 1 < L := by omega
  by_cases hu : u = 0
  · subst hu
    have h1 : (0 - 1 : ZMod L).val = L - 1 := by
      rw [zero_sub]
      have h2 : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hL1.le, ZMod.natCast_self]
        simp
      rw [h2, ZMod.val_natCast_of_lt (by omega)]
    rw [segFlow, segFlow, segDensity, segDensity, h1, ZMod.val_zero, ite_eq_left hm,
      ite_eq_right (by omega), ite_eq_left hm, ite_eq_left (Nat.succ_pos m)]
    push_cast
    field_simp
    ring
  · have h1 : (u - 1).val + 1 = u.val := by
      have h2 : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu ((ZMod.val_eq_zero u).1 h)
      have h3 : u - 1 = ((u.val - 1 : ℕ) : ZMod L) := by
        rw [Nat.cast_sub h2, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h3, ZMod.val_natCast_of_lt (by have := ZMod.val_lt u; omega)]
      omega
    have h4 : (u.val : ℝ) = (u - 1).val + 1 := by exact_mod_cast h1.symm
    rw [segFlow, segFlow, segDensity, segDensity]
    by_cases h5 : u.val < m
    · rw [ite_eq_left h5, ite_eq_left (by omega), ite_eq_left h5, ite_eq_left (by omega), h4]
      push_cast
      field_simp
      ring
    · by_cases h6 : u.val = m
      · rw [ite_eq_right h5, ite_eq_left (by omega), ite_eq_right h5, ite_eq_left (by omega), ← h4,
          h6]
        push_cast
        field_simp
      · rw [ite_eq_right h5, ite_eq_right (by omega), ite_eq_right h5, ite_eq_right (by omega)]

theorem sum_ite_val_lt {m : ℕ} (hmL : m ≤ L) (c : ℝ) :
    ∑ u : ZMod L, (if u.val < m then c else 0) = m * c := by
  have h1 : (univ.filter fun u : ZMod L ↦ u.val < m).card = m := by
    have h2 : (univ.filter fun u : ZMod L ↦ u.val < m) =
        (range m).image (Nat.cast : ℕ → ZMod L) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · exact fun h ↦ ⟨u.val, h, ZMod.natCast_zmod_val u⟩
      · rintro ⟨k, hk, rfl⟩
        rwa [ZMod.val_natCast_of_lt (hk.trans_le hmL)]
    rw [h2, card_image_of_injOn, card_range]
    intro k hk k' hk' h
    have h3 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ((mem_range.1 hk).trans_le hmL),
      ZMod.val_natCast_of_lt ((mem_range.1 hk').trans_le hmL)] at h3
  rw [← sum_filter, sum_const, h1, nsmul_eq_mul]

theorem sum_segDensity_sq {m : ℕ} (hm : 0 < m) (hmL : m ≤ L) :
    ∑ u : ZMod L, segDensity L m u ^ 2 = 1 / m := by
  have h1 : ∀ u : ZMod L, segDensity L m u ^ 2 = if u.val < m then (1 / (m : ℝ)) ^ 2 else 0 :=
    fun u ↦ by rw [segDensity]; split_ifs <;> simp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [h1]
  rw [sum_ite_val_lt hmL]
  field_simp

theorem sum_segFlow_sq_le {m : ℕ} (hm : 0 < m) (hmL : m ≤ L) :
    ∑ u : ZMod L, segFlow L m u ^ 2 ≤ 1 / m := by
  rw [← sum_segDensity_sq hm hmL]
  refine sum_le_sum fun u _ ↦ ?_
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [segFlow, segDensity]
  split_ifs with h
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) hm0]
    have h1 : (u.val : ℝ) ≤ m := Nat.cast_le.2 h.le
    nlinarith
  · exact le_rfl

/-- The uniform density on the box with the corner `x` and the sides `ℓ`. -/
def boxDensity (x : Fin d → ZMod L) (l : Fin d → ℕ) (v : Fin d → ZMod L) : ℝ :=
  ∏ k, segDensity L (l k) (v k - x k)

/-- **One extension of a box**: the energy is at most the inverse of the volume. -/
theorem hasFlow_boxDensity (x : Fin d → ZMod L) {l : Fin d → ℕ} (hl : ∀ k, 0 < l k)
    (hlL : ∀ k, l k ≤ L) (i : Fin d) (hi : l i < L) :
    HasFlow √(∏ k, 1 / (l k : ℝ)) (boxDensity x l)
      (boxDensity x (Function.update l i (l i + 1))) := by
  classical
  set a : (k : Fin d) → ZMod L → ℝ := fun k u ↦
    if k = i then segFlow L (l i) u else segDensity L (l k) u with ha
  set φ : (Fin d → ZMod L) → ℝ := fun v ↦ ∏ k, a k (v k - x k) with hφ
  have hsplit : ∀ (b : (k : Fin d) → ZMod L → ℝ) (v : Fin d → ZMod L),
      ∏ k, b k (v k - x k) = b i (v i - x i) * ∏ k ∈ univ.erase i, b k (v k - x k) :=
    fun b v ↦ (mul_prod_erase univ (fun k ↦ b k (v k - x k)) (mem_univ i)).symm
  set r : (Fin d → ZMod L) → ℝ := fun v ↦
    ∏ k ∈ univ.erase i, segDensity L (l k) (v k - x k) with hr
  have hφr : ∀ v, φ v = segFlow L (l i) (v i - x i) * r v := fun v ↦ by
    rw [hφ, hr]
    dsimp only
    rw [hsplit a v]
    congr 1
    · simp [ha]
    · exact prod_congr rfl fun k hk ↦ by simp [ha, ne_of_mem_erase hk]
  have hrs : ∀ v, r (v - Pi.single i 1) = r v := fun v ↦ prod_congr rfl fun k hk ↦ by
    rw [Pi.sub_apply, Pi.single_eq_of_ne (ne_of_mem_erase hk), sub_zero]
  refine ⟨WithLp.toLp 2 fun e ↦ if e.2 = i then φ e.1 else 0, ?_, fun s ↦ ?_⟩
  · rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    have h1 : ∀ v : Fin d → ZMod L, ∑ k, ‖(if k = i then φ v else 0 : ℝ)‖ ^ 2 =
        ∏ k, a k (v k - x k) ^ 2 := fun v ↦ by
      rw [sum_eq_single i (fun k _ hk ↦ by simp [hk]) fun h ↦ (h (mem_univ _)).elim,
        ite_eq_left rfl, Real.norm_eq_abs, sq_abs, hφ, prod_pow]
    change ∑ v, ∑ k, ‖(if k = i then φ v else 0 : ℝ)‖ ^ 2 ≤ _
    simp only [h1]
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    simp only [Equiv.coe_addRight, Pi.add_apply, add_sub_cancel_right]
    rw [← Fintype.prod_sum fun k u ↦ a k u ^ 2]
    refine prod_le_prod₀ (fun k _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk
      simpa [ha] using sum_segFlow_sq_le (hl k) hi.le
    · simpa [ha, hk] using (sum_segDensity_sq (hl k) (hlL k)).le
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ v : Fin d → ZMod L, ∑ k, ((if k = i then φ v else 0 : ℝ) : ℂ) *
        (s v - s (v + Pi.single k 1)) = (φ v : ℂ) * s v - (φ v : ℂ) * s (v + Pi.single i 1) :=
      fun v ↦ by
        rw [sum_eq_single i (fun k _ hk ↦ by simp [hk]) fun h ↦ (h (mem_univ _)).elim,
          ite_eq_left rfl, mul_sub]
    change ∑ v, ∑ k, ((if k = i then φ v else 0 : ℝ) : ℂ) * (s v - s (v + Pi.single k 1)) = _
    simp only [h1]
    have h2 : ∑ v, (φ v : ℂ) * s (v + Pi.single i 1) =
        ∑ v, (φ (v - Pi.single i 1) : ℂ) * s v := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single i (1 : ZMod L))) _ _ fun v ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [sum_sub_distrib, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← sub_mul, ← Complex.ofReal_sub]
    congr 2
    rw [hφr, hφr, hrs, ← sub_mul, Pi.sub_apply, Pi.single_eq_same,
      show v i - 1 - x i = v i - x i - 1 by ring, segFlow_sub (hl i) hi, boxDensity, boxDensity,
      hsplit (fun k ↦ segDensity L (l k)) v,
      hsplit (fun k ↦ segDensity L (Function.update l i (l i + 1) k)) v, sub_mul,
      Function.update_self]
    congr 2
    exact prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-! ### The sum over the boxes -/

/-- The sides of the boxes: the first `n` are `m + 1`, the others `m`. -/
def boxSides (d m n : ℕ) (k : Fin d) : ℕ := if (k : ℕ) < n then m + 1 else m

/-- The extension of a cube with the side `m` to one with the side `m + 1`. -/
theorem hasFlow_cube (hd : 3 ≤ d) (x : Fin d → ZMod L) {m : ℕ} (hm : 0 < m) (hmL : m < L) :
    HasFlow (d * √(1 / (m : ℝ) ^ 3)) (boxDensity x fun _ ↦ m) (boxDensity x fun _ ↦ m + 1) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h1 := HasFlow.chain (ρ := fun n ↦ boxDensity x (boxSides d m n))
    (c := fun _ ↦ √(1 / (m : ℝ) ^ 3)) d fun n hn ↦ by
      have h2 := hasFlow_boxDensity x (l := boxSides d m n)
        (fun k ↦ by rw [boxSides]; split_ifs <;> omega)
        (fun k ↦ by rw [boxSides]; split_ifs <;> omega) ⟨n, hn⟩ (by simpa [boxSides] using hmL)
      have h3 : Function.update (boxSides d m n) ⟨n, hn⟩ (boxSides d m n ⟨n, hn⟩ + 1) =
          boxSides d m (n + 1) := by
        funext k
        by_cases hk : k = ⟨n, hn⟩
        · subst hk
          simp [boxSides]
        · have hk' : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext h)
          rw [Function.update_of_ne hk, boxSides, boxSides]
          exact if_congr (by omega) rfl rfl
      rw [h3] at h2
      refine h2.mono (Real.sqrt_le_sqrt ?_)
      calc ∏ k, 1 / (boxSides d m n k : ℝ) ≤ ∏ _k : Fin d, 1 / (m : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦
              one_div_le_one_div_of_le (by linarith) (Nat.cast_le.2 (by
                rw [boxSides]; split_ifs <;> omega))
        _ = 1 / (m : ℝ) ^ d := by rw [prod_const, card_univ, Fintype.card_fin, one_div_pow]
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm1 hd)
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  have e1 : boxSides d m 0 = fun _ ↦ m := funext fun k ↦ by simp [boxSides]
  have e2 : boxSides d m d = fun _ ↦ m + 1 := funext fun k ↦ by simp [boxSides]
  rwa [e1, e2] at h1

theorem sqrt_inv_cube_le {m : ℕ} (hm : 0 < m) :
    √(1 / (m : ℝ) ^ 3) ≤ 4 * (1 / √m - 1 / √(m + 1 : ℕ)) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set a := √(m : ℝ) with ha
  set b := √((m + 1 : ℕ) : ℝ) with hb
  have ha2 : a ^ 2 = m := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = m + 1 := by rw [hb, Real.sq_sqrt (by positivity)]; push_cast; ring
  have ha1 : 1 ≤ a := Real.one_le_sqrt.2 hm1
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h1 : √(1 / (m : ℝ) ^ 3) = 1 / a ^ 3 := by
    rw [← ha2, show 1 / (a ^ 2) ^ 3 = (1 / a ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hb3 : b ≤ 3 / 2 * a := by nlinarith
  rw [h1, div_sub_div _ _ (by positivity) hb0.ne', mul_div_assoc', div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h2 : b * (a + b) ≤ 4 * a ^ 2 := by nlinarith
  have h3 : (b - a) * (a + b) = 1 := by nlinarith
  have h4 : b ≤ 4 * a ^ 2 * (b - a) := by
    have h5 : 0 < a + b := by linarith
    refine le_of_mul_le_mul_right ?_ h5
    calc b * (a + b) ≤ 4 * a ^ 2 := h2
      _ = 4 * a ^ 2 * ((b - a) * (a + b)) := by rw [h3, mul_one]
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ a)]

/-- The unit mass at a point is spread over the torus. -/
theorem hasFlow_point (hd : 3 ≤ d) (x : Fin d → ZMod L) :
    HasFlow (4 * d) (fun v ↦ if v = x then 1 else 0) fun _ ↦ (1 / (L : ℝ)) ^ d := by
  have hL := NeZero.pos L
  have h1 := HasFlow.chain (ρ := fun n ↦ boxDensity x fun _ ↦ n + 1)
    (c := fun n ↦ d * √(1 / ((n + 1 : ℕ) : ℝ) ^ 3)) (L - 1) fun n hn ↦
      hasFlow_cube hd x n.succ_pos (by omega)
  have h2 : ∑ n ∈ range (L - 1), (d : ℝ) * √(1 / ((n + 1 : ℕ) : ℝ) ^ 3) ≤ 4 * d := by
    have h3 : ∀ n : ℕ, ∑ k ∈ range n, √(1 / ((k + 1 : ℕ) : ℝ) ^ 3) ≤
        4 * (1 - 1 / √(n + 1 : ℕ)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        have h4 := sqrt_inv_cube_le n.succ_pos
        linarith
    rw [← mul_sum, mul_comm (4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ((h3 _).trans ?_) (Nat.cast_nonneg _)
    have h5 : 0 ≤ 1 / √((L - 1 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have e1 : (boxDensity x fun _ ↦ 0 + 1) = fun v ↦ if v = x then 1 else 0 := by
    funext v
    rw [boxDensity]
    simp only [segDensity, zero_add, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero, Nat.cast_one,
      div_one]
    by_cases hv : v = x
    · subst hv
      simp
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
      rw [ite_eq_right hv]
      exact prod_eq_zero (mem_univ k) (ite_eq_right hk)
  have e2 : (boxDensity x fun _ ↦ L - 1 + 1) = fun _ ↦ (1 / (L : ℝ)) ^ d := by
    funext v
    rw [boxDensity, Nat.sub_add_cancel hL]
    simp only [segDensity, ZMod.val_lt, ite_true, prod_const, card_univ, Fintype.card_fin]
  have h6 := h1.mono h2
  rwa [e1, e2] at h6

/-- **A flow of bounded energy between any two points of the torus**, in at least three
dimensions. -/
theorem exists_torusFlow (hd : 3 ≤ d) (x y : Fin d → ZMod L) :
    ∃ f : (Fin d → ZMod L) × Fin d → ℝ, ∑ e, f e ^ 2 ≤ 64 * (d : ℝ) ^ 2 ∧
      ∀ s : (Fin d → ZMod L) → ℂ,
        ∑ e, (f e : ℂ) * (s (torusSrc e) - s (torusDst e)) = s x - s y := by
  obtain ⟨f, hf, h⟩ := (hasFlow_point hd x).trans (hasFlow_point hd y).symm
  refine ⟨f, ?_, fun s ↦ ?_⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg f) hf 2
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.trans (le_of_eq (by ring))
  · rw [h]
    have h1 : ∀ v, (((if v = x then 1 else 0) - (if v = y then 1 else 0) : ℝ) : ℂ) * s v =
        (if v = x then s v else 0) - if v = y then s v else 0 := fun v ↦ by
      split_ifs <;> simp
    rw [sum_congr rfl fun v _ ↦ h1 v, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]

end LGT

end
