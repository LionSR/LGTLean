/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StoneTheorem

/-!
# Resolvent approximations to a unitary group

An implicit Euler step is a contraction. For a state with two
derivatives the error of `n` such steps of size `t/n` is at most
`t²/n` times the norm of the second derivative. The estimate uses
no spectral cutoff and holds in either direction of time.
-/

open Filter Topology

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}

theorem norm_sub_linear_le {x v w : E} (hx : (x, v) ∈ V.generatorGraph)
    (hv : (v, w) ∈ V.generatorGraph) (t : ℝ) :
    ‖V t x - (x + t • v)‖ ≤ t ^ 2 * ‖w‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ V r x - r • v) (V s v - v) s := by
    simpa only [one_smul, Pi.sub_def] using
      (hasDerivAt_of_mem hx s).sub ((hasDerivAt_id' s).smul_const v)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc 0 t)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (C := ‖w‖ * |t|) (fun s hs ↦ by
      have h := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc Set.left_mem_uIcc hs)
      have h' := norm_apply_sub_apply_le hv 0 s
      rw [V.map_zero] at h'
      simpa only [sub_zero] using h'.trans (mul_le_mul_of_nonneg_left h (norm_nonneg w)))
    (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [V.map_zero, zero_smul, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq,
    sq_abs, mul_comm, sub_sub, add_comm (t • v)] at he
  exact he

variable [CompleteSpace E] {h : ℝ}

/-- The backward Euler operator `(1 + ihA)⁻¹` for `V(t) = exp(-itA)`. -/
def implicitStep (V : UnitaryFlow E) (hh : h ≠ 0) : E →L[ℂ] E :=
  (((-h⁻¹ : ℝ) : ℂ) * Complex.I) •
    V.isSelfAdjoint_generator.resolventI (neg_ne_zero.mpr (inv_ne_zero hh))

theorem norm_implicitStep_le (hh : h ≠ 0) (x : E) : ‖V.implicitStep hh x‖ ≤ ‖x‖ := by
  rw [implicitStep, _root_.smul_apply, norm_smul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact V.isSelfAdjoint_generator.mul_norm_resolventI_le _ _

theorem implicitStep_apply_sub (hh : h ≠ 0) {x v : E} (hx : (x, v) ∈ V.generatorGraph) :
    V.implicitStep hh (x - h • v) = x := by
  rw [implicitStep, _root_.smul_apply, ← map_smul]
  have e : (((-h⁻¹ : ℝ) : ℂ) * Complex.I) • (x - h • v) =
      Complex.I • v + (((-h⁻¹ : ℝ) : ℂ) * Complex.I) • x := by
    rw [← Complex.coe_smul, smul_sub, smul_smul, Complex.ofReal_neg, Complex.ofReal_inv]
    have hm : -(h : ℂ)⁻¹ * Complex.I * h = -Complex.I := by
      have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      field_simp
    rw [hm, neg_smul, sub_neg_eq_add, add_comm]
  rw [e]
  exact V.isSelfAdjoint_generator.resolventI_apply_add _ (V.mem_generatorGraph_iff_generator.mp hx)

theorem implicitStep_apply (hh : h ≠ 0) (t : ℝ) (x : E) :
    V.implicitStep hh (V t x) = V t (V.implicitStep hh x) := by
  simp only [implicitStep, _root_.smul_apply, map_smul]
  congr 1
  apply apply_comm_of_mapsTo
  intro a b hab
  rw [mem_generatorGraph_iff_generator] at hab ⊢
  rw [← map_smul]
  exact V.isSelfAdjoint_generator.resolventI_mapsTo _ hab

/-- Error after one backward Euler step. -/
theorem norm_implicitStep_sub_le (hh : h ≠ 0) {x v w : E} (hx : (x, v) ∈ V.generatorGraph)
    (hv : (v, w) ∈ V.generatorGraph) : ‖V.implicitStep hh x - V h x‖ ≤ h ^ 2 * ‖w‖ := by
  have h₁ := norm_implicitStep_le (V := V) hh (V (-h) x - (x - h • v))
  rw [map_sub, implicitStep_apply_sub hh hx, implicitStep_apply] at h₁
  rw [← (V h).norm_map] at h₁
  rw [map_sub, V.apply_neg_apply] at h₁
  exact h₁.trans (by simpa only [neg_smul, neg_sq, sub_eq_add_neg] using
    norm_sub_linear_le hx hv (-h))

/-- The error is at most `n h² ‖w‖` after `n` implicit steps, where `w` is the
second derivative of the orbit at zero. -/
theorem norm_iterate_implicitStep_sub_le (hh : h ≠ 0) {x v w : E}
    (hx : (x, v) ∈ V.generatorGraph) (hv : (v, w) ∈ V.generatorGraph) (n : ℕ) :
    ‖(V.implicitStep hh)^[n] x - V (n * h) x‖ ≤ n * h ^ 2 * ‖w‖ := by
  induction n with
  | zero => simp [V.map_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, V.map_add,
      ← sub_add_sub_cancel _ (V.implicitStep hh (V (n * h) x))]
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub, implicitStep_apply, ← map_sub, (V _).norm_map]
    have h₁ := (norm_implicitStep_le (V := V) hh _).trans ih
    linarith [norm_implicitStep_sub_le hh hx hv]

theorem norm_implicitEuler_sub_le {t : ℝ} (ht : t ≠ 0) {n : ℕ} (hn : 0 < n)
    {x v w : E} (hx : (x, v) ∈ V.generatorGraph) (hv : (v, w) ∈ V.generatorGraph) :
    ‖(V.implicitStep (div_ne_zero ht (Nat.cast_ne_zero.mpr hn.ne')))^[n] x - V t x‖ ≤
      t ^ 2 * ‖w‖ / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := norm_iterate_implicitStep_sub_le (div_ne_zero ht hn') hx hv n
  rw [mul_div_cancel₀ _ hn'] at h
  exact h.trans_eq (by field_simp)

end ManyBody.UnitaryFlow
