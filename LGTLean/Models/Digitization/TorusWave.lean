/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusGauge
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Wilson loops of a `U(1)` gauge field as functions on a torus

Setting: a finite set `L` of links with sources `s l` and targets `t l` in a set `V` of vertices.
A `U(1)` gauge field is a point `y ∈ (ℝ/ℤ)^L`, with angles in units of `2π`. Gauss's law is
imposed at the vertices of a subset `W`: a function is gauge invariant if it does not change under
`y_l ↦ y_l + g(s l) - g(t l)` for `g` supported on `W`.

For integers `p_l` consider the function `cos(2π ∑_l p_l y_l)` (`wilsonCos p`), the real part of a
Wilson loop if `p` is the sum of the links of a closed path with signs. The file proves that it is
`C¹`, and gauge invariant if `p` has no boundary at the vertices of `W` (`IsCycle`). If `p ≠ 0`,
it takes infinitely many values, so its powers `1, x, …, x^k` are linearly independent in `L²`.
They span spaces of every finite dimension on which the energy of the gauge field can be
evaluated.

## Main definitions

* `LGT.Digitization.flux`, `LGT.Digitization.wilsonCos`, `LGT.Digitization.IsCycle`

## Main results

* `LGT.Digitization.isC1_wilsonCos`, `LGT.Digitization.isGaugeInvariant_wilsonCos`,
  `LGT.Digitization.circleNorm_combo_pow_pos`
-/

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

open Orbifold

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V] {N : ℕ} [NeZero N]
  {s t : L → V} {W : Set V}

/-- The sum `∑_l p_l y_l ∈ ℝ/ℤ` for an integer combination `p` of links. -/
def flux (p : L → ℤ) (y : UnitAddTorus L) : UnitAddCircle := ∑ l, p l • y l

theorem flux_add (p : L → ℤ) (y z : UnitAddTorus L) : flux p (y + z) = flux p y + flux p z := by
  simp only [flux, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- Moving the variable of the link `l` by `r` changes the flux by `p_l r`. -/
theorem flux_shift (p : L → ℤ) (l : L) (r : ℝ) :
    flux p (shift l r) = ((p l * r : ℝ) : UnitAddCircle) := by
  rw [flux, Finset.sum_eq_single l]
  · rw [shift, Pi.single_eq_same, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  · intro l' _ h
    rw [shift, Pi.single_eq_of_ne h, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ l) h

theorem continuous_flux (p : L → ℤ) : Continuous (flux p) :=
  continuous_finsetSum _ fun l _ ↦ (continuous_apply l).zsmul (p l)

/-- The function `y ↦ cos(2π ∑_l p_l y_l)`, the real part of the Wilson loop of `p`. -/
def wilsonCos (p : L → ℤ) (y : UnitAddTorus L) : ℝ :=
    ((AddCircle.toCircle (flux p y) : Circle) : ℂ).re

theorem wilsonCos_le_one (p : L → ℤ) (y : UnitAddTorus L) : wilsonCos p y ≤ 1 :=
  (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)

theorem toCircle_coe_re (x : ℝ) :
    ((AddCircle.toCircle (x : UnitAddCircle) : Circle) : ℂ).re = Real.cos (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]

theorem toCircle_coe_im (x : ℝ) :
    ((AddCircle.toCircle (x : UnitAddCircle) : Circle) : ℂ).im = Real.sin (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_one]

theorem continuous_toCircle_coe :
    Continuous fun c : UnitAddCircle ↦ ((AddCircle.toCircle c : Circle) : ℂ) :=
  continuous_induced_dom.comp AddCircle.continuous_toCircle

/-- The function `cos(2π ∑_l p_l y_l)` on the torus is `C¹`. -/
theorem isC1_wilsonCos (p : L → ℤ) : IsC1 (wilsonCos p) := by
  refine (IsC1.of_hasDerivAt (φ := wilsonCos p)
    (φ' := fun l y ↦ -(2 * Real.pi * p l) * ((AddCircle.toCircle (flux p y) : Circle) : ℂ).im)
    (Complex.continuous_re.comp (continuous_toCircle_coe.comp (continuous_flux p))) (fun l y ↦ ?_)
    fun l ↦ continuous_const.mul
      (Complex.continuous_im.comp (continuous_toCircle_coe.comp (continuous_flux p)))).1
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (flux p y)
  have hθ' : flux p y = (θ : UnitAddCircle) := hθ.symm
  have e : (fun r : ℝ ↦ wilsonCos p (y + shift l r)) =
      fun r ↦ Real.cos (2 * Real.pi * (θ + p l * r)) := funext fun r ↦ by
    rw [wilsonCos, flux_add, flux_shift, hθ', ← AddCircle.coe_add, toCircle_coe_re]
  rw [e, hθ', toCircle_coe_im]
  have h1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * (θ + p l * r)) (2 * Real.pi * p l) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (p l : ℝ)).const_add θ).const_mul
      (2 * Real.pi)
  have h2 := h1.cos
  simp only [mul_zero, add_zero] at h2
  exact h2.congr_deriv (by ring)

/-- The boundary of `p` vanishes at the vertices of `W`: at every `v ∈ W` the sum of `p_l` over
the links that start at `v` equals the sum over those that end at `v`. -/
def IsCycle [DecidableEq V] (s t : L → V) (W : Set V) (p : L → ℤ) : Prop :=
  ∀ v ∈ W, ∑ l, p l * ((if s l = v then 1 else 0) - if t l = v then 1 else 0) = 0

/-- If `p` has no boundary on `W`, then the flux of a gauge transformation at the vertices of `W`
is zero. -/
theorem flux_coboundary [DecidableEq V] {p : L → ℤ} (hp : IsCycle s t W p)
    (g : V → UnitAddCircle) : flux p (coboundary s t W g) = 0 := by
  classical
  let g' : V → UnitAddCircle := fun v ↦ if v ∈ W then g v else 0
  have h1 : ∀ l, coboundary s t W g l =
      ∑ v, ((if s l = v then (1 : ℤ) else 0) - if t l = v then 1 else 0) • g' v := fun l ↦ by
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  simp only [flux, h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.sum_smul]
  by_cases hv : v ∈ W
  · rw [hp v hv, zero_smul]
  · simp [g', hv]

/-- If `p` has no boundary on `W`, then `cos(2π ∑_l p_l y_l)` is invariant under the gauge
transformations at the vertices of `W`. -/
theorem isGaugeInvariant_wilsonCos [DecidableEq V] {p : L → ℤ} (hp : IsCycle s t W p) :
    IsGaugeInvariant s t W (wilsonCos p) := fun g y ↦ by
  rw [wilsonCos, flux_add, flux_coboundary hp, add_zero, wilsonCos]

/-- For `p ≠ 0` the function `cos(2π ∑_l p_l y_l)` takes infinitely many values. -/
theorem infinite_range_wilsonCos {p : L → ℤ} (hp : p ≠ 0) : (range (wilsonCos p)).Infinite := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hp
  have hl' : (p l : ℝ) ≠ 0 := Int.cast_ne_zero.2 hl
  refine (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦
    ⟨shift l (Real.arccos x / (2 * Real.pi) / p l), ?_⟩
  rw [wilsonCos, flux_shift, mul_div_cancel₀ _ hl', toCircle_coe_re,
    mul_div_cancel₀ _ (by positivity), Real.cos_arccos hx.1 hx.2]

/-! ### Trial spaces -/

/-- If `x` is a continuous function on the torus with infinitely many values and `c ≠ 0`, then
`∫ (∑_{i ≤ k} c_i x^i)² > 0`: the powers of `x` are linearly independent in `L²`. -/
theorem circleNorm_combo_pow_pos {x : UnitAddTorus L → ℝ} (hx : Continuous x)
    (hinf : (range x).Infinite) {k : ℕ} {c : Fin (k + 1) → ℝ} (hc : c ≠ 0) :
    0 < circleNorm (combo c fun (i : Fin (k + 1)) y ↦ x y ^ (i : ℕ)) := by
  let p : Polynomial ℝ := ∑ i : Fin (k + 1), Polynomial.monomial (i : ℕ) (c i)
  have hp : ∀ y, combo c (fun (i : Fin (k + 1)) y ↦ x y ^ (i : ℕ)) y = p.eval (x y) := fun y ↦ by
    simp only [p, combo, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hp0 : p ≠ 0 := by
    intro h0
    refine hc (funext fun i ↦ ?_)
    have h1 := congrArg (fun q : Polynomial ℝ ↦ q.coeff i) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.val_inj, hj])
      (by simp), Finsupp.single_eq_same] at h1
    exact h1
  obtain ⟨u, hu⟩ : ∃ u, p.eval (x u) ≠ 0 := by
    by_contra hno
    have hno : ∀ u, p.eval (x u) = 0 := fun u ↦ by
      by_contra h'; exact hno ⟨u, h'⟩
    exact hp0 (Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono (range_subset_iff.2 hno)))
  rw [circleNorm]
  simp only [hp]
  exact ((p.continuous.comp hx).pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun u ↦ sq_nonneg _) (x := u) (pow_ne_zero 2 hu)

/-- The powers of a `C¹` function on the torus are `C¹`. -/
theorem IsC1.pow {φ : UnitAddTorus L → ℝ} (hφ : IsC1 φ) (j : ℕ) : IsC1 fun y ↦ φ y ^ j :=
  (IsC1.of_hasDerivAt (φ := fun y ↦ φ y ^ j)
    (φ' := fun l y ↦ j * φ y ^ (j - 1) * pderiv l φ y) (hφ.continuous.pow j)
    (fun l y ↦ by
      have h := (hφ.hasDerivAt l y).fun_pow j
      simpa only [shift_zero, add_zero] using h)
    fun l ↦ (continuous_const.mul (hφ.continuous.pow _)).mul (hφ.continuous_pderiv l)).1

end LGT.Digitization
