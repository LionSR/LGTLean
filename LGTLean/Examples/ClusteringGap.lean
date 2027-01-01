/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTorusOrder

/-!
# A gap from the decay of correlations in time

Let `M` be a real symmetric matrix with a simple top eigenvalue `Λ` and an eigenvector without
zeros. For the diagonal projections `P_x`, `P_y` consider the correlation at the times `0` and `K`
on a circle in time of the length `T`, with `Z = tr e^{T M}`,

`tr (P_x e^{K M} P_y e^{(T-K) M}) / Z - (tr P_x e^{T M} / Z) (tr P_y e^{T M} / Z)`.

If its absolute value is at most `δ_K` for all large `T`, then `e^{K (λ - Λ)} ≤ C δ_K` for all other
eigenvalues `λ` (`LGT.exists_exp_le_of_clustering`). The constant `C` depends on `M` and not on `K`.
So for `δ_K = D e^{-g K}` the gap is at least `g`, whatever `C` and `D` are
(`LGT.eigenvalue_le_of_clustering`).

In the same way the mean of a function `s` at the time `K`, with a fixed configuration at the time
zero, decays with the rate `g`, if `s v` has components only along eigenvectors with eigenvalues at
most `Λ - g` (`LGT.exists_fixedMean_le`).

*Proof.* For `T → ∞` the difference tends to `e^{K (M - Λ)}(x, y) v_x v_y - v_x² v_y²`. Multiply by
`φ_x φ_y / (v_x v_y)`, `φ` the other eigenvector, and sum.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace LGT

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ} (hM : M.IsHermitian) {i₀ : X}

/-- The truncated correlation of the projections to `x` and `y` on a circle of the length `T`. -/
def circleCorrelation (M : Matrix X X ℝ) (T K : ℕ) (x y : X) : ℝ :=
  NormedSpace.exp ((K : ℝ) • M) x y * NormedSpace.exp (((T - K : ℕ) : ℝ) • M) y x /
      (NormedSpace.exp ((T : ℝ) • M)).trace -
    NormedSpace.exp ((T : ℝ) • M) x x / (NormedSpace.exp ((T : ℝ) • M)).trace *
      (NormedSpace.exp ((T : ℝ) • M) y y / (NormedSpace.exp ((T : ℝ) • M)).trace)

include hM in
/-- **The top eigenvector has no zeros**, if `M` is nonnegative outside the diagonal and connects
all indices. -/
theorem eigenfunction_ne_zero_of_connected (hpos : ∀ x y, x ≠ y → 0 ≤ M x y)
    (hconn : ∀ (Z : Set X) (x₀ : X), x₀ ∈ Z → (∀ x ∈ Z, ∀ y, 0 < M x y → x ≠ y → y ∈ Z) →
      ∀ x, x ∈ Z) (h₀ : ∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀) (x : X) :
    hM.eigenfunction i₀ x ≠ 0 := fun hx ↦ by
  set v := hM.eigenfunction i₀ with hv
  have h1 : M *ᵥ (fun x ↦ |v x|) = hM.eigenvalues i₀ • fun x ↦ |v x| := by
    refine hM.mulVec_eq_of_le_energy h₀ ?_
    refine (le_of_eq ?_).trans (Matrix.IsHermitian.energy_le_abs hpos v)
    rw [hv, hM.energy_eigenfunction]
    simp only [sq_abs]
  have h2 : ∀ x, v x = 0 := hconn {x | v x = 0} x hx fun x hx y hxy hne ↦ by
    have h3 := congrFun h1 x
    have hx' : v x = 0 := hx
    simp only [mulVec, dotProduct, Pi.smul_apply, hx', abs_zero, smul_zero] at h3
    have h4 := (sum_eq_zero_iff_of_nonneg fun z _ ↦ by
      by_cases hz : x = z
      · rw [← hz, hx', abs_zero, mul_zero]
      · exact mul_nonneg (hpos x z hz) (abs_nonneg _)).1 h3 y (mem_univ y)
    exact abs_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hxy.ne')
  have h5 := hM.sum_eigenfunction_mul i₀ i₀
  rw [← hv, ite_eq_left rfl] at h5
  simp [h2] at h5

include hM in
/-- The exponential for a long time. -/
theorem tendsto_exp_mul_exp (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀) (x y : X) :
    Tendsto (fun T : ℕ ↦ Real.exp (-(T * hM.eigenvalues i₀)) *
      NormedSpace.exp ((T : ℝ) • M) x y) atTop
        (𝓝 (hM.eigenfunction i₀ x * hM.eigenfunction i₀ y)) := by
  have h2 : hM.eigenfunction i₀ x * hM.eigenfunction i₀ y =
      ∑ i, (if i = i₀ then (1 : ℝ) else 0) * (hM.eigenfunction i x * hM.eigenfunction i y) := by
    simp
  rw [h2]
  have h3 : ∀ T : ℕ, Real.exp (-(T * hM.eigenvalues i₀)) * NormedSpace.exp ((T : ℝ) • M) x y =
      ∑ i, Real.exp (T * (hM.eigenvalues i - hM.eigenvalues i₀)) *
        (hM.eigenfunction i x * hM.eigenfunction i y) := fun T ↦ by
    rw [hM.exp_smul_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, sub_eq_neg_add, Real.exp_add]
    ring
  simp only [h3]
  refine tendsto_finsetSum _ fun i _ ↦ Tendsto.mul_const _ ?_
  by_cases hi : i = i₀
  · subst hi
    simp
  · rw [ite_eq_right hi]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (h₀ i hi)))).congr fun T ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    ring

include hM in
/-- The correlation on a long circle. -/
theorem tendsto_circleCorrelation (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (K : ℕ) (x y : X) : Tendsto (fun T ↦ circleCorrelation M T K x y) atTop
      (𝓝 (Real.exp (-(K * hM.eigenvalues i₀)) * NormedSpace.exp ((K : ℝ) • M) x y *
          (hM.eigenfunction i₀ y * hM.eigenfunction i₀ x) -
        hM.eigenfunction i₀ x * hM.eigenfunction i₀ x *
          (hM.eigenfunction i₀ y * hM.eigenfunction i₀ y))) := by
  set Λ := hM.eigenvalues i₀ with hΛ
  have htr : Tendsto (fun T : ℕ ↦ Real.exp (-(T * Λ)) * (NormedSpace.exp ((T : ℝ) • M)).trace)
      atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∑ x, hM.eigenfunction i₀ x * hM.eigenfunction i₀ x := by
      rw [hM.sum_eigenfunction_mul, ite_eq_left rfl]
    rw [h1]
    simp only [trace, Matrix.diag_apply, mul_sum]
    exact tendsto_finsetSum _ fun x _ ↦ tendsto_exp_mul_exp hM h₀ x x
  have h1 := ((tendsto_exp_mul_exp hM h₀ y x).comp (tendsto_sub_atTop_nat K)).const_mul
    (Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y)
  have h2 := (h1.div htr one_ne_zero).sub (((tendsto_exp_mul_exp hM h₀ x x).div htr one_ne_zero).mul
    ((tendsto_exp_mul_exp hM h₀ y y).div htr one_ne_zero))
  simp only [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop K] with T hT
  have hE : ∀ T : ℕ, Real.exp (-(T * Λ)) ≠ 0 := fun T ↦ (Real.exp_pos _).ne'
  have h3 : Real.exp (-(K * Λ)) * Real.exp (-((T - K : ℕ) * Λ)) = Real.exp (-(T * Λ)) := by
    rw [← Real.exp_add, Nat.cast_sub hT]
    congr 1
    ring
  simp only [Pi.div_apply, Function.comp_apply]
  rw [circleCorrelation, mul_div_mul_left _ _ (hE T), mul_div_mul_left _ _ (hE T), ← hΛ,
    show Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y *
      (Real.exp (-((T - K : ℕ) * Λ)) * NormedSpace.exp (((T - K : ℕ) : ℝ) • M) y x) =
        Real.exp (-(T * Λ)) * (NormedSpace.exp ((K : ℝ) • M) x y *
          NormedSpace.exp (((T - K : ℕ) : ℝ) • M) y x) by rw [← h3]; ring,
    mul_div_mul_left _ _ (hE T)]

include hM in
/-- **Decay in time bounds the other eigenvalues**, with a constant that does not depend on the
time. -/
theorem exists_exp_le_of_clustering (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (hv : ∀ x, hM.eigenfunction i₀ x ≠ 0) : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (δ : ℝ),
      (∀ x y, ∀ᶠ T in atTop, |circleCorrelation M T K x y| ≤ δ) → ∀ i, i ≠ i₀ →
        Real.exp (K * (hM.eigenvalues i - hM.eigenvalues i₀)) ≤ C * δ := by
  set v := hM.eigenfunction i₀ with hvdef
  set c : X → X → X → ℝ := fun i x y ↦
    hM.eigenfunction i x * hM.eigenfunction i y / (v x * v y) with hc
  refine ⟨∑ i, ∑ x, ∑ y, |c i x y| + 1, by positivity, fun K δ hδ i hi ↦ ?_⟩
  have h1 : ∀ x y, |Real.exp (-(K * hM.eigenvalues i₀)) * NormedSpace.exp ((K : ℝ) • M) x y *
      (v y * v x) - v x * v x * (v y * v y)| ≤ δ := fun x y ↦
    le_of_tendsto (tendsto_circleCorrelation hM h₀ K x y).abs (hδ x y)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h1 i₀ i₀)
  have h2 : Real.exp (K * (hM.eigenvalues i - hM.eigenvalues i₀)) = ∑ x, ∑ y, c i x y *
      (Real.exp (-(K * hM.eigenvalues i₀)) * NormedSpace.exp ((K : ℝ) • M) x y * (v y * v x) -
        v x * v x * (v y * v y)) := by
    have h3 : ∀ x y, c i x y * (Real.exp (-(K * hM.eigenvalues i₀)) *
        NormedSpace.exp ((K : ℝ) • M) x y * (v y * v x) - v x * v x * (v y * v y)) =
        ∑ j, Real.exp (-(K * hM.eigenvalues i₀)) * Real.exp (K * hM.eigenvalues j) *
          ((hM.eigenfunction i x * hM.eigenfunction j x) *
            (hM.eigenfunction i y * hM.eigenfunction j y)) -
          (hM.eigenfunction i x * v x) * (hM.eigenfunction i y * v y) := fun x y ↦ by
      have h4 := hv x
      have h5 := hv y
      have h6 : c i x y * (Real.exp (-(K * hM.eigenvalues i₀)) *
          NormedSpace.exp ((K : ℝ) • M) x y * (v y * v x) - v x * v x * (v y * v y)) =
          Real.exp (-(K * hM.eigenvalues i₀)) * NormedSpace.exp ((K : ℝ) • M) x y *
            (hM.eigenfunction i x * hM.eigenfunction i y) -
              (hM.eigenfunction i x * v x) * (hM.eigenfunction i y * v y) := by
        rw [hc]; field_simp
      rw [h6, hM.exp_smul_apply, mul_sum, sum_mul]
      congr 1
      exact sum_congr rfl fun j _ ↦ by ring
    simp only [h3, sum_sub_distrib]
    have h7 : ∑ x, ∑ y, hM.eigenfunction i x * v x * (hM.eigenfunction i y * v y) = 0 := by
      rw [← sum_mul_sum, hvdef, hM.sum_eigenfunction_mul, ite_eq_right hi, zero_mul]
    have h8 : ∑ x, ∑ y, ∑ j, Real.exp (-(K * hM.eigenvalues i₀)) * Real.exp (K * hM.eigenvalues j) *
        ((hM.eigenfunction i x * hM.eigenfunction j x) *
          (hM.eigenfunction i y * hM.eigenfunction j y)) =
        ∑ j, Real.exp (-(K * hM.eigenvalues i₀)) * Real.exp (K * hM.eigenvalues j) *
          ((if i = j then 1 else 0) * if i = j then 1 else 0) := by
      rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← hM.sum_eigenfunction_mul, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun x _ ↦ (mul_sum _ _ _).symm
    rw [h7, h8, sub_zero, sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp),
      ite_eq_left rfl, mul_one, mul_one, ← Real.exp_add]
    congr 1
    ring
  rw [h2]
  calc _ ≤ ∑ x, ∑ y, |c i x y| * δ := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h1 x y) (abs_nonneg _)
    _ = (∑ x, ∑ y, |c i x y|) * δ := by simp only [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((single_le_sum (f := fun i ↦ ∑ x, ∑ y, |c i x y|)
        (fun i _ ↦ by positivity) (mem_univ i)).trans (by linarith)) hδ0

include hM in
/-- **A gap from the decay of correlations in time.** Only the rate matters. -/
theorem eigenvalue_le_of_clustering (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (hv : ∀ x, hM.eigenfunction i₀ x ≠ 0) {D g : ℝ}
    (h : ∀ K : ℕ, 0 < K → ∀ x y, ∀ᶠ T in atTop,
      |circleCorrelation M T K x y| ≤ D * Real.exp (-(g * K))) (i : X) (hi : i ≠ i₀) :
    hM.eigenvalues i ≤ hM.eigenvalues i₀ - g := by
  obtain ⟨C, hC, H⟩ := exists_exp_le_of_clustering hM h₀ hv
  by_contra! hlt
  set c := hM.eigenvalues i - hM.eigenvalues i₀ + g with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have h2 : ∀ n : ℕ, Real.exp c ^ (n + 1) ≤ C * D := fun n ↦ by
    have h3 := H _ _ (h (n + 1) n.succ_pos) i hi
    have h4 : Real.exp c ^ (n + 1) =
        Real.exp ((n + 1 : ℕ) * (hM.eigenvalues i - hM.eigenvalues i₀)) *
          Real.exp (g * (n + 1 : ℕ)) := by
      rw [← Real.exp_add, ← Real.exp_natCast_mul]
      congr 1
      rw [hc]
      ring
    rw [h4]
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * D) (Real.one_lt_exp_iff.2 hc0)
  exact absurd (pow_le_pow_right₀ (Real.one_lt_exp_iff.2 hc0).le (Nat.le_succ n))
    (not_le.2 ((h2 n).trans_lt hn))

/-! ### A fixed configuration at the time zero -/

/-- The mean of `s` at the time `K` on a circle of the length `T`, with the configuration `x` at the
time zero. -/
def fixedMean (M : Matrix X X ℝ) (T K : ℕ) (x : X) (s : X → ℝ) : ℝ :=
  (∑ y, NormedSpace.exp ((K : ℝ) • M) x y * s y * NormedSpace.exp (((T - K : ℕ) : ℝ) • M) y x) /
    NormedSpace.exp ((T : ℝ) • M) x x

include hM in
theorem tendsto_fixedMean (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (hv : ∀ x, hM.eigenfunction i₀ x ≠ 0) (K : ℕ) (x : X) (s : X → ℝ) :
    Tendsto (fun T ↦ fixedMean M T K x s) atTop
      (𝓝 (∑ i, Real.exp (K * (hM.eigenvalues i - hM.eigenvalues i₀)) *
        (hM.realCoefficient (fun y ↦ s y * hM.eigenfunction i₀ y) i *
          (hM.eigenfunction i x / hM.eigenfunction i₀ x)))) := by
  set Λ := hM.eigenvalues i₀ with hΛ
  set v := hM.eigenfunction i₀ with hvdef
  have h1 : Tendsto (fun T : ℕ ↦ ∑ y, Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y *
      s y * (Real.exp (-((T - K : ℕ) * Λ)) * NormedSpace.exp (((T - K : ℕ) : ℝ) • M) y x)) atTop
        (𝓝 (∑ y, Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y * s y * (v y * v x))) :=
    tendsto_finsetSum _ fun y _ ↦
      ((tendsto_exp_mul_exp hM h₀ y x).comp (tendsto_sub_atTop_nat K)).const_mul _
  have h2 := h1.div (tendsto_exp_mul_exp hM h₀ x x) (mul_ne_zero (hv x) (hv x))
  have h3 : (∑ y, Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y * s y * (v y * v x)) /
      (v x * v x) = ∑ i, Real.exp (K * (hM.eigenvalues i - Λ)) *
        (hM.realCoefficient (fun y ↦ s y * v y) i * (hM.eigenfunction i x / v x)) := by
    have hx := hv x
    rw [div_eq_iff (mul_ne_zero hx hx), sum_mul]
    have h4 : ∀ y, Real.exp (-(K * Λ)) * NormedSpace.exp ((K : ℝ) • M) x y * s y * (v y * v x) =
        ∑ i, Real.exp (K * (hM.eigenvalues i - Λ)) * (hM.eigenfunction i x * v x) *
          (hM.eigenfunction i y * (s y * v y)) := fun y ↦ by
      rw [hM.exp_smul_apply, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, sub_eq_neg_add, Real.exp_add]
      ring
    simp only [h4]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, Matrix.IsHermitian.realCoefficient]
    have hx' : v x ≠ 0 := hx
    field_simp
  rw [← hvdef, h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop K] with T hT
  have h5 : Real.exp (-(K * Λ)) * Real.exp (-((T - K : ℕ) * Λ)) = Real.exp (-(T * Λ)) := by
    rw [← Real.exp_add, Nat.cast_sub hT]
    congr 1
    ring
  symm
  rw [Pi.div_apply, fixedMean, ← mul_div_mul_left _ _ (Real.exp_pos (-(T * Λ))).ne', mul_sum]
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← h5]
  ring

include hM in
/-- **Decay of the effect of a fixed configuration.** If `s v` has components only along
eigenvectors with eigenvalues at most `Λ - g`, the mean of `s` decays with the rate `g`. -/
theorem exists_fixedMean_le (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)
    (hv : ∀ x, hM.eigenfunction i₀ x ≠ 0) (x : X) (s : X → ℝ) {g : ℝ}
    (hs : ∀ i, hM.realCoefficient (fun y ↦ s y * hM.eigenfunction i₀ y) i ≠ 0 →
      hM.eigenvalues i ≤ hM.eigenvalues i₀ - g) :
    ∃ D : ℝ, ∀ K : ℕ, ∀ᶠ T in atTop, fixedMean M T K x s ≤ D * Real.exp (-(g * K)) := by
  set c : X → ℝ := fun i ↦ hM.realCoefficient (fun y ↦ s y * hM.eigenfunction i₀ y) i *
    (hM.eigenfunction i x / hM.eigenfunction i₀ x) with hc
  refine ⟨∑ i, |c i| + 1, fun K ↦ ?_⟩
  refine ((tendsto_fixedMean hM h₀ hv K x s).eventually_lt_const ?_).mono fun T hT ↦ hT.le
  have h1 : ∑ i, Real.exp (K * (hM.eigenvalues i - hM.eigenvalues i₀)) * c i ≤
      (∑ i, |c i|) * Real.exp (-(g * K)) := by
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases h2 : hM.realCoefficient (fun y ↦ s y * hM.eigenfunction i₀ y) i = 0
    · have h3 : c i = 0 := by rw [hc]; dsimp only; rw [h2, zero_mul]
      rw [h3, mul_zero, abs_zero, zero_mul]
    · rw [mul_comm]
      refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (hs i h2) (Nat.cast_nonneg (α := ℝ) K)
      linarith
  refine h1.trans_lt ?_
  rw [add_mul, one_mul]
  exact lt_add_of_pos_right _ (Real.exp_pos _)

end LGT
