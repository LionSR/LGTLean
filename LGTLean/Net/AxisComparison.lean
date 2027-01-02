/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhasePressure
import LGTLean.Net.StableRate
import LGTLean.Net.RejoinedDecay

/-!
# Differences of the pressure of a Potts model on two tori

For the quantum Potts model on the `M × M` torus with the matrix `H = a B + b S`, where `B` is the
sum over the bonds and `S` the sum over the sites (`LGT.SpaceTime.pottsMatrix`), let
`P_M(a, b) = M⁻³ log tr e^{M H}` be the pressure per cell of space-time (`cellPressure K M a b`).
This file bounds the difference of the increments of `P_M` and `P_N` along either coupling, from the
axis `a = 0` or `b = 0` to a positive value:

* `|(P_M(a, b) - P_M(0, b)) - (P_N(a, b) - P_N(0, b))| ≤ 2 a v`, if for all `t ∈ (0, a)` the mean
  numbers of open spatial bonds per cell on both tori are within `t v` of those in the same box of
  radius `R > 3` with a free boundary, `M, N > 2 (R + 1)`;
* `|(P_M(a, b) - P_M(a, 0)) - (P_N(a, b) - P_N(a, 0))| ≤ 27 b v`, if at the couplings `(a, b)` a
  chain of bad cells (a cell is a site with one unit of time; it is bad if one of its bonds in time
  is closed or all its bonds to one neighbouring site are closed) reaches the distance `n` from a
  given cell with probability at most `v` on both tori, `M, N ≥ 2 (n + 1) + 7`.

Both follow from the mean value theorem, since the derivatives of the pressure are local means. In
the second case the probability of the event decreases when `b` is reduced, so the assumption at the
endpoint suffices. All assumptions are for all large numbers `r` of time steps per unit of time.

## Main definitions

* `LGT.SpaceTime.siteDensity`: the derivative of the pressure with respect to `b`.

## Main results

* `LGT.SpaceTime.electric_increment_le`, `LGT.SpaceTime.magnetic_increment_le`: the two bounds.
-/

open Filter Topology Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open PottsTrace TraceSpectrum

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    {M N R n : ℕ} [NeZero M] [NeZero N] {a b v : ℝ}

/-- The pressure is `M⁻³ log tr e^{M H}` with the Potts matrix `H` without twists. -/
theorem cellPressure_eq (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (M : ℕ) [NeZero M] (a b : ℝ) :
    cellPressure K M a b = Real.log (NormedSpace.exp ((M : ℝ) •
      pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace / M ^ 3 := by
  have hu : shiftOperator (fun _ ↦ 1) (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 := by
    ext x y
    simp [shiftOperator, Matrix.one_apply, show (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 from rfl]
  rw [cellPressure, twistedTrace, hu, one_mul]

private theorem continuous_electric (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (M : ℕ) [NeZero M] (b : ℝ) : Continuous (fun x ↦ cellPressure K M x b) := by
  simp only [cellPressure_eq, pottsMatrix_one_eq]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have h := analytic_trace_exp_affine (1 : Matrix ((Fin 2 → ZMod M) → K) _ ℝ)
    (b • siteSum _ K) (bondMatrix 1) M x
  simp only [one_mul] at h
  refine (h.continuousAt.log ?_).div_const _
  rw [← pottsMatrix_one_eq]
  exact (trace_exp_pottsMatrix_pos _ _ _ _).ne'

/-- For `a > 0`, the derivative of the pressure with respect to `a` is `referenceSlope K M a b / a`,
where `referenceSlope` is the derivative with respect to `log a`. -/
theorem hasDerivAt_electric_pressure (K : Type*) [CommGroup K] [Fintype K]
    [DecidableEq K] (M : ℕ) [NeZero M] (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun x ↦ cellPressure K M x b) (referenceSlope K M a b / a) a := by
  let T := phaseTrace M (1 : Fin 2 → K) 1 true a b
  have hT : HasDerivAt T (deriv T 0) 0 := (differentiableAt_phaseTrace _ _ _ _ _ _).hasDerivAt
  have hf := (hT.log (phaseTrace_one_pos _ _ _ _ _).ne').div_const ((M : ℝ) ^ 3)
  have hg := ((hasDerivAt_id' a).div_const a).log (by positivity)
  have h0 : Real.log (a / a) = 0 := by rw [div_self ha.ne', Real.log_one]
  have h := hf.comp_of_eq a hg h0.symm
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [referenceSlope, T, div_self ha.ne']
    ring
  · filter_upwards [lt_mem_nhds ha] with x hx
    simp only [Function.comp_apply, cellPressure, T, phaseTrace, ite_true,
      Real.exp_log (div_pos hx ha), mul_div_cancel₀ _ ha.ne']

private theorem change_le {f g f' g' : ℝ → ℝ} {x ε : ℝ} (hx : 0 < x)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Ioo 0 x, HasDerivAt f (f' t) t ∧ HasDerivAt g (g' t) t ∧ |f' t - g' t| ≤ ε) :
    |(f x - f 0) - (g x - g 0)| ≤ x * ε := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (f - g) (f' - g') hx
    (hf.sub hg).continuousOn (fun t ht ↦ (h t ht).1.sub (h t ht).2.1)
  have h1 := (h t ht).2.2
  simp only [Pi.sub_apply, sub_zero] at he
  rw [he, abs_div, abs_of_pos hx, div_le_iff₀ hx] at h1
  rwa [show f x - f 0 - (g x - g 0) = f x - g x - (f 0 - g 0) by ring, mul_comm x]

/-- Let `a, b > 0`, `3 < R` and `2 (R + 1) < M, N`. If for every `t ∈ (0, a)` the numbers of open
spatial bonds on both tori at the couplings `(t, b)` agree with those in free boxes of radius `R` up
to the error `t v` per cell, then the increments of the pressure from `(0, b)` to `(a, b)` on the
two tori differ by at most `2 a v`. -/
theorem electric_increment_le (ha : 0 < a) (hb : 0 < b)
    (hR : 3 < R) (hM : 2 * (R + 1) < M) (hN : 2 * (R + 1) < N)
    (h : ∀ t ∈ Set.Ioo 0 a, NearBoxRate K M t b R true (t * v) ∧
      NearBoxRate K N t b R true (t * v)) :
    |(cellPressure K M a b - cellPressure K M 0 b) -
      (cellPressure K N a b - cellPressure K N 0 b)| ≤ a * (2 * v) := by
  refine change_le (f := fun t ↦ cellPressure K M t b) (g := fun t ↦ cellPressure K N t b)
    (f' := fun t ↦ referenceSlope K M t b / t)
    (g' := fun t ↦ referenceSlope K N t b / t) ha (continuous_electric K M b)
    (continuous_electric K N b) fun t ht ↦ ⟨hasDerivAt_electric_pressure K M ht.1 b,
      hasDerivAt_electric_pressure K N ht.1 b, ?_⟩
  obtain ⟨F, -, hF, -⟩ := exists_trace_coefficient K ht.1 hb hR true
  rw [← sub_div, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
  refine (abs_sub_le _ F _).trans ?_
  rw [abs_sub_comm F]
  exact (add_le_add ((hF.slope hM).2 _ (h t ht).1) ((hF.slope hN).2 _ (h t ht).2)).trans_eq
    (by ring)

/-- The thermal mean of the sum over the sites of the one-spin averages, per site, at the inverse
temperature `M`. It is the derivative of the pressure with respect to `b`. -/
def siteDensity (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K]
    (M : ℕ) [NeZero M] (a b : ℝ) : ℝ :=
  perturbedMean (a • bondMatrix (M := M) (1 : Fin 2 → K)) (siteSum _ K) M b / M ^ 2

/-- The derivative of the pressure with respect to `b` is `siteDensity K M a b`, for all real `a`
and `b`. -/
theorem hasDerivAt_magnetic_pressure (K : Type*) [CommGroup K] [Fintype K]
    [DecidableEq K] (M : ℕ) [NeZero M] (a b : ℝ) :
    HasDerivAt (cellPressure K M a) (siteDensity K M a b) b := by
  let F := fun t ↦ Real.log (NormedSpace.exp ((M : ℝ) •
    pottsMatrix (M := M) (1 : Fin 2 → K) a t)).trace
  let d := M * perturbedMean (a • bondMatrix (M := M) (1 : Fin 2 → K)) (siteSum _ K) M b
  have h := analytic_trace_exp_affine (1 : Matrix ((Fin 2 → ZMod M) → K) _ ℝ)
    (a • bondMatrix (1 : Fin 2 → K)) (siteSum _ K) M b
  simp only [one_mul] at h
  have hd : HasDerivAt F (deriv F b) b :=
    (h.differentiableAt.log
      (trace_exp_pottsMatrix_pos (M := M) (1 : Fin 2 → K) a b M).ne').hasDerivAt
  have hmin : IsLocalMin (fun t ↦ F t - t * d) b := by
    filter_upwards with t
    have ht := log_trace_tangent ((isHermitian_bondMatrix (M := M) (1 : Fin 2 → K)).smul
      (IsSelfAdjoint.all a)) isHermitian_siteSum M b t
    change F b + (t - b) * d ≤ F t at ht
    change F b - b * d ≤ F t - t * d
    linarith
  have he := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' b).mul_const d))
  have he' : deriv F b = d := by linarith
  rw [he'] at hd
  rw [show cellPressure K M a = (fun t ↦ F t / M ^ 3) from funext (cellPressure_eq _ _ _)]
  refine (hd.div_const _).congr_deriv ?_
  unfold d siteDensity
  field_simp

private theorem average_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → ℝ} {g : Y → ℝ} {ε : ℝ} (h : ∀ x y, f x ≤ g y + ε) :
    (∑ x, f x) / Fintype.card X ≤ (∑ y, g y) / Fintype.card Y + ε := by
  rw [div_le_iff₀ (by positivity), mul_comm _ (Fintype.card X : ℝ), ← nsmul_eq_mul,
    ← card_univ, ← sum_const]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ,
    ← sum_const]
  exact sum_le_sum fun y _ ↦ sub_le_iff_le_add.mpr (h x y)

private theorem average_sites {f : (Fin 2 → ZMod M) → ℝ} {g : (Fin 2 → ZMod N) → ℝ}
    {ε : ℝ} (h : ∀ x y, |f x - g y| ≤ ε) :
    |(∑ x, f x) / M ^ 2 - (∑ y, g y) / N ^ 2| ≤ ε := by
  have h₁ := average_le (f := f) (g := g)
    (fun x y ↦ sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x y)).1)
  have h₂ := average_le (f := g) (g := f)
    (fun y x ↦ sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x y)).2)
  simp only [card_space, Nat.cast_pow] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h₁, sub_le_iff_le_add'.mpr h₂⟩

/-- Let `K` be nontrivial, `a, b > 0` and `2 (n + 1) + 7 ≤ M, N`. If, for all large numbers of time
steps, a chain of bad cells reaches the distance `n` from each cell with probability at most `v` on
both tori, then the means `siteDensity` of the two tori differ by at most `27 v`. -/
theorem abs_siteDensity_sub_le [Nontrivial K] (ha : 0 < a) (hb : 0 < b)
    (hv : 0 ≤ v) (hM : 2 * (n + 1) + 7 ≤ M) (hN : 2 * (n + 1) + 7 ≤ N)
    (h : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      TorusBadBound K (odds (Fintype.card K) a b r : Bond 2 M (M * r) → ℝ) n v ∧
      TorusBadBound K (odds (Fintype.card K) a b r : Bond 2 N (N * r) → ℝ) n v) :
    |siteDensity K M a b - siteDensity K N a b| ≤ 27 * v := by
  have hl (L : ℕ) [NeZero L] := (tendsto_siteMean (K := K) (d := 2) (M := L) ha hb L).div_const
    ((L : ℝ) ^ 2)
  refine le_of_tendsto ((hl M).sub (hl N)).abs ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with m hm
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  have hq' : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨h₁, h₂⟩ := @hm (inferInstance : NeZero (m + 1))
  refine average_sites fun x y ↦ ?_
  have hu := offProb_le_of_torus hq ha hb (by decide : 1 ≤ 2) (by omega)
    hM hM hN hN hv h₁ (x, -1) (y, -1)
  have hd := offProb_le_of_torus hq ha hb (by decide : 1 ≤ 2) (by omega)
    hN hN hM hM hv h₂ (y, -1) (x, -1)
  rw [offProb_eq, offProb_eq] at hu hd
  push_cast at hu hd
  let t := Fintype.card K * ((m : ℝ) + 1) / b
  have ht : 0 < t := by unfold t; positivity
  have h₃ := inv_le_one_of_one_le₀ hq'
  have hc : (1 - (Fintype.card K : ℝ)⁻¹) * (t / (1 + t)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (sub_nonneg.mpr h₃) (by positivity), ?_⟩
    exact (mul_le_of_le_one_right (sub_nonneg.mpr h₃)
      ((div_le_one (by positivity)).mpr (by linarith))).trans (by simp)
  rw [add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_left, ← mul_sub, ← mul_assoc,
    abs_mul, abs_of_nonneg hc.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ?_
  unfold seamBond
  rw [abs_le]
  constructor <;> linarith only [hu, hd]

/-- Let `K` be nontrivial, `a, b > 0` and `2 (n + 1) + 7 ≤ M, N`. If at the couplings `(a, b)`, for
all large numbers of time steps, a chain of bad cells reaches the distance `n` from each cell with
probability at most `v` on both tori, then the increments of the pressure from `(a, 0)` to `(a, b)`
on the two tori differ by at most `27 b v`. -/
theorem magnetic_increment_le [Nontrivial K] (ha : 0 < a) (hb : 0 < b)
    (hv : 0 ≤ v) (hM : 2 * (n + 1) + 7 ≤ M) (hN : 2 * (n + 1) + 7 ≤ N)
    (h : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      TorusBadBound K (odds (Fintype.card K) a b r : Bond 2 M (M * r) → ℝ) n v ∧
      TorusBadBound K (odds (Fintype.card K) a b r : Bond 2 N (N * r) → ℝ) n v) :
    |(cellPressure K M a b - cellPressure K M a 0) -
      (cellPressure K N a b - cellPressure K N a 0)| ≤ b * (27 * v) := by
  have hc (L : ℕ) [NeZero L] : Continuous (cellPressure K L a) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_magnetic_pressure K L a t).continuousAt
  refine change_le (f' := siteDensity K M a) (g' := siteDensity K N a) hb (hc M) (hc N)
    fun t ht ↦ ⟨hasDerivAt_magnetic_pressure _ _ _ _, hasDerivAt_magnetic_pressure _ _ _ _,
      abs_siteDensity_sub_le ha ht.1 hv hM hN ?_⟩
  filter_upwards [h] with r hr inst
  exact ⟨hr.1.mono_odds (by positivity) ha ht.1 le_rfl ht.2.le,
    hr.2.mono_odds (by positivity) ha ht.1 le_rfl ht.2.le⟩

end LGT.SpaceTime

end
