/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainEntropy

/-!
# Conditional entropy and variance under a cover by finitely many weights

Let `W` be a positive continuous density on `E → G`, where `E` is finite and `G` is a compact space,
with respect to a product of probability measures (`LGT.HeatBath.Weight E G`). For a set `A ⊆ E`,
let `Ent_W(F)` and `Var_W(f)` denote the entropy and the variance under the conditional law given
the coordinates outside `A`, integrated over these coordinates and not normalized
(`Weight.entropyOf`, `Weight.energy`). Suppose that finitely many weights `U_i` satisfy
`W ≤ ∑ U_i ≤ b W` and `r⁻¹ W ≤ U_i ≤ r W` pointwise, with `r ≥ 1`. Then for all continuous `f`

`Ent_W(f²) ≤ 2 ∑ i, Ent_{U_i}(f²) + 16 (1 + 2 log r) b Var_W(f)`.

The dependence on the ratio `r` is logarithmic. The bound is proved first for positive densities, by
comparing the relative entropies, and then for `f²` by adding a positive constant.

## Main results

* `LGT.HeatBath.Weight.entropy_le_sum_of_cover`, `LGT.HeatBath.Weight.entropyOf_le_sum_of_cover`:
  the bound for positive densities and for squares.
* `LGT.HeatBath.Weight.sq_sub_means_le`: the difference of the means of `f` under two weights that
  both dominate a multiple of a function `u`.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath.Weight

variable {E G ι : Type*} [TopologicalSpace G] [DecidableEq E] [Fintype E]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]
  {W : Weight E G} {U : ι → Weight E G} {I : Finset ι} {b r : ℝ}

omit [DecidableEq E] [T2Space G] in
/-- If `W ≤ ∑ U_i` pointwise, the relative entropy `∫ W (F log (F/H) - F + H)` of two positive
densities is at most the sum of those with `U_i` in place of `W`. -/
theorem rel_le_sum (h : ∀ x, W.val x ≤ ∑ i ∈ I, (U i).val x) (F H : Weight E G) :
    W.rel μ F H ≤ ∑ i ∈ I, (U i).rel μ F H := by
  let d := F.val * (F.logVal - H.logVal) - F.val + H.val
  change mean μ (W.val * d) ≤ ∑ i ∈ I, mean μ ((U i).val * d)
  rw [← map_sum, ← sum_mul]
  refine mean_mono μ (mul_le_mul_of_nonneg_right ?_ ?_)
  · intro x
    change W.val x ≤ (∑ i ∈ I, (U i).val) x
    rw [sum_apply]
    exact h x
  exact fun x ↦ divergence.nonneg (F.pos x) (H.pos x)

omit [DecidableEq E] [T2Space G] in
/-- If `∑ U_i ≤ b W` pointwise, then `∑ i, ∫ U_i f² ≤ b ∫ W f²`. -/
theorem sum_sq_le (h : ∀ x, ∑ i ∈ I, (U i).val x ≤ b * W.val x) (f : C(E → G, ℝ)) :
    ∑ i ∈ I, (U i).sq μ f ≤ b * W.sq μ f := by
  change ∑ i ∈ I, mean μ ((U i).val * f ^ 2) ≤ b • mean μ (W.val * f ^ 2)
  rw [← map_sum, ← map_smul, ← sum_mul, ← smul_mul_assoc]
  refine mean_mono μ (mul_le_mul_of_nonneg_right ?_ (fun x ↦ _root_.sq_nonneg (f x)))
  intro x
  change (∑ i ∈ I, (U i).val) x ≤ b * W.val x
  rw [sum_apply]
  exact h x

/-- Let `W ≤ ∑ U_i ≤ b W` pointwise and `r ≥ 1`, and suppose that for each `i` the conditional
expectation of the positive density `F` under `U_i` is at most `r²` times that under `W`. Then
`Ent_W(F) ≤ 2 ∑ i, Ent_{U_i}(F) + 16 (1 + 2 log r) b Var_W(√F)`. -/
theorem entropy_le_sum_of_cover (hb : 0 ≤ b) (hr : 1 ≤ r)
    (h : ∀ x, W.val x ≤ ∑ i ∈ I, (U i).val x)
    (h' : ∀ x, ∑ i ∈ I, (U i).val x ≤ b * W.val x)
    (A : Finset E) (F : Weight E G)
    (hc : ∀ i ∈ I, ((U i).cond μ A F).val ≤ r ^ 2 • (W.cond μ A F).val) :
    W.entropy μ A F ≤ 2 * ∑ i ∈ I, (U i).entropy μ A F +
      16 * (1 + 2 * Real.log r) * b * W.energy μ A F.root := by
  let H := W.cond μ A F
  have he : W.sq μ (F.root - H.root) ≤ 2 * W.energy μ A F.root := by
    have hh : W.cond μ ∅ F = F := Weight.ext (W.proj_empty μ _)
    simpa only [hh] using W.sq_root_cond_le μ F (empty_subset A)
  refine (rel_le_sum μ h F H).trans ((sum_le_sum fun i hi ↦
    (U i).rel_truncated_triangle μ F ((U i).cond μ A F) H hr (hc i hi)).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hl := Real.log_nonneg hr
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    ((sum_sq_le μ h' _).trans (mul_le_mul_of_nonneg_left he hb)) (by positivity)).trans_eq ?_)
  ring

private theorem regularized_sqrt {x y t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt (x ^ 2 + t) - Real.sqrt (y ^ 2 + t)) ^ 2 ≤ (x - y) ^ 2 := by
  have h : x * y + t ≤ Real.sqrt (x ^ 2 + t) * Real.sqrt (y ^ 2 + t) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg ht (_root_.sq_nonneg (x - y))]
  rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [h]

private theorem energy_regularized (A : Finset E) (f : C(E → G, ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (F : Weight E G) (hF : F.val = f ^ 2 + t • 1) :
    W.energy μ A F.root ≤ W.energy μ A f := by
  let p := W.proj μ A f
  let q : C(E → G, ℝ) := ⟨fun x ↦ Real.sqrt (p x ^ 2 + t), by fun_prop⟩
  have hq : Off A q := by
    intro x y he
    simp only [q, ContinuousMap.coe_mk, show p x = p y from W.proj_off μ A f he]
  refine (W.energy_le μ _ hq).trans (W.mass_mono μ ?_)
  intro x
  change (Real.sqrt (F.val x) - Real.sqrt (p x ^ 2 + t)) ^ 2 ≤ (f x - p x) ^ 2
  simpa [hF] using regularized_sqrt (x := f x) (y := p x) ht

/-- **Entropy under a cover.** Let `W ≤ ∑ U_i ≤ b W` and `r⁻¹ W ≤ U_i ≤ r W` pointwise, with `b ≥ 0`
and `r ≥ 1`. Then `Ent_W(f²) ≤ 2 ∑ i, Ent_{U_i}(f²) + 16 (1 + 2 log r) b Var_W(f)` for every
continuous real `f`, which may have zeros. -/
theorem entropyOf_le_sum_of_cover (hb : 0 ≤ b) (hr : 1 ≤ r)
    (h : ∀ x, W.val x ≤ ∑ i ∈ I, (U i).val x)
    (h' : ∀ x, ∑ i ∈ I, (U i).val x ≤ b * W.val x)
    (hc : ∀ i ∈ I, ∀ x, (U i).val x ≤ r * W.val x ∧ W.val x ≤ r * (U i).val x)
    (A : Finset E) (f : C(E → G, ℝ)) :
    W.entropyOf μ A (f ^ 2) ≤ 2 * ∑ i ∈ I, (U i).entropyOf μ A (f ^ 2) +
      16 * (1 + 2 * Real.log r) * b * W.energy μ A f := by
  let L := 16 * (1 + 2 * Real.log r) * b
  have hl := Real.log_nonneg hr
  have hL : 0 ≤ L := by unfold L; positivity
  let g (t : ℝ) := f ^ 2 + t • 1
  let P (t : ℝ) := W.entropyOf μ A (g t) ≤ 2 * ∑ i ∈ I, (U i).entropyOf μ A (g t) +
    L * W.energy μ A f
  have hp : IsClosed {t | P t} := isClosed_le (W.continuous_entropyOf_add μ A (f ^ 2))
    ((continuous_const.mul (continuous_finsetSum _ (fun i _ ↦
      (U i).continuous_entropyOf_add μ A (f ^ 2)))).add continuous_const)
  have ht : Set.Ioi 0 ⊆ {t | P t} := by
    intro t ht
    let F : Weight E G := ⟨g t, fun x ↦ by
      simpa [g] using add_pos_of_nonneg_of_pos (_root_.sq_nonneg (f x)) (show 0 < t from ht)⟩
    have he := entropy_le_sum_of_cover μ hb hr h h' A F (fun i hi ↦ by
      rw [pow_two]
      exact (U i).cond_le_cond μ F (zero_le_one.trans hr)
        (fun x ↦ (hc i hi x).1) (fun x ↦ (hc i hi x).2) A)
    have he' := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (energy_regularized μ (W := W) A f (le_of_lt ht) F rfl) hL))
    simp only [entropy_eq_entropyOf] at he'
    exact he'
  have h₀ : P 0 := hp.closure_subset_iff.mpr ht
    (by simp [closure_Ioi] : (0 : ℝ) ∈ closure (Set.Ioi 0))
  simpa only [P, g, zero_smul, add_zero] using h₀

section Means

variable (W V : Weight E G)

/-- The conditional expectation on all coordinates is a constant function. -/
theorem proj_univ_apply_eq (f : C(E → G, ℝ)) (x y : E → G) :
    W.proj μ univ f x = W.proj μ univ f y :=
  W.proj_off μ univ f (fun e he ↦ False.elim (he (mem_univ e)))

/-- Let `u ≥ 0` with `u ≤ r W` and `u ≤ r V` pointwise. Then the means `m_W`, `m_V` of `f` under `W`
and `V` satisfy `(∫ u) (m_W - m_V)² ≤ 2 r (Var_W(f) + Var_V(f))`, with unnormalized variances. -/
theorem sq_sub_means_le {u : C(E → G, ℝ)} (hu : 0 ≤ u)
    (huW : ∀ y, u y ≤ r * W.val y) (huV : ∀ y, u y ≤ r * V.val y)
    (f : C(E → G, ℝ)) (x : E → G) :
    mean μ u * (W.proj μ univ f x - V.proj μ univ f x) ^ 2 ≤
      2 * r * (W.energy μ univ f + V.energy μ univ f) := by
  let a := W.proj μ univ f
  let b := V.proj μ univ f
  rw [mul_comm (mean μ u)]
  change ((a x - b x) ^ 2) • mean μ u ≤
    (2 * r) • (mean μ (W.val * (f - a) ^ 2) + mean μ (V.val * (f - b) ^ 2))
  rw [← map_smul, ← map_add, ← map_smul]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun y ↦ ?_)
  change (a x - b x) ^ 2 * u y ≤
    2 * r * (W.val y * (f y - a y) ^ 2 + V.val y * (f y - b y) ^ 2)
  have ha : a x = a y := W.proj_univ_apply_eq μ f x y
  have hb : b x = b y := V.proj_univ_apply_eq μ f x y
  rw [ha, hb]
  linarith only [mul_nonneg (show 0 ≤ u y from hu y)
      (_root_.sq_nonneg (2 * f y - a y - b y)),
    mul_le_mul_of_nonneg_right (huW y) (_root_.sq_nonneg (f y - a y)),
    mul_le_mul_of_nonneg_right (huV y) (_root_.sq_nonneg (f y - b y))]

/-- With the means `m_W`, `m_V` of `f` under `W` and `V`,
`∫ W (f - m_V)² = Var_W(f) + (∫ W) (m_W - m_V)²`. -/
theorem sq_sub_proj_univ (f : C(E → G, ℝ)) (x : E → G) :
    W.sq μ (f - V.proj μ univ f) = W.energy μ univ f +
      mean μ W.val * (W.proj μ univ f x - V.proj μ univ f x) ^ 2 := by
  rw [← W.pythagoras μ f (V.proj_off μ univ f)]
  congr 1
  rw [mul_comm (mean μ W.val)]
  change mean μ _ = ((W.proj μ univ f x - V.proj μ univ f x) ^ 2) • mean μ W.val
  rw [← map_smul]
  congr 1
  ext y
  simp only [mul_apply, pow_apply, sub_apply, smul_apply, smul_eq_mul,
    W.proj_univ_apply_eq μ f y x, V.proj_univ_apply_eq μ f y x, mul_comm]

end Means

omit [DecidableEq E] [T2Space G] in
/-- If `W ≤ ∑ U_i` pointwise, then `∫ W f² ≤ ∑ i, ∫ U_i f²`. -/
theorem sq_le_sum_of_cover (h : ∀ x, W.val x ≤ ∑ i ∈ I, (U i).val x)
    (f : C(E → G, ℝ)) : W.sq μ f ≤ ∑ i ∈ I, (U i).sq μ f := by
  simp only [sq, ← map_sum, ← sum_mul]
  refine mean_mono μ (mul_le_mul_of_nonneg_right ?_ (fun x ↦ _root_.sq_nonneg (f x)))
  intro x
  change W.val x ≤ (∑ i ∈ I, (U i).val) x
  rw [sum_apply]
  exact h x

end LGT.HeatBath.Weight
