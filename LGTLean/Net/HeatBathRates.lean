/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathEntropy
import LGTLean.Net.HeatBathL2

/-!
# Entropy production and spectral gap for heat baths

For the unit-rate generator, entropy production is the sum of the two
orientations of relative entropy at each site. Keeping only the forward term
gives the stronger inequality of approximate tensorization. Linearization at
the constant density bounds their optimal rates by twice the spectral gap
and the spectral gap, respectively. All densities are strictly positive
continuous functions, with no normalization constraint.
-/

noncomputable section

open Finset MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace LGT.HeatBath

/-- Quadratic comparison on an interval separated from zero. -/
theorem divergence.quadratic {a b x y : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    2 * a * divergence x y ≤ (x - y) ^ 2 ∧ (x - y) ^ 2 ≤ 2 * b * divergence x y := by
  let z (t : ℝ) := x + t * (y - x)
  have hz {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : z t ∈ Set.Icc a b :=
    (convex_Icc a b).add_smul_sub_mem hx hy ht
  have h (k : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, 2 * k * divergence x y - (x - y) ^ 2 =
      2 * t * (y - x) ^ 2 * (k - z t) / z t := by
    let f (t : ℝ) := 2 * k * divergence x (z t) - (x - z t) ^ 2
    let g (t : ℝ) := 2 * t * (y - x) ^ 2 * (k - z t) / z t
    have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
      have hp := (ha.trans_le (hz ht).1).ne'
      have hd : HasDerivAt z (y - x) t := by
        simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (y - x)).const_add x)
      have hd' := ((((hd.log hp).const_sub (Real.log x)).const_mul x).sub_const x).add hd
      convert (hd'.const_mul (2 * k)).sub ((hd.const_sub x).pow 2) using 1
      · rfl
      dsimp [g]
      field_simp
      unfold z
      ring
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht))
    refine ⟨t, ht, ?_⟩
    change _ = g t
    rw [ht']
    simp [f, z, divergence]
    ring
  obtain ⟨t, ht, he⟩ := h a
  obtain ⟨u, hu, he'⟩ := h b
  have ht' := hz (Set.Ioo_subset_Icc_self ht)
  have hu' := hz (Set.Ioo_subset_Icc_self hu)
  constructor
  · rw [← sub_nonpos, he]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (sub_nonpos.mpr ht'.1))
      (ha.le.trans ht'.1)
  · rw [← sub_nonneg, he']
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
      (sub_nonneg.mpr hu'.2)) (ha.le.trans hu'.1)

namespace Weight

variable {E G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Fintype E] [DecidableEq E]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)] (W : Weight E G)
  {A : Finset E} {K θ : ℝ}

/-- The sum of the forward and a multiple of the reverse conditional
divergences. The cases `θ = 0, 1` are tensorization and entropy dissipation. -/
def production (A : Finset E) (θ : ℝ) (F : Weight E G) : ℝ :=
  ∑ e ∈ A, (W.entropy μ {e} F + θ * W.rel μ (W.cond μ {e} F) F)

/-- Admissible rates in the entropy inequality. -/
def entropyRates (A : Finset E) (θ : ℝ) : Set ℝ :=
  {ρ | ∀ F, ρ * W.entropy μ A F ≤ W.production μ A θ F}

/-- Optimal rate for each of the two entropy inequalities. -/
def entropyRate (A : Finset E) (θ : ℝ) : ℝ := sSup (W.entropyRates μ A θ)

@[simp] theorem production_zero (A : Finset E) (F : Weight E G) :
    W.production μ A 0 F = ∑ e ∈ A, W.entropy μ {e} F := by simp [production]

/-- At `θ = 1` this form is exactly the pairing with the generator on
the full complex Gibbs space. -/
theorem production_one [One G] (F : Weight E G) :
    W.production μ univ 1 F =
      (⟪W.ofRealL2 μ F.logVal, W.generatorL2 μ (W.ofRealL2 μ F.val)⟫_ℂ).re := by
  rw [production, generatorL2, sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [sub_apply, one_apply_eq_self, projL2_ofRealL2,
    ← map_sub, inner_ofRealL2, Complex.ofReal_re, one_mul]
  change _ = W.mass μ (F.logVal * (F.val - W.proj μ {e} F.val))
  rw [entropy, rel, rel, ← map_add]
  have hf := W.mass_proj_mul μ F.val (off_logVal (W.cond_off μ {e} F))
  rw [mul_sub F.logVal]
  simp only [cond_val, mul_sub, map_add, map_sub, hf, mul_comm F.logVal, mass_proj]
  ring

omit [DecidableEq E] [T2Space G] in
theorem rel_quadratic (F H : Weight E G) {a b : ℝ} (ha : 0 < a)
    (hf : ∀ x, F.val x ∈ Set.Icc a b) (hh : ∀ x, H.val x ∈ Set.Icc a b) :
    2 * a * W.rel μ F H ≤ W.sq μ (F.val - H.val) ∧
      W.sq μ (F.val - H.val) ≤ 2 * b * W.rel μ F H := by
  unfold rel
  change (2 * a) • W.mass μ _ ≤ W.mass μ ((F.val - H.val) ^ 2) ∧
    W.mass μ ((F.val - H.val) ^ 2) ≤ (2 * b) • W.mass μ _
  rw [← map_smul, ← map_smul]
  exact ⟨W.mass_mono μ fun x ↦ (divergence.quadratic ha (hf x) (hh x)).1,
    W.mass_mono μ fun x ↦ (divergence.quadratic ha (hf x) (hh x)).2⟩

private theorem cond_mem_Icc (A : Finset E) {F : Weight E G} {a b : ℝ}
    (hf : ∀ x, F.val x ∈ Set.Icc a b) (x : E → G) :
    (W.cond μ A F).val x ∈ Set.Icc a b := by
  have he (k : ℝ) : W.proj μ A (ContinuousMap.const (E → G) k) =
      ContinuousMap.const (E → G) k := W.proj_fixed μ fun _ _ _ ↦ rfl
  have h₁ := W.proj_mono μ A (show ContinuousMap.const (E → G) a ≤ F.val
    from fun y ↦ (hf y).1)
  have h₂ := W.proj_mono μ A (show F.val ≤ ContinuousMap.const (E → G) b
    from fun y ↦ (hf y).2)
  rw [he] at h₁ h₂
  exact ⟨h₁ x, h₂ x⟩

variable {μ W}

/-- Linearization without differentiating an integral. Apply the assumed
inequality to `c + f` with arbitrarily large `c`. Both orientations of the
conditional divergence then cost the same to leading order. -/
theorem poincare_of_production (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (h : ∀ F, W.entropy μ A F ≤ K * W.production μ A θ F) :
    W.Poincare μ A (K * (1 + θ)) := by
  intro f
  let X := W.energy μ A f
  let Y := K * (1 + θ) * ∑ e ∈ A, W.energy μ {e} f
  change X ≤ Y
  by_contra! hxy
  obtain ⟨c, hc⟩ := exists_gt (max ‖f‖ (‖f‖ * (X + Y) / (X - Y)))
  obtain ⟨hc, hd⟩ := max_lt_iff.mp hc
  have h₀ := sub_pos.mpr hc
  have h₁ := add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt hc) (norm_nonneg f)
  have hf (x : E → G) : c + f x ∈ Set.Icc (c - ‖f‖) (c + ‖f‖) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (show |f x| ≤ ‖f‖ by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    exact ⟨by linarith, by linarith⟩
  let F : Weight E G := ⟨ContinuousMap.const (E → G) c + f, fun x ↦ h₀.trans_le (hf x).1⟩
  have hF : ∀ x, F.val x ∈ Set.Icc (c - ‖f‖) (c + ‖f‖) := hf
  have he (B : Finset E) : F.val - (W.cond μ B F).val = f - W.proj μ B f := by
    rw [cond_val]
    change ContinuousMap.const (E → G) c + f - W.proj μ B
      (ContinuousMap.const (E → G) c + f) = _
    rw [map_add, W.proj_fixed μ (show Off B (ContinuousMap.const (E → G) c)
      from fun _ _ _ ↦ rfl), add_sub_add_left_eq_sub]
  have hl : X ≤ 2 * (c + ‖f‖) * (K * W.production μ A θ F) := by
    have h' := (W.rel_quadratic μ _ _ h₀ hF (W.cond_mem_Icc μ A hF)).2
    rw [he] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (h F) (by positivity))
  have hu : 2 * (c - ‖f‖) * (K * W.production μ A θ F) ≤ Y := by
    unfold Y production
    rw [mul_left_comm, mul_assoc K]
    apply mul_le_mul_of_nonneg_left _ hK
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    have hh := W.cond_mem_Icc μ {e} hF
    have h' := (W.rel_quadratic μ _ _ h₀ hF hh).1
    have h'' := (W.rel_quadratic μ _ _ h₀ hh hF).1
    rw [he] at h'
    rw [← neg_sub F.val, he, sq, neg_sq] at h''
    rw [mul_add, add_mul, one_mul, mul_left_comm _ θ]
    exact add_le_add h' (mul_le_mul_of_nonneg_left h'' hθ)
  have h' := mul_le_mul_of_nonneg_left hl h₀.le
  have h'' := mul_le_mul_of_nonneg_left hu h₁.le
  linarith only [h', h'', (div_lt_iff₀ (sub_pos.mpr hxy)).mp hd]

theorem Tensorizes.poincare (h : W.Tensorizes μ A K) (hK : 0 ≤ K) :
    W.Poincare μ A K := by
  simpa using poincare_of_production (μ := μ) (W := W) (A := A) (le_refl 0) hK
    (fun F ↦ by simpa using h F)

/-- Tensorization gives a lower bound on both rates, for arbitrary alphabets. -/
theorem Tensorizes.inv_mem_entropyRates (h : W.Tensorizes μ A K)
    (hK : 0 < K) (hθ : 0 ≤ θ) : K⁻¹ ∈ W.entropyRates μ A θ := by
  intro F
  rw [inv_mul_le_iff₀ hK]
  exact (h F).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦
    le_add_of_nonneg_right (mul_nonneg hθ (W.rel_nonneg μ _ _))) hK.le)

/-- Optimal constants on a nontrivial product with full support. For
`θ = 0` the rate is at most the gap. For `θ = 1` it is at most twice the gap. -/
theorem Tensorizes.entropyRate_spec [One G] [Nonempty E] [Nontrivial G]
    [(Measure.pi μ).IsOpenPosMeasure] (h : W.Tensorizes μ univ K)
    (hK : 0 < K) (hθ : 0 ≤ θ) :
    IsGreatest (W.entropyRates μ univ θ) (W.entropyRate μ univ θ) ∧
      K⁻¹ ≤ W.entropyRate μ univ θ ∧
      W.entropyRate μ univ θ ≤ (1 + θ) * W.gapL2 μ := by
  have h₀ := h.inv_mem_entropyRates hK hθ
  have hp := (h.poincare hK.le).gapL2_spec_of_fullSupport.2.1.gap_pos
  have hu : ∀ ρ ∈ W.entropyRates μ univ θ, ρ ≤ (1 + θ) * W.gapL2 μ := by
    intro ρ hρ
    rcases le_or_gt ρ 0 with hr | hr
    · exact hr.trans (by positivity)
    have he : W.Poincare μ univ (ρ⁻¹ * (1 + θ)) :=
      poincare_of_production hθ (by positivity) fun F ↦
        (le_inv_mul_iff₀ hr).mpr (hρ F)
    have hl := he.gapL2_spec_of_fullSupport.2.2.1
    rw [mul_inv_rev, inv_inv, inv_mul_le_iff₀ (by positivity : 0 < 1 + θ)] at hl
    exact hl
  have hb : BddAbove (W.entropyRates μ univ θ) := ⟨_, fun _ h' ↦ hu _ h'⟩
  have hne : (W.entropyRates μ univ θ).Nonempty := ⟨_, h₀⟩
  refine ⟨⟨?_, fun _ h' ↦ le_csSup hb h'⟩, le_csSup hb h₀, csSup_le hne hu⟩
  intro F
  rcases (W.entropy_nonneg μ F univ).eq_or_lt with he | he
  · rw [← he, mul_zero]
    simpa only [← he, mul_zero] using h₀ F
  exact (le_div_iff₀ he).mp (csSup_le hne fun _ h' ↦ (le_div_iff₀ he).mpr (h' F))

/-- The sharp factor two from linearizing the entropy of a square.
Any right side invariant under constant shifts gives a variance bound. -/
theorem energy_le_of_entropyOf_add {ρ : ℝ} (f : C(E → G, ℝ)) (hρ : 0 ≤ ρ)
    (h : ∀ c : ℝ, ρ * W.entropyOf μ A ((ContinuousMap.const _ c + f) ^ 2) ≤ K) :
    2 * ρ * W.energy μ A f ≤ K := by
  let X := 2 * ρ * W.energy μ A f
  change X ≤ K
  by_contra! hK
  obtain ⟨c, hc⟩ := exists_gt (max (2 * ‖f‖) (16 * ‖f‖ * K / (X - K)))
  obtain ⟨hc, hk⟩ := max_lt_iff.mp hc
  have hc' : 0 < c := lt_of_le_of_lt (by positivity) hc
  let a := c - ‖f‖
  let b := c + ‖f‖
  have ha : 0 < a := by unfold a; linarith
  have hf (x : E → G) : c + f x ∈ Set.Icc a b := by
    obtain ⟨hl, hu⟩ := abs_le.mp (show |f x| ≤ ‖f‖ by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    exact ⟨by unfold a; linarith, by unfold b; linarith⟩
  let u := ContinuousMap.const (E → G) c
  let F : Weight E G := ⟨(u + f) ^ 2, fun x ↦ pow_pos (ha.trans_le (hf x).1) 2⟩
  have hF (x : E → G) : F.val x ∈ Set.Icc (a ^ 2) (b ^ 2) :=
    ⟨pow_le_pow_left₀ ha.le (hf x).1 2, pow_le_pow_left₀ (ha.le.trans (hf x).1) (hf x).2 2⟩
  let P := W.cond μ A F
  have hP := W.cond_mem_Icc μ A hF
  have hl : (2 * a) ^ 2 * W.energy μ A f ≤ W.sq μ (F.val - P.val) := by
    have hu : Off A u := fun _ _ _ ↦ rfl
    refine (mul_le_mul_of_nonneg_left (W.energy_le μ f
      ((off_root (W.cond_off μ A F)).sub hu)) (_root_.sq_nonneg _)).trans ?_
    change (2 * a) ^ 2 • W.mass μ ((f - (P.root - u)) ^ 2) ≤ W.mass μ ((F.val - P.val) ^ 2)
    rw [← map_smul]
    refine W.mass_mono μ fun x ↦ ?_
    have hp : a ≤ P.root x := Real.le_sqrt_of_sq_le (hP x).1
    change (2 * a) ^ 2 * (f x - (P.root x - c)) ^ 2 ≤ ((c + f x) ^ 2 - P.val x) ^ 2
    have he : P.val x = P.root x ^ 2 := (Real.sq_sqrt (P.pos x).le).symm
    rw [he, sq_sub_sq, mul_pow (c + f x + P.root x),
      show f x - (P.root x - c) = c + f x - P.root x by ring]
    apply mul_le_mul_of_nonneg_right _ (_root_.sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hp, (hf x).1]) 2
  have hu := (W.rel_quadratic μ F P (pow_pos ha 2) hF hP).2
  have he : ρ * W.rel μ F P ≤ K := by
    rw [← show W.entropy μ A F = W.rel μ F P from rfl, entropy_eq_entropyOf]
    exact h c
  have hm : a ^ 2 * X ≤ b ^ 2 * K := by
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (hl.trans hu) hρ,
      mul_le_mul_of_nonneg_left he (_root_.sq_nonneg b)]
  have h₁ : c ^ 2 ≤ 4 * a ^ 2 := by
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ hc'.le (show c ≤ 2 * a by unfold a; linarith) 2
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sub_pos.mpr hK).le
  have h₃ := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr hK)).mp hk) hc'
  unfold a b at hm
  unfold a at h₂
  linarith only [hm, h₂, h₃]

end Weight

end LGT.HeatBath
