/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeatBathEntropy

/-!
# Transferring one-site inequalities to an interacting system

The input is a variance or entropy estimate for each one-site slice against its
*reference* law, holding with every choice of the other spins. In a Gibbs measure
satisfying heat-bath Poincaré or entropy tensorization, the extra cost is only the
maximum weight ratio for a single update. The supplied energy density can for
instance be a multiple of the squared gradient in that coordinate.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.HeatBath

variable {E G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- Variance in the reference probability law of one spin. -/
def referenceVariance (ν : Measure G) (f : G → ℝ) : ℝ :=
  ∫ z, (f z - ∫ t, f t ∂ν) ^ 2 ∂ν

/-- Entropy in the reference probability law of one spin. -/
def referenceEntropy (ν : Measure G) (f : G → ℝ) : ℝ :=
  (∫ z, f z * Real.log (f z) ∂ν) - (∫ t, f t ∂ν) * Real.log (∫ t, f t ∂ν)

variable [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] (μ : E → Measure G)
  [∀ e, IsProbabilityMeasure (μ e)]

theorem resample_singleton (e : E) (f : C(E → G, ℝ)) (x : E → G) :
    resample μ {e} f x = ∫ t, f (Function.update x e t) ∂μ e := by
  have he (y : E → G) : ({e} : Finset E).piecewise y x = Function.update x e (y e) := by
    funext i
    by_cases hi : i = e
    · simp [hi]
    · simp [hi]
  have hm := measurePreserving_eval μ e
  have hc : Continuous fun t ↦ f (Function.update x e t) :=
    f.continuous.comp (continuous_const.update e continuous_id)
  rw [resample_apply]
  simp only [he]
  exact ((integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable).symm.trans
    (congrArg (fun ν ↦ ∫ t, f (Function.update x e t) ∂ν) hm.map_eq))

theorem resample_univ (f : C(E → G, ℝ)) (x : E → G) :
    resample μ univ f x = mean μ f := by
  simp [resample_apply, mean]

namespace Weight

variable (W : Weight E G) {A : Finset E}

omit [DecidableEq E] [T2Space G] in
/-- Total mass of the unnormalized Gibbs law. -/
theorem mass_one_pos : 0 < W.mass μ 1 := by
  change 0 < mean μ (W.val * 1)
  rw [mul_one]
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (W.pos x).le)
    (W.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
  have hs : Function.support W.val = Set.univ := Set.eq_univ_of_forall fun x ↦ (W.pos x).ne'
  rw [hs, measure_univ]
  exact one_pos

theorem proj_univ (f : C(E → G, ℝ)) (x : E → G) :
    W.proj μ univ f x = W.mass μ f / W.mass μ 1 := by
  rw [proj_apply, resample_univ, resample_univ]
  change _ = mean μ (W.val * f) / mean μ (W.val * 1)
  rw [mul_one]

/-- The left side of full entropy tensorization is the usual entropy times the
partition function. -/
theorem entropyOf_univ (f : C(E → G, ℝ)) :
    W.entropyOf μ univ f =
      W.mass μ (xlogx f) - W.mass μ f * Real.log (W.mass μ f / W.mass μ 1) := by
  have he : xlogx (W.proj μ univ f) =
      Real.log (W.mass μ f / W.mass μ 1) • W.proj μ univ f := by
    ext x
    simp [xlogx, W.proj_univ μ, mul_comm]
  rw [entropyOf, he, map_smul, smul_eq_mul, mass_proj, mul_comm (Real.log _)]

theorem proj_eq_resample (hw : Off A W.val) (f : C(E → G, ℝ)) :
    W.proj μ A f = resample μ A f := by
  ext x
  rw [proj_apply, resample_mul μ hw, resample_fixed μ hw, mul_apply]
  exact mul_div_cancel_left₀ _ (W.pos x).ne'

theorem mass_resample (hw : Off A W.val) (f : C(E → G, ℝ)) :
    W.mass μ (resample μ A f) = W.mass μ f := by
  rw [← W.proj_eq_resample μ hw, mass_proj]

variable {W} {f g : C(E → G, ℝ)} {r K : ℝ}

omit [DecidableEq E] [T2Space G] in
theorem mass_le_mass {U : Weight E G} (h : ∀ x, W.val x ≤ U.val x) (hg : 0 ≤ g) :
    W.mass μ g ≤ U.mass μ g :=
  mean_mono μ (mul_le_mul_of_nonneg_right (show W.val ≤ U.val from h) hg)

/-- Transfer a weighted one-site estimate. Each fixed exterior may use its
own centering constant. No regularity or measurable selection of these
constants is needed. -/
theorem energy_le_sq_of_oneSite {e : E}
    (hsite : ∀ x, ∃ c : ℝ,
      (∫ t, W.val (Function.update x e t) * (f (Function.update x e t) - c) ^ 2 ∂μ e) ≤
      K * ∫ t, W.val (Function.update x e t) * g (Function.update x e t) ^ 2 ∂μ e) :
    W.energy μ {e} f ≤ K * W.sq μ g := by
  rw [energy, sq, sq, ← mean_resample μ {e}, ← mean_resample μ {e} (W.val * g ^ 2),
    ← smul_eq_mul K, ← map_smul]
  apply mean_mono μ
  intro x
  obtain ⟨c, hc⟩ := hsite x
  let u : C(E → G, ℝ) := ContinuousMap.const _ c
  have hu : Off {e} u := fun _ _ _ ↦ rfl
  have hpos : 0 ≤ resample μ {e} (W.val * (W.proj μ {e} f - u) ^ 2) := by
    refine (map_zero (resample μ {e})).symm.le.trans (resample_mono μ _ fun y ↦ ?_)
    exact mul_nonneg (W.pos y).le (_root_.sq_nonneg _)
  refine (le_add_of_nonneg_right (hpos x)).trans ?_
  refine le_trans (le_of_eq (congrArg (fun p : C(E → G, ℝ) ↦ p x)
    (W.resample_pythagoras μ f hu))) ?_
  change resample μ {e} (W.val * (f - u) ^ 2) x ≤ K * resample μ {e} (W.val * g ^ 2) x
  rw [resample_singleton, resample_singleton]
  exact hc

/-- The analogous transfer for entropy, with any positive comparison value
for each exterior. The hypothesis only needs to hold for the strictly
positive density `f + ε`. No measurable selection of the comparison is needed. -/
theorem entropyOf_le_sq_of_oneSite {e : E} (hf : 0 ≤ f)
    (hsite : ∀ ε : ℝ, 0 < ε → ∀ x, ∃ c : ℝ, 0 < c ∧
      (∫ t, W.val (Function.update x e t) * divergence (f (Function.update x e t) + ε) c ∂μ e)
        ≤ K * ∫ t, W.val (Function.update x e t) * g (Function.update x e t) ^ 2 ∂μ e) :
    W.entropyOf μ {e} f ≤ K * W.sq μ g := by
  suffices h : ∀ ε : ℝ, 0 < ε → W.entropyOf μ {e} (f + ε • 1) ≤ K * W.sq μ g by
    have hh := (isClosed_le (W.continuous_entropyOf_add μ {e} f)
      (continuous_const (y := K * W.sq μ g))).closure_subset_iff.mpr
      (show Set.Ioi 0 ⊆ {t | W.entropyOf μ {e} (f + t • 1) ≤ K * W.sq μ g}
        from fun t ht ↦ h t ht)
      (by simp [closure_Ioi] : (0 : ℝ) ∈ closure (Set.Ioi 0))
    simpa using hh
  intro ε hε
  let F : Weight E G := ⟨f + ε • 1,
    fun x ↦ by simpa using add_pos_of_nonneg_of_pos (show 0 ≤ f x from hf x) hε⟩
  let P := W.cond μ {e} F
  let u (X Y : Weight E G) := W.val * (X.val * (X.logVal - Y.logVal) - X.val + Y.val)
  rw [← W.entropy_eq_entropyOf μ {e} F]
  change mean μ (u F P) ≤ K * mean μ (W.val * g ^ 2)
  rw [← mean_resample μ {e}, ← mean_resample μ {e} (W.val * g ^ 2), ← smul_eq_mul K,
    ← map_smul]
  apply mean_mono μ
  intro x
  obtain ⟨c, hc, hs⟩ := hsite ε hε x
  let U : Weight E G := ⟨ContinuousMap.const _ c, fun _ ↦ hc⟩
  have hu : Off {e} U.val := fun _ _ _ ↦ rfl
  have hp : 0 ≤ resample μ {e} (u P U) := by
    refine (map_zero (resample μ {e})).symm.le.trans (resample_mono μ _ fun y ↦ ?_)
    exact mul_nonneg (W.pos y).le (divergence.nonneg (P.pos y) (U.pos y))
  have he : resample μ {e} (u F U) =
      resample μ {e} (u F P) + resample μ {e} (u P U) := by
    rw [show u F U = u F P + u P U +
        W.val * ((F.val - P.val) * (P.logVal - U.logVal)) by unfold u; ring,
      map_add, map_add, add_eq_left]
    exact W.resample_orthogonal μ F.val ((off_logVal (W.cond_off μ {e} F)).sub (off_logVal hu))
  refine (le_add_of_nonneg_right (hp x)).trans ?_
  change (resample μ {e} (u F P) + resample μ {e} (u P U)) x ≤
    K * resample μ {e} (W.val * g ^ 2) x
  rw [← he, resample_singleton, resample_singleton]
  change (∫ t, W.val (Function.update x e t) *
    divergence (f (Function.update x e t) + ε * 1) c ∂μ e) ≤
      K * ∫ t, W.val (Function.update x e t) * g (Function.update x e t) ^ 2 ∂μ e
  simpa only [mul_one] using hs

/-- A one-site variance estimate transfers at the local ratio. In `Cut {e} {e} r`
both comparison factors are independent of site `e`. -/
theorem Cut.energy_le_mass {e : E} (h : W.Cut {e} {e} r) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (hsite : ∀ x, referenceVariance (μ e) (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, g (Function.update x e t) ∂μ e) :
    W.energy μ {e} f ≤ r * W.mass μ g := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hu : Off {e} U.val := hL.mul hD
  refine (W.energy_le_mul μ (U := U) (fun x ↦ (hw x).2) _ _).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (U.mass_le_mass μ (U := W) (fun x ↦ (hw x).1) hg)) hr)
  change U.mass μ ((f - U.proj μ {e} f) ^ 2) ≤ U.mass μ g
  rw [U.proj_eq_resample μ hu, ← U.mass_resample μ hu, ← U.mass_resample μ hu g]
  apply U.mass_mono μ
  intro x
  change resample μ {e} ((f - resample μ {e} f) ^ 2) x ≤ resample μ {e} g x
  simp only [resample_singleton, pow_apply, sub_apply, Function.update_idem]
  exact hsite x

/-- A one-site entropy estimate transfers at the same local ratio, including if the
test density vanishes on some configurations. -/
theorem Cut.entropyOf_le_mass {e : E} (h : W.Cut {e} {e} r) (hr : 0 ≤ r)
    (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hsite : ∀ x, referenceEntropy (μ e) (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, g (Function.update x e t) ∂μ e) :
    W.entropyOf μ {e} f ≤ r * W.mass μ g := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let U : Weight E G := ⟨L.val * D.val, fun x ↦ mul_pos (L.pos x) (D.pos x)⟩
  have hu : Off {e} U.val := hL.mul hD
  refine (W.entropyOf_le_mul μ (U := U) (fun x ↦ (hw x).2) _ hf).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (U.mass_le_mass μ (U := W) (fun x ↦ (hw x).1) hg)) hr)
  rw [entropyOf, U.proj_eq_resample μ hu, ← U.mass_resample μ hu (xlogx f),
    ← U.mass_resample μ hu g, ← map_sub]
  apply U.mass_mono μ
  intro x
  change resample μ {e} (xlogx f) x - xlogx (resample μ {e} f) x ≤ resample μ {e} g x
  simp only [resample_singleton, xlogx, ContinuousMap.coe_mk]
  exact hsite x

variable {μ} {q : E → C(E → G, ℝ)}

/-- Transfer a family of one-site Poincaré inequalities. -/
theorem Poincare.of_singleSite (h : W.Poincare μ A K) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hc : ∀ e ∈ A, W.Cut {e} {e} r) (hq : ∀ e ∈ A, 0 ≤ q e)
    (hsite : ∀ e ∈ A, ∀ x, referenceVariance (μ e) (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, q e (Function.update x e t) ∂μ e) :
    W.energy μ A f ≤ K * r * ∑ e ∈ A, W.mass μ (q e) := by
  rw [mul_assoc, mul_sum]
  exact (h f).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e he ↦
    (hc e he).energy_le_mass μ hr (hq e he) (hsite e he)) hK)

/-- Transfer a family of one-site entropy inequalities. In particular, put
`f = u²` and `q e = 2 c |∇ₑ u|²` for one-site log-Sobolev constant `c`. -/
theorem Tensorizes.of_singleSite (h : W.Tensorizes μ A K) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hc : ∀ e ∈ A, W.Cut {e} {e} r) (hf : 0 ≤ f) (hq : ∀ e ∈ A, 0 ≤ q e)
    (hsite : ∀ e ∈ A, ∀ x, referenceEntropy (μ e) (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, q e (Function.update x e t) ∂μ e) :
    W.entropyOf μ A f ≤ K * r * ∑ e ∈ A, W.mass μ (q e) := by
  rw [mul_assoc, mul_sum]
  exact (h.entropyOf_le hf).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e he ↦
    (hc e he).entropyOf_le_mass μ hr hf (hq e he) (hsite e he)) hK)

end Weight
end LGT.HeatBath
