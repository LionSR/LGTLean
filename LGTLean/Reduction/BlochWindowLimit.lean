/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.MomentumSum
import LGTLean.Reduction.LatticeEnergyLimit
import LGTLean.Reduction.BlochEdgeMeasure

/-!
# Shrinking energy windows on growing tori

Rescale a momentum by `1/r` and an energy above the finite-volume
mass by `1/r²`. Convergence of the lowest rescaled energy and
a uniform quadratic lower bound give the limiting sum of any
bounded test function vanishing above a fixed threshold and
continuous at almost every limiting energy. The higher levels
are allowed to cross each other.
-/

open Filter MeasureTheory Real Set Topology

noncomputable section

namespace LGT

variable {D n : ℕ} {P : ℕ → ℕ} [∀ i, NeZero (P i)] {r m : ℕ → ℝ}
    {A : ∀ i, (Fin D → Fin (P i)) → Fin n → ℝ} {a : Fin n → ℝ}
    {j : Fin n} {c : ℝ} {Q : (Fin D → ℝ) → ℝ}

/-- **Local density of levels at a quadratic minimum.** The
rescaled momentum mesh tends to zero. A test function may
have discontinuities on a set with null inverse image under
the limiting quadratic energy `Q`. -/
theorem tendsto_sum_blochWindow (hP : Tendsto P atTop atTop)
    (hr : Tendsto r atTop (𝓝[>] 0)) (hrP : Tendsto (fun i ↦ P i * r i) atTop atTop)
    (hm : Tendsto m atTop (𝓝 (a j))) (hj : ∀ k, k ≠ j → a j < a k)
    (hc : 0 < c) (hl : ∀ i p k, c * ‖centeredMomentum p‖ ^ 2 ≤ A i p k - m i)
    (hA : ∀ p : ∀ i, Fin D → Fin (P i),
      Tendsto (fun i ↦ centeredMomentum (p i)) atTop (𝓝 0) →
      ∀ k, Tendsto (fun i ↦ A i (p i) k) atTop (𝓝 (a k)))
    (hQ : ∀ (v : Fin D → ℝ) (p : ∀ i, Fin D → Fin (P i)),
      Tendsto (fun i ↦ (r i)⁻¹ • centeredMomentum (p i)) atTop (𝓝 v) →
      Tendsto (fun i ↦ (A i (p i) j - m i) / r i ^ 2) atTop (𝓝 (Q v)))
    {f : ℝ → ℝ} {B C : ℝ} (hf : ∀ x, B < x → f x = 0) (hb : ∀ x, ‖f x‖ ≤ C)
    (ht : ∀ᵐ v ∂volume, ContinuousAt f (Q v)) :
    Integrable (fun v ↦ f (Q v)) volume ∧
    Tendsto (fun i ↦ (2 * π / (P i * r i)) ^ D *
      ∑ p, ∑ k, f ((A i p k - m i) / r i ^ 2)) atTop (𝓝 (∫ v, f (Q v))) := by
  obtain ⟨hr₀, hr'⟩ := tendsto_nhdsWithin_iff.mp hr
  refine tendsto_sum_centeredMomentum hP hr hrP (B := √(B / c)) (C := n * C) ?_ ?_ ?_
  · intro i p
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hb _).trans_eq ?_)
    simp
  · filter_upwards [hr'] with i hi
    change 0 < r i at hi
    intro p hp
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hu := le_of_not_gt (fun h ↦ hk (hf _ h))
    have h₁ := (hl i p k).trans ((div_le_iff₀ (sq_pos_of_pos hi)).mp hu)
    rw [mul_comm (r i), ← div_le_iff₀ hi]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hi) hc]
    rwa [mul_comm _ c]
  · filter_upwards [ht] with v hv
    intro p hp
    have he : Tendsto (fun i ↦ centeredMomentum (p i)) atTop (𝓝 0) := by
      have hh := hr₀.smul hp
      rw [zero_smul] at hh
      refine hh.congr' ?_
      filter_upwards [hr'] with i hi
      exact smul_inv_smul₀ (ne_of_gt hi) _
    exact tendsto_sum_at_index hr hm hj (G := fun i ↦ A i (p i))
      (hA p he) (hQ v p hp) (tendsto_const_nhds.congr'
        ((eventually_gt_atTop B).mono fun x hx ↦ (hf x hx).symm)) hv

/-- Local convergence of weighted energy lists near the lower
edge. The limiting momentum space is all of `ℝ^D` and may
have infinite total weight. Each allowed test is required to
be integrable against the limiting measure. -/
def IsLocalEnergyLimit {m : ℕ → ℕ} (w : ℕ → ℝ) (T : ∀ i, Fin (m i) → ℝ)
    (Q : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄ ⦃B C : ℝ⦄, (∀ x, B < x → f x = 0) → (∀ x, ‖f x‖ ≤ C) →
    (∀ᵐ v ∂volume, ContinuousAt f (Q v)) →
    Integrable (fun v ↦ f (Q v)) volume ∧
    Tendsto (fun i ↦ w i * ∑ k, f (T i k)) atTop (𝓝 (∫ v, f (Q v)))

/-- A sharp sublevel count follows whenever the limiting level
set has zero volume. -/
theorem IsLocalEnergyLimit.count {d : ℕ → ℕ} {w : ℕ → ℝ} {T : ∀ i, Fin (d i) → ℝ}
    (h : IsLocalEnergyLimit w T Q) (hQ : Measurable Q) {z : ℝ} (hz : ∀ᵐ v ∂volume, Q v ≠ z) :
    Tendsto (fun i ↦ w i * {k | T i k ≤ z}.ncard) atTop (𝓝 (volume.real {v | Q v ≤ z})) := by
  classical
  let f := (Iic z).indicator (1 : ℝ → ℝ)
  have hc : ∀ᵐ v ∂volume, ContinuousAt f (Q v) := by
    filter_upwards [hz] with v hv
    rcases lt_or_gt_of_ne hv with hv | hv
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) _).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hv] with y hy
      exact indicator_of_mem (show y ∈ Iic z from le_of_lt hy) _
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) _).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hv] with y hy
      exact indicator_of_notMem (show y ∉ Iic z from not_le_of_gt hy) _
  have ht := (h (B := z) (C := 1) (fun x hx ↦ indicator_of_notMem (not_le_of_gt hx) _)
    (fun x ↦ by by_cases hx : x ≤ z <;> simp [hx]) hc).2
  have he : (fun v ↦ f (Q v)) = {v | Q v ≤ z}.indicator (1 : (Fin D → ℝ) → ℝ) := by
    ext v
    simp [f, Set.indicator]
  rw [he, integral_indicator_one (measurableSet_le hQ measurable_const)] at ht
  refine ht.congr fun i ↦ ?_
  rw [← Set.fintypeCard_eq_ncard]
  simp [Set.indicator, Finset.sum_boole, Fintype.card_subtype]

section Minimum

variable {X : Type*} [Fintype X] [DecidableEq X]
    {M : (Fin D → ℂ) → Matrix X X ℂ} {E : (Fin D → ℝ) → ℝ}
    {F : (Fin D → ℝ) → Fin (Fintype.card X) → ℝ}
    {G : ℕ → (Fin D → ℝ) → Fin (Fintype.card X) → ℝ}
    {c₁ c₂ : ℝ} {d : ℕ → ℕ} {Y : ∀ i, Fin (d i) → ℝ} {q : Fin (Fintype.card X)}

private theorem HasQuadraticMinimum.lt_at_rest (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hq : ∀ k, F k q = E k) : ∀ k, k ≠ q → F 0 q < F 0 k := by
  obtain ⟨j, _, ε, hε, hsep⟩ := h.exists_bottom_level hF
  have heq : q = j := hsep 0 q ((hq 0).le.trans (le_add_of_nonneg_right hε.le))
  subst j
  have hj (k) (hk : k ≠ q) : F 0 q < F 0 k :=
    lt_of_not_ge fun h' ↦ hk (hsep 0 k ((h'.trans_eq (hq 0)).trans
      (le_add_of_nonneg_right hε.le)))
  exact hj

/-- **Local limit of the complete lists at a quadratic minimum.**
The weight is the volume of one rescaled momentum cell. The
centering uses the finite-volume energy at rest. -/
theorem HasQuadraticMinimum.isLocalEnergyLimit (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hq : ∀ k, F k q = E k)
    (hP : Tendsto P atTop atTop)
    (hs : ∀ i (f : ℝ → ℝ), ∑ j, f (Y i j) =
      ∑ p : Fin D → Fin (P i), ∑ k, f (G i (centeredMomentum p) k))
    (hl : ∀ i (z : Fin D → ℝ), IsTorusMomentum (P i) (fun μ ↦ z μ) →
      ∀ k, G i 0 q + c₁ * momentumWeight z ≤ G i z k)
    (hG : ∀ z : ℕ → Fin D → ℝ, (∀ i, IsTorusMomentum (P i) (fun μ ↦ z i μ)) →
      Tendsto z atTop (𝓝 0) → ∀ k, Tendsto (fun i ↦ G i (z i) k) atTop (𝓝 (F 0 k)))
    (hr : Tendsto r atTop (𝓝[>] 0)) (hrP : Tendsto (fun i ↦ P i * r i) atTop atTop)
    (he : ∀ (u : ℕ → Fin D → ℝ) (v : Fin D → ℝ), Tendsto u atTop (𝓝 v) →
      (∀ i, IsTorusMomentum (P i) (fun μ ↦ ((r i • u i) μ : ℂ))) →
      Tendsto (fun i ↦ (G i (r i • u i) q - G i 0 q) / r i ^ 2)
        atTop (𝓝 (deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2))) :
    IsLocalEnergyLimit (fun i ↦ (2 * π / (P i * r i)) ^ D)
      (fun i j ↦ (Y i j - G i 0 q) / r i ^ 2)
      (fun v ↦ deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2) := by
  have hj := h.lt_at_rest hF hq
  have hm := hG (fun _ ↦ 0) (fun _ ↦ ⟨1, fun _ ↦ by simp⟩) tendsto_const_nhds q
  have hc := h.lower_pos
  intro f B C hf hb ht
  have hsum (i) := hs i (fun x ↦ f ((x - G i 0 q) / r i ^ 2))
  simp_rw [hsum]
  refine tendsto_sum_blochWindow hP hr hrP hm hj
    (c := c₁ * (2 / π ^ 2)) (by positivity)
    (A := fun i p ↦ G i (centeredMomentum p)) ?_ ?_ ?_ hf hb ht
  · intro i p k
    rw [mul_assoc]
    have hb' := norm_sq_le_momentumWeight (centeredMomentum_mem p)
    exact (mul_le_mul_of_nonneg_left hb' hc.le).trans
      (le_sub_iff_add_le'.mpr (hl i _ (isTorusMomentum_centeredMomentum p) k))
  · intro p hp
    exact hG _ (fun i ↦ isTorusMomentum_centeredMomentum (p i)) hp
  · intro v p hp
    have hu (i) : IsTorusMomentum (P i)
        (fun μ ↦ ((r i • ((r i)⁻¹ • centeredMomentum (p i))) μ : ℂ)) := by
      by_cases hi : r i = 0
      · exact ⟨1, fun _ ↦ by simp [hi]⟩
      rw [smul_inv_smul₀ hi]
      exact isTorusMomentum_centeredMomentum _
    refine (he _ v hp hu).congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hr).2] with i hi
    rw [smul_inv_smul₀ (ne_of_gt hi)]

/-- **Resolution of the discrete shells at a quadratic minimum.**
The unit of energy is now the square of the spacing between successive
momenta. Each integer wave number gives one limiting level. -/
theorem HasQuadraticMinimum.isLatticeEnergyLimit (h : HasQuadraticMinimum M E c₁ c₂)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hq : ∀ k, F k q = E k)
    (hP : Tendsto P atTop atTop)
    (hs : ∀ i (f : ℝ → ℝ), ∑ j, f (Y i j) =
      ∑ p : Fin D → Fin (P i), ∑ k, f (G i (centeredMomentum p) k))
    (hl : ∀ i (z : Fin D → ℝ), IsTorusMomentum (P i) (fun μ ↦ z μ) →
      ∀ k, G i 0 q + c₁ * momentumWeight z ≤ G i z k)
    (hG : ∀ z : ℕ → Fin D → ℝ, (∀ i, IsTorusMomentum (P i) (fun μ ↦ z i μ)) →
      Tendsto z atTop (𝓝 0) → ∀ k, Tendsto (fun i ↦ G i (z i) k) atTop (𝓝 (F 0 k)))
    (he : ∀ (u : ℕ → Fin D → ℝ) (v : Fin D → ℝ), Tendsto u atTop (𝓝 v) →
      (∀ i, IsTorusMomentum (P i) (fun μ ↦ (((2 * π / P i) • u i) μ : ℂ))) →
      Tendsto (fun i ↦ (G i ((2 * π / P i) • u i) q - G i 0 q) / (2 * π / P i) ^ 2)
        atTop (𝓝 (deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2))) :
    IsLatticeEnergyLimit (fun i j ↦ (Y i j - G i 0 q) / (2 * π / P i) ^ 2)
      (fun z : Fin D → ℤ ↦ deriv (deriv (fun s : ℝ ↦ E (s • fun μ ↦ (z μ : ℝ)))) 0 / 2) := by
  classical
  let r (i : ℕ) := 2 * π / P i
  have hr : Tendsto r atTop (𝓝[>] 0) := tendsto_momentum_spacing hP
  have hm := hG (fun _ ↦ 0) (fun _ ↦ ⟨1, fun _ ↦ by simp⟩) tendsto_const_nhds q
  have hc := h.lower_pos
  refine isLatticeEnergyLimit_of_grid (G := fun i z k ↦ (G i z k - G i 0 q) / r i ^ 2)
    hP (show 0 < c₁ * (2 / π ^ 2) by positivity) (fun i f ↦
      hs i (fun x ↦ f ((x - G i 0 q) / r i ^ 2))) ?_ ?_
  · intro i p k
    have hr' : 0 < r i := div_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))
    have hb := norm_sq_le_momentumWeight (centeredMomentum_mem p)
    have h₁ := (mul_le_mul_of_nonneg_left hb hc.le).trans
      (le_sub_iff_add_le'.mpr (hl i _ (isTorusMomentum_centeredMomentum p) k))
    rw [centeredMomentum_eq_smul p, norm_smul, norm_intCast_eq_intNorm,
      Real.norm_eq_abs, abs_of_pos hr'] at h₁
    rw [← centeredMomentum_eq_smul p] at h₁
    apply (le_div_iff₀ (sq_pos_of_pos hr')).mpr
    refine le_trans ?_ h₁
    exact le_of_eq (by ring)
  · intro z f hf hcont
    let v := fun μ ↦ (z μ : ℝ)
    let u := fun i ↦ if IsTorusMomentum (P i) (fun μ ↦ ((r i • v) μ : ℂ)) then v else 0
    have hu : ∀ᶠ i in atTop, u i = v :=
      (eventually_isTorusMomentum_smul hP z).mono fun _ hi ↦ ite_eq_left hi
    have ht : Tendsto u atTop (𝓝 v) := tendsto_const_nhds.congr' (hu.mono fun _ hi ↦ hi.symm)
    have htor (i) : IsTorusMomentum (P i) (fun μ ↦ ((r i • u i) μ : ℂ)) := by
      unfold u
      split_ifs with h'
      · exact h'
      · exact ⟨1, by simp⟩
    have hz : Tendsto (fun i ↦ r i • u i) atTop (𝓝 0) := by
      simpa only [zero_smul] using (tendsto_nhdsWithin_iff.mp hr).1.smul ht
    refine (tendsto_sum_at_index hr hm (h.lt_at_rest hF hq) (G := fun i ↦ G i (r i • u i))
      (hG _ htor hz) (he u v ht htor) hf hcont).congr' ?_
    filter_upwards [hu] with i hi
    rw [hi]

/-- **Count up to one rescaled energy unit.** The limiting
threshold has null preimage by homogeneity, so inclusion of
the endpoint causes no difficulty. -/
theorem HasQuadraticMinimum.tendsto_count_of_local (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (hE : Measurable E)
    {w : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0))
    (hT : IsLocalEnergyLimit w (fun i j ↦ (Y i j - m i) / r i ^ 2)
      (fun v ↦ deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2)) :
    Tendsto (fun i ↦ w i * {j | Y i j ≤ m i + r i ^ 2}.ncard)
      atTop (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨hQ, h₁⟩ := measurable_ray_limit volume hE (h.tendsto_sub_div_sq hM)
  refine (hT.count hQ h₁).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hr).2] with i hi
  change 0 < r i at hi
  simp only [div_le_iff₀ (sq_pos_of_pos hi), one_mul, sub_le_iff_le_add']

end Minimum

end LGT
