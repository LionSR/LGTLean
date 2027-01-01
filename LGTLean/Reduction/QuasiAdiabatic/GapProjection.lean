/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.NoncommRing

/-!
# The spectral projection below a gap and its derivative

Let `E` be the least point of the spectrum of a self-adjoint element `H` of a C⋆-algebra, with every
other point of the spectrum at least `E + Δ` (`ManyBody.HasGapAbove`). Then the spectral projection
`P` of `E` is `1 - (H - E)⁻¹ (H - E)` with the reduced resolvent `(H - E)⁻¹ (1 - P)`, of norm at
most `1/Δ`. Nothing is assumed of the rank of `P`.

* `ManyBody.HasGapAbove.norm_gapProjection_sub_add_le` — first-order perturbation theory of `P`,
  with the explicit remainder `16 ‖D‖² / Δ²`.
* `ManyBody.HasGapAbove.hasDerivWithinAt_gapProjection` — the derivative of the projection of a
  differentiable family with a gap. The point `E(s)` need not be assumed to be continuous.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {H H' : 𝒜} {E E' Δ : ℝ}

/-- **A gap `Δ` above the least point `E` of the spectrum** of a self-adjoint element `H`: `E`
belongs to the spectrum and every other point of the spectrum is at least `E + Δ`. The spectral
projection of `E` may have any rank. For a Hermitian matrix this is `ManyBody.IsGapped`
(`ManyBody.IsGapped.hasGapAbove`). -/
structure HasGapAbove (H : 𝒜) (E Δ : ℝ) : Prop where
  /-- `H` is self-adjoint -/
  isSelfAdjoint : IsSelfAdjoint H
  /-- the gap is positive -/
  pos : 0 < Δ
  /-- `E` belongs to the spectrum -/
  mem_spectrum : E ∈ spectrum ℝ H
  /-- the other points of the spectrum are at least `E + Δ` -/
  eq_or_le : ∀ x ∈ spectrum ℝ H, x = E ∨ E + Δ ≤ x

/-- **The reduced resolvent** `(H - E)⁻¹ (1 - P)`: the function `1/(x - E)` of `H`, continued by
zero to `x = E`. -/
def reducedResolvent (H : 𝒜) (E : ℝ) : 𝒜 :=
  cfc (fun x : ℝ ↦ (x - E)⁻¹) H

/-- **The spectral projection** `P = 1 - (H - E)⁻¹ (H - E)` of `H` at the isolated point `E`. -/
def gapProjection (H : 𝒜) (E : ℝ) : 𝒜 :=
  1 - reducedResolvent H E * (H - (E : ℂ) • 1)

theorem cfc_sub_smul_one (hH : IsSelfAdjoint H) (E : ℝ) :
    cfc (fun x : ℝ ↦ x - E) H = H - (E : ℂ) • 1 := by
  rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ E) H, cfc_id' ℝ H, cfc_const E H,
    Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

theorem isSelfAdjoint_sub_smul_one (hH : IsSelfAdjoint H) (E : ℝ) :
    IsSelfAdjoint (H - (E : ℂ) • 1) := by
  rw [IsSelfAdjoint, star_sub, hH.star_eq, star_smul, star_one, Complex.star_def,
    Complex.conj_ofReal]

theorem isSelfAdjoint_reducedResolvent (H : 𝒜) (E : ℝ) : IsSelfAdjoint (reducedResolvent H E) :=
  cfc_predicate _ _

namespace HasGapAbove

variable (h : HasGapAbove H E Δ) (h' : HasGapAbove H' E' Δ)

include h

theorem continuousOn_inv : ContinuousOn (fun x : ℝ ↦ (x - E)⁻¹) (spectrum ℝ H) := by
  have hΔ := h.pos
  have h1 : Continuous fun x : ℝ ↦ (x - E) / (max (x - E) Δ) ^ 2 := by
    refine (by fun_prop : Continuous fun x : ℝ ↦ x - E).div (by fun_prop) fun x ↦ ?_
    have : 0 < max (x - E) Δ := lt_max_of_lt_right hΔ
    positivity
  refine h1.continuousOn.congr fun x hx ↦ ?_
  rcases h.eq_or_le x hx with rfl | h2
  · simp
  · have h3 : 0 < x - E := by linarith
    change (x - E)⁻¹ = (x - E) / (max (x - E) Δ) ^ 2
    rw [max_eq_left (by linarith)]
    field_simp

theorem commute_reducedResolvent : Commute (H - (E : ℂ) • 1) (reducedResolvent H E) := by
  rw [← cfc_sub_smul_one h.isSelfAdjoint]
  exact cfc_commute_cfc _ _ H

theorem mul_reducedResolvent_mul :
    (H - (E : ℂ) • 1) * reducedResolvent H E * (H - (E : ℂ) • 1) = H - (E : ℂ) • 1 := by
  have h1 := h.continuousOn_inv
  rw [← cfc_sub_smul_one h.isSelfAdjoint, reducedResolvent, ← cfc_mul _ _ H, ← cfc_mul _ _ H]
  exact cfc_congr fun x _ ↦ mul_inv_mul_cancel (x - E)

theorem reducedResolvent_mul_mul :
    reducedResolvent H E * (H - (E : ℂ) • 1) * reducedResolvent H E = reducedResolvent H E := by
  have h1 := h.continuousOn_inv
  rw [← cfc_sub_smul_one h.isSelfAdjoint, reducedResolvent, ← cfc_mul _ _ H, ← cfc_mul _ _ H]
  exact cfc_congr fun x _ ↦ by simpa using mul_inv_mul_cancel (x - E)⁻¹

theorem norm_reducedResolvent_le : ‖reducedResolvent H E‖ ≤ 1 / Δ := by
  have hΔ := h.pos
  refine norm_cfc_le (by positivity) fun x hx ↦ ?_
  rcases h.eq_or_le x hx with rfl | h2
  · simpa using hΔ.le
  · rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), one_div]
    exact inv_anti₀ hΔ (by linarith)

/-- `(H - E) P = 0`. -/
theorem sub_mul_gapProjection : (H - (E : ℂ) • 1) * gapProjection H E = 0 := by
  rw [gapProjection, mul_sub, mul_one, ← mul_assoc, h.mul_reducedResolvent_mul, sub_self]

/-- `H P = E P`. -/
theorem mul_gapProjection : H * gapProjection H E = (E : ℂ) • gapProjection H E := by
  have h1 := h.sub_mul_gapProjection
  rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h1

theorem reducedResolvent_mul_gapProjection :
    reducedResolvent H E * gapProjection H E = 0 := by
  rw [gapProjection, mul_sub, mul_one, ← h.commute_reducedResolvent.eq, ← mul_assoc,
    h.reducedResolvent_mul_mul, sub_self]

theorem isStarProjection_gapProjection : IsStarProjection (gapProjection H E) where
  isIdempotentElem := by
    rw [IsIdempotentElem]
    nth_rw 1 [gapProjection]
    rw [sub_mul, one_mul, mul_assoc, h.sub_mul_gapProjection, mul_zero, sub_zero]
  isSelfAdjoint := by
    refine (IsSelfAdjoint.one 𝒜).sub ?_
    rw [IsSelfAdjoint, star_mul, (isSelfAdjoint_sub_smul_one h.isSelfAdjoint E).star_eq,
      (isSelfAdjoint_reducedResolvent H E).star_eq, h.commute_reducedResolvent.eq]

theorem gapProjection_mul_reducedResolvent :
    gapProjection H E * reducedResolvent H E = 0 := by
  have h1 := congrArg star h.reducedResolvent_mul_gapProjection
  rwa [star_mul, star_zero, h.isStarProjection_gapProjection.isSelfAdjoint.star_eq,
    (isSelfAdjoint_reducedResolvent H E).star_eq] at h1

theorem gapProjection_mul : gapProjection H E * H = (E : ℂ) • gapProjection H E := by
  have h1 := congrArg star h.mul_gapProjection
  rwa [star_mul, star_smul, h.isStarProjection_gapProjection.isSelfAdjoint.star_eq,
    h.isSelfAdjoint.star_eq, Complex.star_def, Complex.conj_ofReal] at h1

/-! ### Two elements with a gap -/

include h' in
/-- The least points of the two spectra differ by at most the norm of the difference. -/
theorem abs_sub_le : |E' - E| ≤ ‖H' - H‖ := by
  let _ : PartialOrder 𝒜 := CStarAlgebra.spectralOrder 𝒜
  let _ : StarOrderedRing 𝒜 := CStarAlgebra.spectralOrderedRing 𝒜
  have key : ∀ {H H' : 𝒜} {E E' : ℝ}, HasGapAbove H E Δ → HasGapAbove H' E' Δ →
      E - ‖H' - H‖ ≤ E' := by
    intro H H' E E' h h'
    have h1 : algebraMap ℝ 𝒜 E ≤ H := by
      rw [algebraMap_le_iff_le_spectrum (a := H) h.isSelfAdjoint]
      intro x hx
      rcases h.eq_or_le x hx with rfl | h2
      · exact le_rfl
      · linarith [h.pos]
    have h2 := (h'.isSelfAdjoint.sub h.isSelfAdjoint).neg_algebraMap_norm_le_self
    have h3 : algebraMap ℝ 𝒜 (E - ‖H' - H‖) ≤ H' := by
      have h4 := add_le_add h1 h2
      rwa [add_sub_cancel, ← sub_eq_add_neg, ← map_sub] at h4
    exact (algebraMap_le_iff_le_spectrum (a := H') h'.isSelfAdjoint).1 h3 E' h'.mem_spectrum
  have h1 := key h h'
  have h2 := key h' h
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

omit h in
include h' in
/-- The part of the projection of `H'` outside the projection of `H`, to all orders. -/
theorem one_sub_mul_gapProjection : (1 - gapProjection H E) * gapProjection H' E' =
    -(reducedResolvent H E * (H' - H - ((E' - E : ℝ) : ℂ) • 1) * gapProjection H' E') := by
  have h1 : H - (E : ℂ) • (1 : 𝒜) = (H' - (E' : ℂ) • 1) - (H' - H - ((E' - E : ℝ) : ℂ) • 1) := by
    push_cast
    rw [sub_smul]
    abel
  rw [gapProjection, sub_sub_cancel, h1, mul_sub, sub_mul, mul_assoc, h'.sub_mul_gapProjection,
    mul_zero, zero_sub]

include h' in
theorem norm_one_sub_mul_gapProjection_le :
    ‖(1 - gapProjection H E) * gapProjection H' E'‖ ≤ 2 * ‖H' - H‖ / Δ := by
  have hΔ := h.pos
  have h1 : ‖H' - H - ((E' - E : ℝ) : ℂ) • (1 : 𝒜)‖ ≤ 2 * ‖H' - H‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h2 := h.abs_sub_le h'
    have h3 : ‖((E' - E : ℝ) : ℂ) • (1 : 𝒜)‖ ≤ |E' - E| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.norm_le _ (.one 𝒜))
    linarith
  rw [one_sub_mul_gapProjection (H := H) (E := E) h', norm_neg]
  calc _ ≤ 1 / Δ * (2 * ‖H' - H‖) * 1 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
          h.norm_reducedResolvent_le h1 (norm_nonneg _) (by positivity)))
          (IsStarProjection.norm_le _ h'.isStarProjection_gapProjection) (norm_nonneg _)
          (by positivity))
    _ = _ := by ring

include h' in
/-- **The spectral projection to first order**, with an explicit remainder: for `D = H' - H`,
`‖P' - P + R D P + P D R‖ ≤ 16 ‖D‖² / Δ²`. -/
theorem norm_gapProjection_sub_add_le :
    ‖gapProjection H' E' - gapProjection H E + (reducedResolvent H E * (H' - H) *
        gapProjection H E + gapProjection H E * (H' - H) * reducedResolvent H E)‖ ≤
      16 / Δ ^ 2 * ‖H' - H‖ ^ 2 := by
  have hPs := h.isStarProjection_gapProjection
  have hPs' := h'.isStarProjection_gapProjection
  have hΔ := h.pos
  have hA := h.norm_one_sub_mul_gapProjection_le h'
  have hC := h'.norm_one_sub_mul_gapProjection_le h
  have hAe := one_sub_mul_gapProjection (H := H) (E := E) h'
  have hRP := h.reducedResolvent_mul_gapProjection
  have hRn := h.norm_reducedResolvent_le
  have hEe := h.abs_sub_le h'
  have hRs := isSelfAdjoint_reducedResolvent H E
  have hDs := h'.isSelfAdjoint.sub h.isSelfAdjoint
  rw [norm_sub_rev] at hC
  set P := gapProjection H E
  set P' := gapProjection H' E'
  set R := reducedResolvent H E
  set D := H' - H
  set e : ℂ := ((E' - E : ℝ) : ℂ) with he
  set A := (1 - P) * P' with hAd
  set C := (1 - P') * P with hCd
  set a := 2 * ‖D‖ / Δ with ha
  have ha0 : 0 ≤ a := by positivity
  have h1 : P * P = P := hPs.isIdempotentElem
  have h1' : P' * P' = P' := hPs'.isIdempotentElem
  have h2 : star P = P := hPs.isSelfAdjoint
  have h2' : star P' = P' := hPs'.isSelfAdjoint
  -- the error of the first order
  have hX : A * P + R * D * P = R * (D - e • 1) * C := by
    have h3 : P' * P = P - C := by rw [hCd, sub_mul, one_mul, sub_sub_cancel]
    rw [hAe, neg_mul, mul_assoc _ P' P, h3, mul_sub (R * (D - e • 1)) P C, mul_sub R D,
      sub_mul (R * D) _ P, mul_smul_comm, mul_one, smul_mul_assoc, hRP, smul_zero, sub_zero]
    abel
  have hXn : ‖A * P + R * D * P‖ ≤ a * a := by
    have h4 : ‖D - e • (1 : 𝒜)‖ ≤ 2 * ‖D‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖e • (1 : 𝒜)‖ ≤ |E' - E| := by
        rw [norm_smul, he, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.norm_le _ (.one 𝒜))
      linarith
    rw [hX]
    calc _ ≤ 1 / Δ * (2 * ‖D‖) * a := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hRn h4 (norm_nonneg _) (by positivity))) hC (norm_nonneg _) (by positivity))
      _ = a * a := by rw [ha]; ring
  have key : P' - P + (R * D * P + P * D * R) =
      (A * P + R * D * P) + star (A * P + R * D * P) + A * star A - star C * C := by
    have h5 : star (A * P + R * D * P) = P * P' * (1 - P) + P * D * R := by
      simp only [hAd, star_add, star_mul, star_sub, star_one, h2, h2', hRs.star_eq, hDs.star_eq,
        mul_assoc]
    have h6 : A * star A = P' - P' * P - P * P' + P * P' * P := by
      simp only [hAd, star_mul, star_sub, star_one, h2, h2']
      calc _ = (1 - P) * (P' * P') * (1 - P) := by simp only [mul_assoc]
        _ = _ := by rw [h1']; noncomm_ring
    have h7 : star C * C = P - P * P' * P := by
      simp only [hCd, star_mul, star_sub, star_one, h2, h2']
      calc _ = P * P - 2 • (P * P' * P) + P * (P' * P') * P := by noncomm_ring
        _ = _ := by rw [h1', h1]; abel
    rw [h5, h6, h7, hAd]
    noncomm_ring
  rw [key]
  have h8 : ‖A * star A‖ ≤ a * a := (norm_mul_le _ _).trans
    (mul_le_mul hA (by rwa [norm_star]) (norm_nonneg _) ha0)
  have h9 : ‖star C * C‖ ≤ a * a := (norm_mul_le _ _).trans
    (mul_le_mul (by rwa [norm_star]) hC (norm_nonneg _) ha0)
  have h10 : ‖star (A * P + R * D * P)‖ ≤ a * a := by rwa [norm_star]
  calc _ ≤ a * a + a * a + a * a + a * a := (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hXn h10)) h8)) h9)
    _ = _ := by rw [ha]; ring

include h' in
theorem norm_gapProjection_sub_le :
    ‖gapProjection H' E' - gapProjection H E‖ ≤ 4 / Δ * ‖H' - H‖ := by
  have hA := h.norm_one_sub_mul_gapProjection_le h'
  have hC := h'.norm_one_sub_mul_gapProjection_le h
  rw [norm_sub_rev, ← norm_star] at hC
  have h1 : gapProjection H' E' - gapProjection H E =
      (1 - gapProjection H E) * gapProjection H' E' -
        star ((1 - gapProjection H' E') * gapProjection H E) := by
    rw [star_mul, star_sub, star_one, h.isStarProjection_gapProjection.isSelfAdjoint.star_eq,
      h'.isStarProjection_gapProjection.isSelfAdjoint.star_eq]
    noncomm_ring
  rw [h1]
  exact (norm_sub_le _ _).trans ((add_le_add hA hC).trans (le_of_eq (by ring)))

include h' in
theorem norm_reducedResolvent_sub_le : ‖reducedResolvent H' E' - reducedResolvent H E‖ ≤
    ((1 / Δ + 1) ^ 2 * (2 + 4 / Δ) + 4 / Δ) * ‖H' - H‖ := by
  have hΔ := h.pos
  have h1 := h.norm_gapProjection_sub_le h'
  have h2 := h.abs_sub_le h'
  have h3 : ∀ {H : 𝒜} {E : ℝ}, HasGapAbove H E Δ → ‖reducedResolvent H E + gapProjection H E‖ ≤
      1 / Δ + 1 := fun h ↦ (norm_add_le _ _).trans (add_le_add h.norm_reducedResolvent_le
        (IsStarProjection.norm_le _ h.isStarProjection_gapProjection))
  have h4 : (reducedResolvent H' E' + gapProjection H' E') *
      (H' - (E' : ℂ) • 1 + gapProjection H' E') = 1 := by
    have h5 : reducedResolvent H' E' * (H' - (E' : ℂ) • 1) = 1 - gapProjection H' E' := by
      rw [gapProjection, sub_sub_cancel]
    have h6 := h'.gapProjection_mul
    rw [add_mul, mul_add, mul_add, h5, h'.reducedResolvent_mul_gapProjection, mul_sub, h6,
      h'.isStarProjection_gapProjection.isIdempotentElem, mul_smul_comm, mul_one]
    abel
  have h4' : (H - (E : ℂ) • 1 + gapProjection H E) *
      (reducedResolvent H E + gapProjection H E) = 1 := by
    have h5 : (H - (E : ℂ) • 1) * reducedResolvent H E = 1 - gapProjection H E := by
      rw [h.commute_reducedResolvent.eq, gapProjection, sub_sub_cancel]
    rw [add_mul, mul_add, mul_add, h5, h.sub_mul_gapProjection,
      h.gapProjection_mul_reducedResolvent, h.isStarProjection_gapProjection.isIdempotentElem]
    abel
  have h7 : reducedResolvent H' E' - reducedResolvent H E =
      (reducedResolvent H' E' + gapProjection H' E') *
        (((E' - E : ℝ) : ℂ) • 1 - (H' - H) - (gapProjection H' E' - gapProjection H E)) *
          (reducedResolvent H E + gapProjection H E) -
        (gapProjection H' E' - gapProjection H E) := by
    have h8 : ((E' - E : ℝ) : ℂ) • 1 - (H' - H) - (gapProjection H' E' - gapProjection H E) =
        (H - (E : ℂ) • 1 + gapProjection H E) - (H' - (E' : ℂ) • 1 + gapProjection H' E') := by
      push_cast
      rw [sub_smul]
      abel
    rw [h8, mul_sub, sub_mul, h4, mul_assoc, h4', mul_one, one_mul]
    abel
  have h9 : ‖((E' - E : ℝ) : ℂ) • (1 : 𝒜) - (H' - H) -
      (gapProjection H' E' - gapProjection H E)‖ ≤ (2 + 4 / Δ) * ‖H' - H‖ := by
    have h10 : ‖((E' - E : ℝ) : ℂ) • (1 : 𝒜)‖ ≤ |E' - E| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (IsStarProjection.norm_le _ (.one 𝒜))
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) h1).trans ?_)
    linarith
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  have h11 := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul (h3 h') h9 (norm_nonneg _) (by positivity))) (h3 h) (norm_nonneg _)
      (by positivity))
  refine (add_le_add h11 h1).trans (le_of_eq (by ring))

end HasGapAbove

/-! ### Families -/

section Family

variable {S : Set ℝ} {H : ℝ → 𝒜} {E : ℝ → ℝ} (h : ∀ s ∈ S, HasGapAbove (H s) (E s) Δ)

private theorem continuousOn_of_norm_sub_le {f : ℝ → 𝒜} {c : ℝ} (hH : ContinuousOn H S)
    (hf : ∀ s ∈ S, ∀ s' ∈ S, ‖f s' - f s‖ ≤ c * ‖H s' - H s‖) : ContinuousOn f S := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s' ↦ c * ‖H s' - H s‖) (𝓝[S] s) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hH s hs)).const_mul c
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun s' hs' ↦ hf s hs s' hs') h1

include h

theorem continuousOn_gapProjection (hH : ContinuousOn H S) :
    ContinuousOn (fun s ↦ gapProjection (H s) (E s)) S :=
  continuousOn_of_norm_sub_le hH fun s hs s' hs' ↦ (h s hs).norm_gapProjection_sub_le (h s' hs')

theorem continuousOn_reducedResolvent (hH : ContinuousOn H S) :
    ContinuousOn (fun s ↦ reducedResolvent (H s) (E s)) S :=
  continuousOn_of_norm_sub_le hH fun s hs s' hs' ↦ (h s hs).norm_reducedResolvent_sub_le (h s' hs')

/-- **The derivative of the spectral projection** of a differentiable family with a gap:
`P' = -(R H' P + P H' R)` with the reduced resolvent `R`. -/
theorem hasDerivWithinAt_gapProjection {V : 𝒜} {s : ℝ} (hs : s ∈ S)
    (hH : HasDerivWithinAt H V S s) :
    HasDerivWithinAt (fun s ↦ gapProjection (H s) (E s))
      (-(reducedResolvent (H s) (E s) * V * gapProjection (H s) (E s) +
        gapProjection (H s) (E s) * V * reducedResolvent (H s) (E s))) S s := by
  set P := gapProjection (H s) (E s)
  set R := reducedResolvent (H s) (E s)
  -- the linear part
  have h1 : HasDerivWithinAt (fun s' ↦ -(R * (H s' - H s) * P + P * (H s' - H s) * R))
      (-(R * V * P + P * V * R)) S s :=
    ((((hH.sub_const (H s)).const_mul R).mul_const P).add
      (((hH.sub_const (H s)).const_mul P).mul_const R)).neg
  -- the remainder
  have h2 : HasDerivWithinAt (fun s' ↦ gapProjection (H s') (E s') - P +
      (R * (H s' - H s) * P + P * (H s' - H s) * R)) 0 S s := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have h0 : gapProjection (H s) (E s) - P = 0 := sub_self _
    simp only [h0, sub_self, mul_zero, zero_mul, add_zero, smul_zero, sub_zero]
    have h3 : (fun s' ↦ H s' - H s) =O[𝓝[S] s] fun s' ↦ s' - s :=
      hH.hasFDerivWithinAt.isBigO_sub
    have h4 : (fun s' ↦ gapProjection (H s') (E s') - P +
        (R * (H s' - H s) * P + P * (H s' - H s) * R)) =O[𝓝[S] s] fun s' ↦ ‖H s' - H s‖ ^ 2 :=
      Asymptotics.IsBigO.of_bound (16 / Δ ^ 2) (eventually_nhdsWithin_of_forall fun s' hs' ↦ by
        rw [norm_pow, norm_norm]
        exact (h s hs).norm_gapProjection_sub_add_le (h s' hs'))
    refine h4.trans_isLittleO ?_
    have h5 := (h3.norm_left.pow 2)
    refine h5.trans_isLittleO ?_
    have h6 := (Asymptotics.isLittleO_pow_sub_sub s (one_lt_two)).mono
      (nhdsWithin_le_nhds (s := S))
    simpa only [Real.norm_eq_abs, sq_abs] using h6
  refine ((h1.add h2).add_const P).congr_deriv (add_zero _) |>.congr_of_mem (fun s' _ ↦ ?_) hs
  simp only [Pi.add_apply]
  abel

end Family

end ManyBody
