/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.WilsonExpansion
import LGTLean.Models.DualWeights.UnitaryTerm

/-!
# Projecting the Wilson series to the unitary group

Multiplying every link by its own phase multiplies an entire block
integrand by the same scalar as its occupation. Haar integration over
`U(N)` removes the charged occupations and agrees with the `SU(N)`
integral on the remaining ones. The multiplier of a balanced occupation
can be inserted into any exterior configuration without changing its charge.
-/

open MeasureTheory Finset Matrix

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- The net phase of all strands of an occupation. -/
def charge (z : Link d L → Circle) (n : Occupations d L) : ℂ :=
  (∏ e, (z e : ℂ) ^ Fintype.card (Forward (facesOf n) e)) *
    ∏ i, ∏ k, (if isForward (facesOf n i).2 k then 1 else
      star (z (side (facesOf n i).1 k) : ℂ))

def Balanced (n : Occupations d L) : Prop := ∀ z, charge z n = 1

open Classical in
/-- Project to the occupations invariant under all link phases. -/
def neutral (n : Occupations d L) : ℂ := if Balanced n then 1 else 0

theorem prod_facesOf {M : Type*} [CommMonoid M] (n : Occupations d L) (F : Oriented d L → M) :
    (∏ s, F (facesOf n s)) = ∏ q, F q ^ n q := by
  refine (prod_copies _ _ F).trans (Eq.trans ?_ (Fintype.prod_prod_type _).symm)
  exact prod_congr rfl fun p _ ↦ (Fintype.prod_bool fun b ↦ F (p, b) ^ n (p, b)).symm

/-- Computing the scalar with one-dimensional color matrices exhibits it as
a product over the plaquettes. -/
theorem charge_prod (z : Link d L → Circle) (n : Occupations d L) :
    charge z n = ∏ q, faceTrace q
      (fun e _ _ ↦ (z e : ℂ) : Link d L → Matrix (Fin 1) (Fin 1) ℂ)
      (fun e _ _ ↦ (z e : ℂ)) ^ n q := by
  let X (e : Link d L) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ (z e : ℂ)
  have h := sum_forward_mul_backward (facesOf n) X X
  rw [Fintype.sum_unique, prod_facesOf n (fun q ↦ faceTrace q X X)] at h
  simpa only [charge, X, backward, prod_const, card_univ] using h

theorem Balanced.neutral_add {m : Occupations d L} (hm : Balanced m) (n : Occupations d L) :
    neutral (m + n) = neutral n := by
  have h (z : Link d L → Circle) : charge z (m + n) = charge z n := by
    have he : charge z (m + n) = charge z m * charge z n := by
      simp only [charge_prod, Pi.add_apply, pow_add, prod_mul_distrib]
    rw [he, hm z, one_mul]
  have he : Balanced (m + n) ↔ Balanced n := by
    unfold Balanced
    exact forall_congr' fun z ↦ by rw [h]
  classical
  unfold neutral
  exact if_congr he rfl rfl

theorem norm_neutral_le (n : Occupations d L) : ‖neutral n‖ ≤ 1 := by
  unfold neutral
  split <;> simp

abbrev unitaryResolved (N : ℕ) (n : Occupations d L)
    (r : Labels (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) :=
  unitaryResolvedWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) r

/-- Group-specific Haar integration amounts to a zero-charge projection. -/
theorem unitaryResolved_eq (hN : 2 ≤ N) (n : Occupations d L)
    (r : Labels (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) :
    unitaryResolved N n r =
      neutral n * resolvedWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) r := by
  classical
  let G (U : Link d L → UN N) :=
    resolvedIntegrand (facesOf n) (fun e ↦ (r e).val)
      (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))
  by_cases hn : Balanced n
  · rw [neutral, ite_eq_left hn, one_mul]
    refine integral_unitary_eq (by omega : N ≠ 0) (continuous_resolvedIntegrand _ _) fun z M ↦ ?_
    rw [resolvedIntegrand_smul]
    exact (congrArg (· * _) (hn z)).trans (one_mul _)
  rw [neutral, ite_eq_right hn, zero_mul]
  unfold Balanced at hn
  push Not at hn
  obtain ⟨z, hz⟩ := hn
  let R (e : Link d L) : UN N := ⟨(z e : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one]
    have h : (z e : ℂ) * star (z e : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe]; simp
    rw [h, one_smul]⟩
  have he (U : Link d L → UN N) : G (U * R) = charge z n * G U := by
    have h (e : Link d L) : ((U * R) e : Matrix (Fin N) (Fin N) ℂ) =
        (z e : ℂ) • (U e : Matrix (Fin N) (Fin N) ℂ) := by
      change (U e : Matrix (Fin N) (Fin N) ℂ) * ((z e : ℂ) • 1) = _
      rw [Matrix.mul_smul, mul_one]
    unfold G
    simp only [h]
    exact resolvedIntegrand_smul (facesOf n) _ _ _
  have h := integral_mul_right_eq_self (μ := unitaryLinkMeasure N _) G R
  simp only [he, integral_const_mul] at h
  by_contra hc
  exact hz ((mul_eq_right₀ hc).mp h)

/-- The oriented plaquette trace for `U(N)`. -/
def unitaryTrace (U : Link d L → UN N) (q : Oriented d L) : ℂ :=
  faceTrace q (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))
    (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))

omit [NeZero L] in
theorem unitaryTrace_cont (q : Oriented d L) :
    Continuous fun U : Link d L → UN N ↦ unitaryTrace U q := by
  unfold unitaryTrace faceTrace
  split <;> fun_prop

omit [NeZero L] in
theorem unitaryTrace_conj (U : Link d L → UN N) (p : Plaquette d L) :
    unitaryTrace U (p, false) = (starRingEnd ℂ) (unitaryTrace U (p, true)) := by
  simp only [unitaryTrace, faceTrace, ite_true, Bool.false_eq_true, ite_false,
    ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    mul_assoc]

omit [NeZero L] in
theorem norm_unitaryTrace_le (U : Link d L → UN N) (q : Oriented d L) :
    ‖unitaryTrace U q‖ ≤ N := by
  have h (V : UN N) : ‖(V : Matrix (Fin N) (Fin N) ℂ).trace‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    exact (sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary V.property i i).trans_eq (by simp)
  rcases q with ⟨p, _ | _⟩
  · exact h (U (side p 3) * U (side p 2) * (U (side p 1))⁻¹ * (U (side p 0))⁻¹)
  · exact h (U (side p 0) * U (side p 1) * (U (side p 2))⁻¹ * (U (side p 3))⁻¹)

theorem unitary_moment (hN : 2 ≤ N) (n : Occupations d L) :
    (∫ U, ∏ q, unitaryTrace U q ^ n q ∂unitaryLinkMeasure N _) =
      neutral n * weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) := by
  rw [← sum_resolvedWeight, mul_sum]
  simp only [← unitaryResolved_eq hN]
  have hi (r : Labels (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) :
      Integrable (fun U : Link d L → UN N ↦ resolvedIntegrand (facesOf n)
        (fun e ↦ (r e).val) (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)))
          (unitaryLinkMeasure N _) := by
    have h := (continuous_resolvedIntegrand (N := N) (facesOf n) (fun e ↦ (r e).val)).comp
      (show Continuous (fun U : Link d L → UN N ↦
        fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) from
          continuous_pi fun e ↦ continuous_subtypeVal.comp (continuous_apply e))
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold unitaryResolved unitaryResolvedWeight
  rw [← integral_finsetSum _ fun r _ ↦ hi r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [sum_resolvedIntegrand (facesOf n)]
  exact (prod_facesOf n (unitaryTrace U)).symm

/-- Contracted `U(N)` occupation weight in the Wilson expansion. -/
def unitaryWeight (N : ℕ) (n nbar : Plaquette d L → ℕ) : ℂ :=
  ∫ U, ∏ q : Oriented d L, unitaryTrace U q ^ (if q.2 then n q.1 else nbar q.1)
    ∂unitaryLinkMeasure N _

theorem unitaryWeight_eq (hN : 2 ≤ N) (m : Occupations d L) :
    unitaryWeight N (fun p ↦ m (p, true)) (fun p ↦ m (p, false)) =
      neutral m * weight N (fun p ↦ m (p, true)) (fun p ↦ m (p, false)) := by
  have h (q : Oriented d L) : (if q.2 then m (q.1, true) else m (q.1, false)) = m q := by
    rcases q with ⟨p, b⟩
    cases b <;> rfl
  simpa only [unitaryWeight, h] using unitary_moment hN m

theorem sum_unitaryResolved (hN : 2 ≤ N) (m : Occupations d L) :
    (∑ r, unitaryResolved N m r) = unitaryWeight N
      (fun p ↦ m (p, true)) (fun p ↦ m (p, false)) := by
  simp only [unitaryResolved_eq hN, ← mul_sum, sum_resolvedWeight, unitaryWeight_eq hN]

def unitarySeries (hN : 2 ≤ N) (d L : ℕ) [NeZero L] (t : ℝ) : WilsonSeries N d L t :=
  wilsonSeriesOfTraces (unitaryLinkMeasure N _) unitaryTrace t unitaryTrace_cont
    norm_unitaryTrace_le unitaryTrace_conj neutral (unitary_moment hN)

end LGT.DualWeights
