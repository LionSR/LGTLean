/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OnSitePropagation
import LGTLean.Net.ProductFormula.LocalTerms
import LGTLean.Net.PeriodicAverage
import LGTLean.Net.LocalNet

/-!
# A Lieb–Robinson estimate that composes

An observable may already have tails. If `‖[X,O]‖ ≤ C ‖X‖ ∑_{x∈Z} ω(x)` for every test `X`
in a region `Z`, evolution multiplies `C` by at most `exp(2 J |t|)`. Only the weighted sum
of interaction strengths at each site enters `J`. This lets us change Hamiltonians at every
step without paying for the number of steps. The comparison uses only the commutators with
the terms themselves and one extra test, with no supremum over any local algebra.

This belongs in QICLean together with the local nets.
-/

open Finset NormedSpace ProductFormula LGT.PeriodicAverage

noncomputable section

namespace ManyBody.SpectralFlow

variable {A ι V : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {ω : V → ℝ} {C J : ℝ} {O : A}

/-- A bound on all local tests that can be propagated through successive evolutions. -/
def HasTail (𝔄 : LocalNet ℂ V A) (ω : V → ℝ) (C : ℝ) (O : A) : Prop :=
  ∀ (Z : Finset V) (X : A), X ∈ 𝔄.region Z → ‖⁅X, O⁆‖ ≤ C * ‖X‖ * ∑ x ∈ Z, ω x

theorem hasTail_of_mem (hω : ∀ x, 0 ≤ ω x) {S : Finset V} (hS : ∀ x ∈ S, 1 ≤ ω x)
    (hO : O ∈ 𝔄.region S) : HasTail 𝔄 ω (2 * ‖O‖) O := by
  intro Z X hX
  by_cases h : Disjoint Z S
  · rw [Ring.lie_def, (𝔄.commute_of_disjoint h hX hO).eq, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ hω x)
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 h
  have h1 : 1 ≤ ∑ y ∈ Z, ω y := (hS x hx').trans (single_le_sum (fun y _ ↦ hω y) hx)
  exact (norm_lie_le_two_mul X O).trans ((le_of_eq (by ring : 2 * ‖X‖ * ‖O‖ =
    2 * ‖O‖ * ‖X‖)).trans (le_mul_of_one_le_right (by positivity) h1))

variable [Fintype ι]

/-- Bound a commutator after evolving by `R + T`, when the test commutes with `R`. -/
private theorem flow_step {R T : A} (hR : IsSelfAdjoint R) (X : A) (hX : Commute X R)
    (O : A) (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖⁅X, flow (R + T) (θ * t) O⁆‖ ≤ ‖⁅X, O⁆‖ + 2 * ‖X‖ * (|θ| *
      ∫ u in (0 : ℝ)..t, ‖⁅T, flow (R + T) (θ * u) O⁆‖) := by
  have h := norm_lie_evolution_le (T := (-Complex.I) • T) (O := O)
    (expGrowth_neg_I_smul hR) X θ ht
  have h1 (a : ℝ) (Y : A) :
      exp ((-a) • ((-Complex.I) • Y)) * O * exp (a • ((-Complex.I) • Y)) = flow Y a O := by
    simp only [flow, neg_smul, smul_neg, neg_neg]
  have h2 : exp ((θ * t) • ((-Complex.I) • R)) * X *
      exp ((-(θ * t)) • ((-Complex.I) • R)) = X := by
    simpa only [flow, neg_smul, smul_neg, neg_neg] using flow_of_commute R X (-(θ * t)) hX
  simp only [← smul_add, h1, h2, smul_lie', norm_smul, norm_neg, Complex.norm_I, one_mul] at h
  exact h

/-- A finite collection of tests. At index `a` the terms with `rel a b` contain all the
terms that may fail to commute with the test. The term of an additional test may be zero. -/
private theorem bound_tests (T X : ι → A) (rel : ι → ι → Prop) [DecidableRel rel]
    (hT : ∀ b, IsSelfAdjoint (T b)) (hfar : ∀ a b, ¬rel a b → Commute (X a) (T b))
    (hnear : ∀ a b, rel a b → T b = X b)
    (u : ι → ℝ) (hu : ∀ a, ‖⁅X a, O⁆‖ ≤ u a)
    (hJ : ∀ a, ‖X a‖ * (∑ b with rel a b, u b) ≤ J * u a) (θ : ℝ) (a : ι) :
    ‖⁅X a, flow (∑ b, T b) θ O⁆‖ ≤ Real.exp (2 * J * |θ|) * u a := by
  let z := fun t : ℝ ↦ flow (∑ b, T b) (θ * t) O
  let q := fun a t ↦ ‖⁅X a, z t⁆‖
  have hc : Continuous z := (continuous_flow _ _).comp (continuous_const.mul continuous_id)
  have hq (a) : Continuous (q a) :=
    ((continuous_const.mul hc).sub (hc.mul continuous_const)).norm
  have key := volterra_le_exp_mul hq (M := fun i b ↦ if rel i b then 2 * ‖X i‖ * |θ| else 0)
    (fun i b ↦ by split <;> positivity) (v := 2 * J * |θ|) (u := u) (S := 1)
    (fun i ↦ ?_) (fun i t ht ↦ ?_) a 1 ⟨zero_le_one, le_rfl⟩
  · simpa only [q, z, mul_one] using key
  · simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
    convert mul_le_mul_of_nonneg_left (hJ i) (by positivity : 0 ≤ 2 * |θ|) using 1 <;> ring
  · let R := ∑ b with ¬rel i b, T b
    let S := ∑ b with rel i b, T b
    have hRS : R + S = ∑ b, T b := sum_filter_not_add_sum_filter _ _ _
    have h1 := flow_step (T := S) (R := R) (isSelfAdjoint_sum _ fun b _ ↦ hT b)
      (X i) (Commute.sum_right _ _ _ fun b hb ↦ hfar i b (mem_filter.1 hb).2) O θ ht.1
    simp only [hRS] at h1
    have h2 : (∫ r in (0 : ℝ)..t, ‖⁅S, z r⁆‖) ≤
        ∑ b with rel i b, ∫ r in (0 : ℝ)..t, q b r := by
      rw [← intervalIntegral.integral_finsetSum fun b _ ↦ (hq b).intervalIntegrable _ _]
      refine intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable ((continuous_const.mul hc).sub
          (hc.mul continuous_const)).norm _ _)
        ((continuous_finsetSum _ fun b _ ↦ hq b).intervalIntegrable _ _) fun r _ ↦ ?_
      simp only [S, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum fun b hb ↦ by
        rw [hnear i b (mem_filter.1 hb).2]; exact le_rfl)
    refine h1.trans (add_le_add (hu i) ?_)
    simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
    rw [← mul_assoc (2 * ‖X i‖) |θ|]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A site-wise interaction bound. Different terms can have the same support. -/
def HasStrength [DecidableEq V] (ω : V → ℝ) (J : ℝ) (S : ι → Finset V) (T : ι → A) : Prop :=
  ∀ x, ∑ i with x ∈ S i, ‖T i‖ * ∑ y ∈ S i, ω y ≤ J * ω x

variable [DecidableEq V] {S : ι → Finset V} {T : ι → A}

theorem HasStrength.region (h : HasStrength ω J S T) (hω : ∀ x, 0 ≤ ω x) (Z : Finset V) :
    ∑ i with ¬Disjoint (S i) Z, ‖T i‖ * ∑ y ∈ S i, ω y ≤ J * ∑ x ∈ Z, ω x := by
  let f := fun i ↦ ‖T i‖ * ∑ y ∈ S i, ω y
  have hn (i) : 0 ≤ f i := mul_nonneg (norm_nonneg _) (sum_nonneg fun y _ ↦ hω y)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun x _ ↦ h x)
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  have hn' (x : V) (_ : x ∈ Z) : 0 ≤ if x ∈ S i then f i else 0 := by
    split_ifs
    exacts [hn i, le_rfl]
  split_ifs with hi
  · exact sum_nonneg hn'
  · obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.1 hi
    simpa only [ite_eq_left hx, f] using single_le_sum hn' hx'

/-- **Propagation preserves a weighted bound**, with a loss depending only on elapsed time and
the weighted strength of the interaction. -/
theorem HasTail.flow (h : HasTail 𝔄 ω C O) (hC : 0 ≤ C) (hω : ∀ x, 0 ≤ ω x)
    (hJ : HasStrength ω J S T) (hT : ∀ i, IsSelfAdjoint (T i)) (hloc : ∀ i, T i ∈ 𝔄.region (S i))
    (t : ℝ) : HasTail 𝔄 ω (Real.exp (2 * J * |t|) * C) (flow (∑ i, T i) t O) := by
  classical
  intro Z X hX
  let Y : Option ι → Finset V := fun i ↦ i.elim Z S
  let F : Option ι → A := fun i ↦ i.elim 0 T
  let B : Option ι → A := fun i ↦ i.elim X T
  let rel := fun a b ↦ b ≠ none ∧ ¬Disjoint (Y b) (Y a)
  let u := fun a ↦ C * ‖B a‖ * ∑ x ∈ Y a, ω x
  have hloc' : ∀ a, B a ∈ 𝔄.region (Y a) := by rintro (_ | i); exacts [hX, hloc i]
  have h1 : ∀ a b, ¬rel a b → Commute (B a) (F b) := by
    rintro a (_ | b) hab
    · exact Commute.zero_right _
    · exact (𝔄.commute_of_disjoint (not_not.1 fun h' ↦ hab ⟨by simp, h'⟩)
        (hloc b) (hloc' a)).symm
  have h2 : ∀ a b, rel a b → F b = B b := by
    rintro a (_ | b) hab
    · exact (hab.1 rfl).elim
    · rfl
  have h3 (a : Option ι) : ‖B a‖ * (∑ b with rel a b, u b) ≤ J * u a := by
    have h4 : (∑ b with rel a b, u b) =
        C * ∑ i with ¬Disjoint (S i) (Y a), ‖T i‖ * ∑ y ∈ S i, ω y := by
      rw [sum_filter, Fintype.sum_option, mul_sum, sum_filter]
      simp [rel, u, B, Y, mul_assoc]
    rw [h4]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hJ.region hω (Y a)) hC) (norm_nonneg _)).trans_eq
      (by unfold u; ring)
  have hF : ∀ b, IsSelfAdjoint (F b) := by rintro (_ | i); exacts [IsSelfAdjoint.zero _, hT i]
  have key := bound_tests F B rel hF h1 h2 u (fun a ↦ h _ _ (hloc' a)) h3 t none
  rw [Fintype.sum_option] at key
  simpa only [F, B, Y, u, Option.elim_none, Option.elim_some, zero_add, mul_assoc] using key

end ManyBody.SpectralFlow

end
