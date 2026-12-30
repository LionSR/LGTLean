/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.IsolatedWeights

/-!
# A local test for exponential decay of the average sign

Flip the sign whenever an isolated negative configuration occurs at a chosen translate.
The triangle inequality bounds the result by the sum of absolute weights. Expanding
the product of these sign flips gives a **positive** contribution from every subset
of translates. The unsummed exterior is the ordinary Wilson partition function with
some plaquettes omitted, so this works even far from strong coupling.

The test allows additional finite labels over each occupation. It applies to both
the contracted weights of arXiv:1811.02817, equation `Yang_exp`, and the link labels
of equation `final_form`. The decay bound follows from the local event test.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

section Test

variable {ι A : Type*} {B : A → Type*} [∀ n, Fintype (B n)]

open Classical in
/-- A signed ensemble with local events. If the weight of every intersection is
`(-a)^k` times at least `b^k Z`, the absolute partition function is at least
`(1 + 2ab)^m Z` for `m` events. The events need not be independent. -/
theorem sign_test (s : Finset ι) (w : ∀ n, B n → ℂ) (P : ι → ∀ n, B n → Prop)
    {a b Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z)
    (z : Finset ι → ℝ) (hz : ∀ T ⊆ s, b ^ #T * Z ≤ z T)
    (hs : Summable fun n ↦ ∑ r, ‖w n r‖)
    (h : ∀ T ⊆ s, HasSum (fun n ↦ ∑ r, if ∀ i ∈ T, P i n r then w n r else 0)
      ((-(a : ℂ)) ^ #T * (z T : ℂ))) :
    (1 + 2 * a * b) ^ #s * Z ≤ ∑' n, ∑ r, ‖w n r‖ := by
  have hl : (1 + 2 * a * b) ^ #s * Z ≤ ∑ T ∈ s.powerset, (2 * a) ^ #T * z T := by
    rw [← prod_const, prod_one_add, sum_mul]
    refine sum_le_sum fun T hT ↦ ?_
    rw [prod_const, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz T (mem_powerset.mp hT)) (by positivity)
  have hh := hasSum_sum (s := s.powerset) fun T hT ↦
    (h T (mem_powerset.mp hT)).mul_left ((-2 : ℂ) ^ #T)
  have he : ∑ T ∈ s.powerset, (-2 : ℂ) ^ #T * ((-(a : ℂ)) ^ #T * (z T : ℂ)) =
      ((∑ T ∈ s.powerset, (2 * a) ^ #T * z T : ℝ) : ℂ) := by
    push_cast
    simp only [← mul_assoc, ← mul_pow, neg_mul_neg]
  rw [he] at hh
  refine hl.trans ?_
  rw [← Real.norm_of_nonneg ((show 0 ≤ (1 + 2 * a * b) ^ #s * Z by positivity).trans hl),
    ← Complex.norm_real]
  refine hh.norm_le_of_bounded hs.hasSum fun n ↦ ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
  have he' : (∑ T ∈ s.powerset, (-2 : ℂ) ^ #T *
      (if ∀ i ∈ T, P i n r then w n r else 0)) =
      (∏ i ∈ s, (1 + if P i n r then (-2 : ℂ) else 0)) * w n r := by
    rw [prod_one_add, sum_mul]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [prod_ite_zero, prod_const]
    split <;> simp
  rw [he', norm_mul, norm_prod]
  have hu (i : ι) : ‖1 + if P i n r then (-2 : ℂ) else 0‖ = 1 := by
    split <;> norm_num
  simp only [hu, prod_const_one, one_mul, le_refl]

end Test

variable {N d L : ℕ} [NeZero L] {ι : Type*}

/-- The loss per isolated pattern with at most `K` links. -/
def deletionFactor (N d K : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(2 * t * N)) ^ (K * (4 * d))

theorem partition_delete_sum {t : ℝ} (A : WilsonSeries N d L t) (ht : 0 ≤ t)
    {K : ℕ} {m : ι → Occupations d L}
    (hk : ∀ i, #(occupiedLinks (m i)) ≤ K) (s : Finset ι) :
    deletionFactor N d K t ^ #s * A.Z ∅ ≤
      A.Z (incident (occupiedLinks (∑ i ∈ s, m i))) := by
  refine le_trans ?_ (A.delete ht _)
  apply mul_le_mul_of_nonneg_right _ (A.pos _).le
  rw [deletionFactor, ← pow_mul]
  refine pow_le_pow_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) ?_
  refine (card_incident_le _).trans ?_
  rw [occupiedLinks_sum, mul_comm _ #s, ← mul_assoc #s K]
  exact Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ fun i _ ↦ hk i)

open Classical in
/-- **An extensive sign loss from disjoint translated supports.** The label test `P`
selects the indicated partial weight on each occupied region. Its only required
identity is for configurations which actually have these local occupations. -/
theorem sign_test_of_disjoint {B : Occupations d L → Type*} [∀ n, Fintype (B n)]
    (s : Finset ι) {t a : ℝ} {K : ℕ} (A : WilsonSeries N d L t) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (m : ι → Occupations d L) (R : ι → Finset (Link d L))
    (hR : ∀ i, R i ⊆ occupiedLinks (m i)) (hk : ∀ i, #(occupiedLinks (m i)) ≤ K)
    (hd : (s : Set ι).PairwiseDisjoint (fun i ↦ occupiedLinks (m i)))
    (hm : ∀ i, activity N t (R i) (m i) = -(a : ℂ))
    (hA : ∀ i n, A.factor (m i + n) = A.factor n)
    (w : ∀ n, B n → ℂ) (P : ι → ∀ n, B n → Prop)
    (hs : Summable fun n ↦ ∑ r, ‖(taylor t n : ℂ) * (A.factor n * w n r)‖)
    (hw : ∀ T ⊆ s, ∀ n, (∀ i ∈ T, Prescribed (incident (occupiedLinks (m i))) (m i) n) →
      (∑ r, if ∀ i ∈ T, P i n r then w n r else 0) = splitWeight N (T.biUnion R) n) :
    (1 + 2 * a * deletionFactor N d K t) ^ #s * A.Z ∅ ≤
      ∑' n, ∑ r, ‖(taylor t n : ℂ) * (A.factor n * w n r)‖ := by
  let Q (i : ι) (n) (r : B n) := Prescribed (incident (occupiedLinks (m i))) (m i) n ∧ P i n r
  refine sign_test s _ Q ha (by unfold deletionFactor; positivity) (A.pos _).le
    (fun T ↦ A.Z (incident (occupiedLinks (∑ i ∈ T, m i))))
    (fun T _ ↦ partition_delete_sum A ht hk T) hs ?_
  intro T hT
  have hd' : (T : Set ι).PairwiseDisjoint (fun i ↦ occupiedLinks (m i)) :=
    fun _ hi _ hj ↦ hd (hT hi) (hT hj)
  have hr : T.biUnion R ⊆ occupiedLinks (∑ i ∈ T, m i) := by
    rw [occupiedLinks_sum]
    exact biUnion_mono fun i _ ↦ hR i
  have hsum : ∀ u : Finset ι, ∀ n, A.factor ((∑ i ∈ u, m i) + n) = A.factor n := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      intro n
      rw [sum_insert hi, add_assoc, hA, ih]
  have h := A.hasSum_isolated _ hr (hsum T)
  have he : activity N t (T.biUnion R) (∑ i ∈ T, m i) = (-(a : ℂ)) ^ #T := by
    rw [activity_sum N t hR hd']
    simp only [hm, prod_const]
  rw [← he]
  refine h.congr_fun fun n ↦ ?_
  by_cases hn : ∀ i ∈ T, Prescribed (incident (occupiedLinks (m i))) (m i) n
  · rw [ite_eq_left ((prescribed_sum_iff hd' n).mpr hn), ← hw T hT n hn,
      mul_sum, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    have hq : (∀ i ∈ T, Q i n r) ↔ ∀ i ∈ T, P i n r :=
      ⟨fun H i hi ↦ (H i hi).2, fun H i hi ↦ ⟨hn i hi, H i hi⟩⟩
    simp only [hq, mul_ite, mul_zero]
  · rw [ite_eq_right (mt (prescribed_sum_iff hd' n).mp hn)]
    exact sum_eq_zero fun r _ ↦ ite_eq_right (fun H ↦ hn (fun i hi ↦ (H i hi).1))

end LGT.DualWeights
