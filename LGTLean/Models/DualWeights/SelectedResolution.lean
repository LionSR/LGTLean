/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.AbsoluteResolution

/-!
# Sum over all labels except at the selected links

At each link in `R` demand the sign representation on either two or `N`
forward strands. The insertion there is a split field with the corresponding
kernel. Outside `R` the permutation projectors sum to the identity.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

/-- Each selected link allows a determinant or alternating-square insertion. -/
def Admissible (N : ℕ) (R : Finset (Link d L)) (n : Occupations d L) : Prop :=
  ∀ e ∈ R, Fintype.card (Forward (facesOf n) e) = 2 ∨ Fintype.card (Forward (facesOf n) e) = N

/-- Select the sign representation on `R`, leaving every other label free. -/
def signOn (R : Finset (Link d L)) (n : Occupations d L) (r : labelsOf n) : Prop :=
  ∀ e ∈ R, r e = antisymmetrizerBlock _

private def strandProduct (R : Finset (Link d L)) (n : Occupations d L) (U : Link d L → SU N)
    (c : Copies (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) → Fin 4 → Fin N)
    (e : Link d L) (V : SU N) : ℂ :=
  (if e ∈ R then linkKernel (Fintype.card (Forward (facesOf n) e)) (U e) V else 1) *
  ∏ s : Forward (facesOf n) e, entry (if e ∈ R then V else U e)
    (c s.val.1 (rowCorner s.val.2)) (c s.val.1 (colCorner s.val.2))

open Classical in
private theorem sum_strandProduct (hN : 2 ≤ N) (R : Finset (Link d L)) (n : Occupations d L)
    (hR : Admissible N R n) (U : Link d L → SU N)
    (c : Copies (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) → Fin 4 → Fin N)
    (e : Link d L) :
    (∑ b : Block (Equiv.Perm (Forward (facesOf n) e)),
      if e ∈ R → b = antisymmetrizerBlock _ then insertion (facesOf n) e b.val (U e) c else 0) =
      ∫ V, strandProduct R n U c e V ∂haar N := by
  by_cases he : e ∈ R
  · simp only [he, true_implies, Fintype.sum_ite_eq']
    simp only [strandProduct, he, ite_true]
    rcases hR e he with h | h
    · simp only [linkKernel, h, ite_true]
      exact pair_insertion hN h (U e)
        (fun s ↦ c s.val.1 (rowCorner s.val.2)) (fun s ↦ c s.val.1 (colCorner s.val.2))
    · simp only [h, linkKernel_full hN, one_mul]
      exact determinant_insertion h (U e)
        (fun s ↦ c s.val.1 (rowCorner s.val.2)) (fun s ↦ c s.val.1 (colCorner s.val.2))
  · simp only [he, false_implies, ite_true, ← insertion_sum, sum_block, insertion_one,
      strandProduct, ite_false, one_mul, integral_const, probReal_univ, one_smul]
    rfl

open Classical in
private theorem sum_integrand_signOn (hN : 2 ≤ N) (R : Finset (Link d L)) (n : Occupations d L)
    (hR : Admissible N R n) (U : Link d L → SU N) :
    (∑ r : labelsOf n, if signOn R n r then
      resolvedIntegrand (facesOf n) (fun e ↦ (r e).val)
        (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) else 0) =
      ∫ V, selectedProduct R n (Sum.elim U V) ∂linkMeasure N (Link d L) := by
  let Y := fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)
  have hV (V : Link d L → SU N) :
      selectedProduct R n (Sum.elim U V) =
        ∑ c, (∏ e, strandProduct R n U c e (V e)) * backward (facesOf n) Y c := by
    have h := sum_forward_mul_backward (facesOf n)
      (fun e ↦ (forwardField R (Sum.elim U V) e : Matrix (Fin N) (Fin N) ℂ)) Y
    simp only [strandProduct, prod_mul_distrib, prod_ite_mem, univ_inter, mul_assoc, ← mul_sum,
      selectedProduct, kernelProduct, Sum.elim_inl, Sum.elim_inr]
    congr 1
    refine Eq.trans ?_ h.symm
    refine Eq.trans ?_ (prod_copies (fun p ↦ n (p, true)) (fun p ↦ n (p, false))
      (splitTrace R (Sum.elim U V))).symm
    simp only [traceProduct, Fintype.prod_prod_type, Fintype.prod_bool]
  have hc (c) : Continuous fun V : Link d L → SU N ↦
      (∏ e, strandProduct R n U c e (V e)) * backward (facesOf n) Y c := by
    refine Continuous.mul (continuous_finsetProd _ fun e _ ↦ ?_) continuous_const
    by_cases he : e ∈ R
    · simp only [strandProduct, he, ite_true]
      exact (continuous_linkKernel _ continuous_const (continuous_apply e)).mul
        (continuous_finsetProd _ fun _ _ ↦ (continuous_entry _ _).comp (continuous_apply e))
    · simp only [strandProduct, he, ite_false]
      exact continuous_const
  simp only [resolvedIntegrand, ite_sum_zero, hV]
  rw [sum_comm, integral_finsetSum _ fun c _ ↦ integrable_link (hc c)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [integral_mul_const, linkMeasure, integral_fintype_prod_eq_prod (strandProduct R n U c)]
  simp only [← sum_strandProduct hN R n hR, Finset.prod_univ_sum, Fintype.piFinset_univ, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hr : signOn R n r
  · rw [ite_eq_left hr]
    exact congrArg (· * backward (facesOf n) Y c)
      (prod_congr rfl fun e _ ↦ (ite_eq_left (hr e)).symm)
  · rw [ite_eq_right hr]
    unfold signOn at hr
    push Not at hr
    obtain ⟨e, he, hne⟩ := hr
    rw [prod_eq_zero (mem_univ e) (ite_eq_right (fun h ↦ hne (h he))), zero_mul]

open Classical in
/-- Fixing a block at a set of links can be done without any restriction on the
occupation or the number of strands elsewhere. -/
theorem sum_resolved_signOn (hN : 2 ≤ N) (R : Finset (Link d L)) (n : Occupations d L)
    (hR : Admissible N R n) :
    (∑ r, if signOn R n r then resolved N n r else 0) = splitWeight N R n := by
  rw [splitWeight, integral_fields (continuous_selectedProduct _ _)]
  simp_rw [← sum_integrand_signOn hN R n hR]
  have hi (r : labelsOf n) : Integrable (fun U : Link d L → SU N ↦
      if signOn R n r then resolvedIntegrand (facesOf n) (fun e ↦ (r e).val)
        (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) else 0) (linkMeasure N (Link d L)) := by
    by_cases h : signOn R n r
    · simp only [h, ite_true]
      exact integrable_resolvedIntegrand _ _ _
    · simp [h]
  rw [integral_finsetSum _ fun r _ ↦ hi r]
  exact sum_congr rfl fun r _ ↦ by split_ifs <;> simp [resolved, resolvedWeight, facesOf]

theorem Admissible.occupied (hN : 2 ≤ N) {R : Finset (Link d L)} {n : Occupations d L}
    (hR : Admissible N R n) : R ⊆ occupiedLinks n := by
  intro e he
  have h := hR e he
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Forward (facesOf n) e) by omega)
  refine mem_occupiedLinks.mpr ⟨(facesOf n) s.val.1, ?_, s.val.2, s.property.2⟩
  obtain ⟨⟨p, b⟩, i⟩ := s.val.1
  cases b <;> exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)

theorem Admissible.move {R : Finset (Link d L)} {n : Occupations d L}
    (hR : Admissible N R n) (x : TorusSite d L) :
    Admissible N (moveSet x R) (moveOccupation x n) := by
  intro e he
  obtain ⟨e, rfl⟩ := (moveLink x).surjective e
  rw [forward_move]
  exact hR e ((mem_moveSet x R e).mp he)

theorem Admissible.prescribed (hN : 2 ≤ N) {R : Finset (Link d L)} {m n : Occupations d L}
    (hR : Admissible N R m) (hn : Prescribed (incident (occupiedLinks m)) m n) :
    Admissible N R n := by
  intro e he
  have hi : e ∈ occupiedLinks m := hR.occupied hN he
  have hw (p : Plaquette d L) (hp : p ∉ incident (occupiedLinks m)) (k : Fin 4) :
      side p k ≠ e := fun h ↦ hp (mem_incident.mpr ⟨k, h.symm ▸ hi⟩)
  rw [forward_prescribed hn hw]
  exact hR e he

/-- A negative sum with sign labels fixed on selected links forces exponential
decay even with unrestricted occupations and representations elsewhere. -/
theorem WilsonSeries.resolvedSign_bound (hN : 2 ≤ N) {t a : ℝ} {K : ℕ}
    (A : WilsonSeries N d L t)
    (hs : Summable fun n ↦ ∑ r, ‖(taylor t n : ℂ) * (A.factor n * resolved N n r)‖)
    (ht : 0 ≤ t) (ha : 0 < a) (hK : 0 < K)
    (m : Occupations d L) (R : Finset (Link d L))
    (hk : #(occupiedLinks m) ≤ K) (hR : Admissible N R m)
    (hm : activity N t R m = -(a : ℂ))
    (hA : ∀ i n, A.factor (moveOccupation i m + n) = A.factor n) :
    A.Z ∅ / (∑' n, ∑ r, ‖(taylor t n : ℂ) * (A.factor n * resolved N n r)‖) ≤
      Real.exp (-(signRate N d K t a * (L : ℝ) ^ d)) := by
  classical
  refine (sign_test_translates A ht ha hK m R (hR.occupied hN) hk hm hA (resolved N)
    (fun i ↦ signOn (moveSet i R)) hs ?_).2
  intro T n hn
  let S := T.biUnion fun i ↦ moveSet i R
  have hS : Admissible N S n := by
    intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    exact ((hR.move i).prescribed hN (hn i hi)) e he
  rw [← sum_resolved_signOn hN S n hS]
  refine sum_congr rfl fun r _ ↦ ?_
  have h : (∀ i ∈ T, signOn (moveSet i R) n r) ↔ signOn S n r := by
    constructor
    · intro h e he
      obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
      exact h i hi e he
    · exact fun h i hi e he ↦ h e (mem_biUnion.mpr ⟨i, hi, he⟩)
  simp only [h]

end LGT.DualWeights
