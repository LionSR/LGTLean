/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ExteriorPair
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wilson fields with selected forward channels

For a set `R` of links use a second Haar field on the forward strands.
At two forward strands multiply by `pairKernel`. At `N` strands no factor
is needed. When each selected link has one of these two counts, the result
is precisely the sum of the block weights with the sign label fixed on `R`
(`sum_resolved_signOn`). Taking `R = ∅` gives the usual occupation weight.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ}

/-- An oriented plaquette, with `true` for the usual orientation. -/
abbrev Oriented (d L : ℕ) := Plaquette d L × Bool

/-- The occupations `n, n̄` as a single function. -/
abbrev Occupations (d L : ℕ) := Oriented d L → ℕ

/-- A list using each unoriented plaquette at most once has binary occupation. -/
theorem total_count_le {s : List (Oriented d L)} (hs : (s.map Prod.fst).Nodup)
    (p : Plaquette d L) : s.count (p, true) + s.count (p, false) ≤ 1 := by
  have he (u : List (Oriented d L)) :
      u.count (p, true) + u.count (p, false) = (u.map Prod.fst).count p := by
    induction u with
    | nil => simp
    | cons h t ih =>
      rcases h with ⟨q, _ | _⟩ <;> simp [List.count_cons, beq_iff_eq, ← ih] <;> omega
  rw [he]
  exact List.nodup_iff_count_le_one.mp hs p

/-- The two fields share the same product Haar probability space. -/
abbrev Fields (N d L : ℕ) := Link d L ⊕ Link d L → SU N

/-- Select the second field on the links of `R`. -/
def forwardField (R : Finset (Link d L)) (W : Fields N d L) (e : Link d L) : SU N :=
  if e ∈ R then W (.inr e) else W (.inl e)

/-- Trace on a face with the forward and backward strands possibly taken from different fields. -/
def splitTrace (R : Finset (Link d L)) (W : Fields N d L) (q : Oriented d L) : ℂ :=
  faceTrace q (fun e ↦ (forwardField R W e : Matrix (Fin N) (Fin N) ℂ))
    (fun e ↦ (W (.inl e) : Matrix (Fin N) (Fin N) ℂ))

theorem splitTrace_eq (R : Finset (Link d L)) (W : Fields N d L) (q : Oriented d L) :
    splitTrace R W q = if q.2 then
      tr (forwardField R W (side q.1 0) * forwardField R W (side q.1 1) *
        (W (.inl (side q.1 2)))⁻¹ * (W (.inl (side q.1 3)))⁻¹)
    else
      tr (forwardField R W (side q.1 3) * forwardField R W (side q.1 2) *
        (W (.inl (side q.1 1)))⁻¹ * (W (.inl (side q.1 0)))⁻¹) := by
  simp only [splitTrace, faceTrace, trace_word]

theorem continuous_splitTrace (R : Finset (Link d L)) (q : Oriented d L) :
    Continuous fun W : Fields N d L ↦ splitTrace R W q := by
  have h (e : Link d L) : Continuous fun W : Fields N d L ↦ forwardField R W e := by
    unfold forwardField
    split <;> exact continuous_apply _
  simp only [splitTrace_eq]
  split <;> apply continuous_tr.comp <;> fun_prop

theorem norm_tr_le (U : SU N) : ‖tr U‖ ≤ N := by
  change ‖∑ i, entry U i i‖ ≤ _
  exact (norm_sum_le _ _).trans <| (sum_le_sum fun i _ ↦
    entry_norm_bound_of_unitary U.property.1 i i).trans_eq (by simp)

theorem tr_inv (U : SU N) : tr U⁻¹ = (starRingEnd ℂ) (tr U) := by
  change ∑ i, entry U⁻¹ i i = (starRingEnd ℂ) (∑ i, entry U i i)
  simp only [entry_inv, map_sum]

theorem norm_splitTrace_le (R : Finset (Link d L)) (W : Fields N d L) (q : Oriented d L) :
    ‖splitTrace R W q‖ ≤ N := by
  rw [splitTrace_eq]
  split <;> exact norm_tr_le _

theorem splitTrace_of_free {R : Finset (Link d L)} {q : Oriented d L}
    (h : ∀ k, side q.1 k ∉ R) (W : Fields N d L) :
    splitTrace R W q = if q.2 then tr (plaquetteVariable (W ∘ Sum.inl) q.1)
      else tr (plaquetteVariable (W ∘ Sum.inl) q.1)⁻¹ := by
  rw [← faceTrace_coe]
  simp only [splitTrace, faceTrace, forwardField, ite_eq_right (h _), Function.comp_apply]

variable [NeZero L]

/-- The product of traces in an occupation weight. -/
def traceProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  ∏ q, splitTrace R W q ^ n q

/-- The faces of the copies specified by a single oriented occupation function. -/
abbrev facesOf (n : Occupations d L) :=
  Copies.face (n := fun p ↦ n (p, true)) (nbar := fun p ↦ n (p, false))

/-- The number of forward strands depends only on occupations incident to the link. -/
theorem card_forward_eq_sum (n : Occupations d L) (e : Link d L) :
    Fintype.card (Forward (facesOf n) e) =
      ∑ q, n q * ∑ k, if isForward q.2 k = true ∧ side q.1 k = e then 1 else 0 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  refine (Fintype.sum_sigma _).trans ?_
  refine sum_congr rfl fun ⟨p, b⟩ _ ↦ ?_
  change (∑ _ : Fin (if b then n (p, true) else n (p, false)),
    ∑ k, if isForward b k = true ∧ side p k = e then 1 else 0) = _
  cases b <;> simp

/-- Correction for the independent forward field, used on links with either
two or `N` forward copies. -/
def linkKernel (k : ℕ) (U V : SU N) : ℂ := if k = 2 then pairKernel U V else 1

theorem continuous_linkKernel {X : Type*} [TopologicalSpace X] (k : ℕ) {U V : X → SU N}
    (hU : Continuous U) (hV : Continuous V) :
    Continuous fun x ↦ linkKernel k (U x) (V x) := by
  by_cases h : k = 2
  · simp only [linkKernel, h, ite_true, pairKernel]
    exact continuous_const.mul ((continuous_tr.comp (hV.mul hU.inv)).pow _)
  · simp only [linkKernel, h, ite_false]
    exact continuous_const

theorem linkKernel_full (hN : 2 ≤ N) (U V : SU N) : linkKernel N U V = 1 := by
  by_cases h : N = 2
  · subst N; norm_num [linkKernel, pairKernel, pairDimension]
  · simp [linkKernel, h]

def kernelProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  ∏ e ∈ R, linkKernel (Fintype.card (Forward (facesOf n) e)) (W (.inl e)) (W (.inr e))

def selectedProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  kernelProduct R n W * traceProduct R n W

/-- Integrate the traces with the selected link kernels. -/
def splitWeight (N : ℕ) (R : Finset (Link d L)) (n : Occupations d L) : ℂ :=
  ∫ W, selectedProduct R n W ∂linkMeasure N _

theorem continuous_kernelProduct (R : Finset (Link d L)) (n : Occupations d L) :
    Continuous (kernelProduct (N := N) R n) := by
  have h (k : Link d L → ℕ) : Continuous fun W : Fields N d L ↦
      ∏ e ∈ R, linkKernel (k e) (W (.inl e)) (W (.inr e)) :=
    continuous_finsetProd _ fun e _ ↦ continuous_linkKernel (k e)
      (U := fun W : Fields N d L ↦ W (.inl e)) (V := fun W ↦ W (.inr e))
      (continuous_apply _) (continuous_apply _)
  exact h fun e ↦ Fintype.card (Forward (facesOf n) e)

theorem continuous_traceProduct (R : Finset (Link d L)) (n : Occupations d L) :
    Continuous (traceProduct (N := N) R n) :=
  continuous_finsetProd _ fun q _ ↦ (continuous_splitTrace R q).pow _

theorem continuous_selectedProduct (R : Finset (Link d L)) (n : Occupations d L) :
    Continuous (selectedProduct (N := N) R n) :=
  (continuous_kernelProduct _ _).mul (continuous_traceProduct _ _)

theorem integral_fields {F : Fields N d L → ℂ} (hF : Continuous F) :
    ∫ W, F W ∂linkMeasure N _ =
      ∫ U, ∫ V, F (Sum.elim U V) ∂linkMeasure N _ ∂linkMeasure N _ := by
  have h := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Link d L ⊕ Link d L ↦ SU N) fun _ ↦ haar N
  unfold linkMeasure
  rw [← h.integral_comp' F, integral_prod]
  · rfl
  · exact h.integrable_comp_of_integrable (integrable_link hF)

/-- Without extra link variables this is the occupation weight of `Yang_exp`. -/
theorem splitWeight_empty (n : Occupations d L) :
    splitWeight N ∅ n = weight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) := by
  rw [splitWeight, integral_fields (continuous_selectedProduct _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [selectedProduct, kernelProduct, prod_empty, one_mul, traceProduct,
    Fintype.prod_prod_type, Fintype.prod_bool,
    splitTrace_of_free (R := ∅) (h := fun _ ↦ notMem_empty _), ite_true, Bool.false_eq_true,
    ite_false, show ∀ V : Link d L → SU N, Sum.elim U V ∘ Sum.inl = U from fun _ ↦ rfl,
    integral_const, probReal_univ, one_smul]

end LGT.DualWeights
