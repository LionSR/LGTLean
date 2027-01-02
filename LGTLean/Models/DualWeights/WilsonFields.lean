/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ExteriorPair
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Plaquette traces with an independent field on selected links

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links. Let the *forward strands* of a link `e` be the factors `U_e` in the product of
traces; its other factors are conjugates. Inserting at every link `e` the central projector of an
irreducible representation `λ_e` of the permutations of the forward strands decomposes `W(n, n̄)`
into terms `W(n, n̄, {λ_e})` (`resolved`). For both orientations together an occupation is a
function `n` on the oriented plaquettes (`Occupations`).

For a set `R` of links this file introduces a second, independent field `V` of Haar-distributed
variables. In the product of traces the factors `U_e` with `e ∈ R` are replaced by `V_e`, while
the conjugate factors remain. For every `e ∈ R` with two forward strands the integrand is
multiplied by `(N(N-1)/2) tr(V_e U_e⁻¹)^{N-2}` (`pairKernel`), and by `1` otherwise. The integral
is `splitWeight N R n`.

If every link of `R` has two or `N` forward strands, this is the sum of the terms
`W(n, n̄, {λ_e})` with `λ_e` the sign representation for `e ∈ R` and `λ_e` arbitrary on the other
links (`sum_resolved_signOn`). For `R = ∅` it is `W(n, n̄)`.

## Main definitions

* `LGT.DualWeights.Occupations`, `LGT.DualWeights.splitTrace`, `LGT.DualWeights.traceProduct`,
  `LGT.DualWeights.kernelProduct`, `LGT.DualWeights.splitWeight`

## Main results

* `LGT.DualWeights.splitWeight_empty`: `splitWeight N ∅ n = W(n, n̄)`.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ}

/-- An oriented plaquette: a plaquette with `true` for the usual and `false` for the opposite
orientation. -/
abbrev Oriented (d L : ℕ) := Plaquette d L × Bool

/-- An occupation of the oriented plaquettes: `n (p, true)` and `n (p, false)` are the numbers
`n_p` and `n̄_p`. -/
abbrev Occupations (d L : ℕ) := Oriented d L → ℕ

/-- If a list of oriented plaquettes contains every plaquette at most once, in either orientation,
then `n_p + n̄_p ≤ 1` for its occupation. -/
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

/-- Pairs of a field `U` (`Sum.inl`) and a field `V` (`Sum.inr`) of `SU(N)` variables on the
links. -/
abbrev Fields (N d L : ℕ) := Link d L ⊕ Link d L → SU N

/-- The variable of the forward strands of the link `e`: `V_e` for `e ∈ R` and `U_e` otherwise. -/
def forwardField (R : Finset (Link d L)) (W : Fields N d L) (e : Link d L) : SU N :=
  if e ∈ R then W (.inr e) else W (.inl e)

/-- The trace around an oriented plaquette in which the factors `U_e` with `e ∈ R` are replaced by
`V_e`, and the conjugate factors are not. -/
def splitTrace (R : Finset (Link d L)) (W : Fields N d L) (q : Oriented d L) : ℂ :=
  faceTrace q (fun e ↦ (forwardField R W e : Matrix (Fin N) (Fin N) ℂ))
    (fun e ↦ (W (.inl e) : Matrix (Fin N) (Fin N) ℂ))

/-- The trace around an oriented plaquette as the trace of a product in `SU(N)`: two factors from
`forwardField`, then two inverses of variables of the first field. -/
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

/-- `|tr U| ≤ N` for `U ∈ SU(N)`. -/
theorem norm_tr_le (U : SU N) : ‖tr U‖ ≤ N := by
  change ‖∑ i, entry U i i‖ ≤ _
  exact (norm_sum_le _ _).trans <| (sum_le_sum fun i _ ↦
    entry_norm_bound_of_unitary U.property.1 i i).trans_eq (by simp)

/-- `tr U⁻¹` is the complex conjugate of `tr U` for `U ∈ SU(N)`. -/
theorem tr_inv (U : SU N) : tr U⁻¹ = (starRingEnd ℂ) (tr U) := by
  change ∑ i, entry U⁻¹ i i = (starRingEnd ℂ) (∑ i, entry U i i)
  simp only [entry_inv, map_sum]

theorem norm_splitTrace_le (R : Finset (Link d L)) (W : Fields N d L) (q : Oriented d L) :
    ‖splitTrace R W q‖ ≤ N := by
  rw [splitTrace_eq]
  split <;> exact norm_tr_le _

/-- If no side of the plaquette belongs to `R`, the trace is the usual one of the field `U`. -/
theorem splitTrace_of_free {R : Finset (Link d L)} {q : Oriented d L}
    (h : ∀ k, side q.1 k ∉ R) (W : Fields N d L) :
    splitTrace R W q = if q.2 then tr (plaquetteVariable (W ∘ Sum.inl) q.1)
      else tr (plaquetteVariable (W ∘ Sum.inl) q.1)⁻¹ := by
  rw [← faceTrace_coe]
  simp only [splitTrace, faceTrace, forwardField, ite_eq_right (h _), Function.comp_apply]

variable [NeZero L]

/-- The product over the oriented plaquettes of the traces `splitTrace R W q` to the power `n q`.
-/
def traceProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  ∏ q, splitTrace R W q ^ n q

/-- The list of the plaquettes of an occupation, with multiplicities: every copy of `q` in the
occupation `n` is mapped to `q`. -/
abbrev facesOf (n : Occupations d L) :=
  Copies.face (n := fun p ↦ n (p, true)) (nbar := fun p ↦ n (p, false))

/-- The number of forward strands of a link `e` is the sum over the oriented plaquettes `q` of
`n q` times the number of forward sides of `q` that are `e`. -/
theorem card_forward_eq_sum (n : Occupations d L) (e : Link d L) :
    Fintype.card (Forward (facesOf n) e) =
      ∑ q, n q * ∑ k, if isForward q.2 k = true ∧ side q.1 k = e then 1 else 0 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  refine (Fintype.sum_sigma _).trans ?_
  refine sum_congr rfl fun ⟨p, b⟩ _ ↦ ?_
  change (∑ _ : Fin (if b then n (p, true) else n (p, false)),
    ∑ k, if isForward b k = true ∧ side p k = e then 1 else 0) = _
  cases b <;> simp

/-- The factor of a link of `R` with `k` forward strands: `(N(N-1)/2) tr(V U⁻¹)^{N-2}` for
`k = 2`, and `1` otherwise. -/
def linkKernel (k : ℕ) (U V : SU N) : ℂ := if k = 2 then pairKernel U V else 1

theorem continuous_linkKernel {X : Type*} [TopologicalSpace X] (k : ℕ) {U V : X → SU N}
    (hU : Continuous U) (hV : Continuous V) :
    Continuous fun x ↦ linkKernel k (U x) (V x) := by
  by_cases h : k = 2
  · simp only [linkKernel, h, ite_true, pairKernel]
    exact continuous_const.mul ((continuous_tr.comp (hV.mul hU.inv)).pow _)
  · simp only [linkKernel, h, ite_false]
    exact continuous_const

/-- The factor of a link with `N` forward strands is `1`, also for `N = 2`. -/
theorem linkKernel_full (hN : 2 ≤ N) (U V : SU N) : linkKernel N U V = 1 := by
  by_cases h : N = 2
  · subst N; norm_num [linkKernel, pairKernel, pairDimension]
  · simp [linkKernel, h]

/-- The product of the factors `linkKernel` over the links of `R`. -/
def kernelProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  ∏ e ∈ R, linkKernel (Fintype.card (Forward (facesOf n) e)) (W (.inl e)) (W (.inr e))

/-- The integrand of `splitWeight`: the product of the factors of the links of `R` and of the
traces. -/
def selectedProduct (R : Finset (Link d L)) (n : Occupations d L) (W : Fields N d L) : ℂ :=
  kernelProduct R n W * traceProduct R n W

/-- The integral over both fields of the traces with the forward strands of `R` taken from the
second field and with the factors `linkKernel` on `R`. If every link of `R` has two or `N` forward
strands, it is the sum of the terms `W(n, n̄, {λ_e})` with the sign representation on `R`. -/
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

/-- The integral over both fields is the iterated integral over `V` and then `U`, for continuous
functions. -/
theorem integral_fields {F : Fields N d L → ℂ} (hF : Continuous F) :
    ∫ W, F W ∂linkMeasure N _ =
      ∫ U, ∫ V, F (Sum.elim U V) ∂linkMeasure N _ ∂linkMeasure N _ := by
  have h := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Link d L ⊕ Link d L ↦ SU N) fun _ ↦ haar N
  unfold linkMeasure
  rw [← h.integral_comp' F, integral_prod]
  · rfl
  · exact h.integrable_comp_of_integrable (integrable_link hF)

/-- For `R = ∅` the integral is the weight `W(n, n̄)` of the occupation. -/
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
