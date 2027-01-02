/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Reduction.ProductVacuum.CreationCommutator
import LGTLean.Reduction.ProductVacuum.InteractionPacking
import LGTLean.Reduction.ProductVacuum.WeightedEnclosure

/-!
# A quadratic spectral estimate by packing occupied interactions

Weight the block of excited sites `J` by `τ ^ packingNumber S M J`, with
`0 < τ ≤ 1`. At a regular term the bare commutator increases the packing
number, and the error from dressing is already of second order. The remaining
terms cost a factor `τ⁻¹` but are confined to a neighborhood of the exceptional
sites `B J`. If those sites carry extra energy, we can pay for this factor
and take `τ` proportional to the coupling.
-/

open ManyBody Finset
open scoped ENNReal Matrix

noncomputable section

namespace LGT.ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {σ : ExchangeFactor o}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {A : ι → Matrix (Config X) (Config X) ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Δ v τ c : ℝ} {k d : ℕ} {T f : Config X → ℂ}

namespace IsWeakPerturbationIn

variable (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
  (hTc : σ.IsCentralFun T) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k))
  (hτ : 0 < τ) (hτ' : τ ≤ 1) (hc : 0 < c)

include h hTc hT hτ hτ' hc

private theorem packing_term_le {J B : Finset E} (i : ι)
    (hnear : blockNorm p o (near o (S i) T) ≤ c / 2)
    {M : ι → Finset E} (hM : ∀ i, M i ⊆ S i ∧ ((S i).Nonempty → (M i).Nonempty))
    (hb : ∀ j, M j ⊆ J → M j ⊆ B) (hf : ∀ y, f y ≠ 0 → excited o y = J)
    (hfill : i ∉ nearbyTerms S B → ∀ x y, f y ≠ 0 → A i x y ≠ 0 → M i ⊆ excited o x)
    (hvac : ∀ x, A i x o ≠ 0 → excited o x = S i) :
    blockNorm p o (weigh o (fun K ↦ τ ^ packingNumber S M K)
      (creationCommutator σ (conjExp (creation σ T) (ofMatrix (A i))) f)) ≤
    ((if i ∈ meeting S J then τ + c else 0) + if i ∈ nearbyTerms S B then τ⁻¹ else 0) *
      (τ ^ packingNumber S M J * (2 * Real.exp 1 * v * blockNorm p o f)) := by
  let W := fun K ↦ τ ^ packingNumber S M K
  let V := ofMatrix (A i)
  let F := conjExp (creation σ T) V
  let u := creationCommutator σ F f
  let t := creationCommutator σ V f
  have hW (K : Finset E) : 0 ≤ W K := (pow_pos hτ _).le
  have hv := h.nonneg
  have hp := blockNorm_nonneg p o f
  have hs := h.blockNorm_near_le_half hT i
  have hA := h.isLocal i
  have hV := h.blockOpNorm_term_le i
  have hU (x : Config X) (hx : u x ≠ 0) : J \ S i ⊆ excited o x :=
    hA.excited_subset_of_creationCommutator hTc (fun y hy ↦ (hf y hy).ge) hx
  by_cases hm : i ∈ meeting S J
  swap
  · rw [hA.creationCommutator_eq_zero hTc (fun y hy e he ↦ ?_)]
    · have hz : weigh o W 0 = 0 := by ext; simp [weigh]
      rw [hz, blockNorm_zero]
      split_ifs <;> positivity
    by_contra hn
    exact hm ((mem_meeting S).mpr ⟨e, he, by rw [← hf y hy]; exact (mem_excited o).mpr hn⟩)
  rw [ite_eq_left hm]
  by_cases hn : i ∈ nearbyTerms S B
  · rw [ite_eq_left hn]
    have hu : blockNorm p o u ≤ 2 * Real.exp 1 * v * blockNorm p o f := by
      refine (blockNorm_creationCommutator_le o p σ F f).trans ?_
      rw [mul_assoc 2 (Real.exp 1), mul_comm (Real.exp 1)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_conjExp_creation_le o p hA hV hTc hs) (by norm_num)) hp
    have hwu := blockNorm_weigh_le_of_support o p hW (mul_nonneg (inv_nonneg.mpr hτ.le)
      (hW J)) (f := u) (fun x hx ↦ by
        rw [← div_eq_inv_mul, le_div_iff₀ hτ]
        simpa only [W, pow_succ] using pow_le_pow_of_le_one hτ.le hτ'
          (packingNumber_le_add_one S M (hU x hx)))
    refine hwu.trans ((mul_le_mul_of_nonneg_left hu (by unfold W; positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by unfold W; positivity)
  rw [ite_eq_right hn, add_zero]
  obtain ⟨e, he, _⟩ := (mem_meeting S).mp hm
  have hg := packingNumber_growth S M hb hn (hM i).1 ((hM i).2 ⟨e, he⟩)
  have hwu (x : Config X) (hx : u x ≠ 0) : W (excited o x) ≤ W J :=
    pow_le_pow_of_le_one hτ.le hτ' (hg _ (hU x hx)).1
  have hwt (x : Config X) (hx : t x ≠ 0) : W (excited o x) ≤ τ * W J := by
    have h₀ : σ.IsCentralFun 0 := fun _ h ↦ (h rfl).elim
    have hK : J \ S i ⊆ excited o x := hA.excited_subset_of_creationCommutator h₀
      (fun y hy ↦ (hf y hy).ge) (by simpa [conjExp, creation_zero] using hx)
    have h' := (hg _ hK).2 (excited_subset_of_creationCommutator σ (hM i).1 hf (hfill hn) hvac hx)
    simpa only [W, pow_succ', mul_comm] using pow_le_pow_of_le_one hτ.le hτ' h'
  have hw := blockNorm_weigh_le_of_split o p hW (mul_nonneg hτ.le (hW J))
    (mul_le_of_le_one_left (hW J) hτ') u (u - t) hwu
    (fun x hx ↦ hwt x (by simpa only [Pi.sub_apply, sub_sub_cancel] using hx))
  rw [sub_sub_cancel] at hw
  have ht : blockNorm p o t ≤ 2 * Real.exp 1 * v * blockNorm p o f := by
    refine (blockNorm_creationCommutator_le o p σ V f).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hV.trans
      (le_mul_of_one_le_left hv (Real.one_le_exp (by norm_num)))) (by norm_num)
  have hd : blockNorm p o (u - t) ≤ 2 * (c * v * Real.exp 1) * blockNorm p o f := by
    unfold u t
    rw [← creationCommutator_sub]
    refine (blockNorm_creationCommutator_le o p σ (F - V) f).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((blockOpNorm_conjExp_creation_sub_le o p hA hV hTc hs).trans ?_) (by norm_num)) hp
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hnear]) hv) (Real.exp_pos _).le
  refine hw.trans ((add_le_add (mul_le_mul_of_nonneg_left ht (mul_nonneg hτ.le (hW J)))
    (mul_le_mul_of_nonneg_left hd (hW J))).trans_eq ?_)
  unfold W
  ring

private theorem packing_block_le (J B : Finset E)
    (hnear : ∀ i, blockNorm p o (near o (S i) T) ≤ c / 2)
    {M : ι → Finset E} (hM : ∀ i, M i ⊆ S i ∧ ((S i).Nonempty → (M i).Nonempty))
    (hb : ∀ j, M j ⊆ J → M j ⊆ B) (hf : ∀ y, f y ≠ 0 → excited o y = J)
    (hfill : ∀ i ∉ nearbyTerms S B, ∀ x y, f y ≠ 0 → A i x y ≠ 0 → M i ⊆ excited o x)
    (hvac : ∀ i x, A i x o ≠ 0 → excited o x = S i) :
    blockNorm p o (weigh o (fun K ↦ τ ^ packingNumber S M K)
      (∑ i, creationCommutator σ (conjExp (creation σ T) (ofMatrix (A i))) f)) ≤
      (2 * Real.exp 1 * v * d * ((τ + c) * J.card + k * (d : ℝ) / τ * B.card)) *
        τ ^ packingNumber S M J * blockNorm p o f := by
  rw [weigh_sum]
  refine (blockNorm_sum_le p o _ _).trans ((sum_le_sum fun i _ ↦
    h.packing_term_le hTc hT hτ hτ' hc i (hnear i) hM hb hf (hfill i) (hvac i)).trans ?_)
  rw [← sum_mul, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have hm : ((meeting S J).card : ℝ) ≤ d * (J.card : ℝ) := by
    exact_mod_cast h.card_terms_meeting_le J
  have hn : ((nearbyTerms S B).card : ℝ) ≤ d * (B.card : ℝ) * (d * (k : ℝ)) := by
    exact_mod_cast card_nearbyTerms_le S h.card_support_le h.card_terms_meeting_le B
  have hv := h.nonneg
  have hp := blockNorm_nonneg p o f
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right hm (add_pos hτ hc).le)
    (mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hτ.le))) (by positivity)).trans_eq ?_
  ring

/-- If a bare term fills its marked sites away from the exceptional sites, the
allowance per occupied site is reduced from `η = 2 e v d` to `η (τ+c)`.
The nearby terms instead incur an allowance per exceptional site. -/
theorem exists_norm_le_packing (hT0 : T o = 0)
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x))
    (hle : 2 * Real.exp 1 * v * d * (k + 1) ≤ c * Δ)
    {M : ι → Finset E} (hM : ∀ i, M i ⊆ S i ∧ ((S i).Nonempty → (M i).Nonempty))
    (B : Finset E → Finset E) (hb : ∀ J j, M j ⊆ J → M j ⊆ B J)
    (hfill : ∀ i x y, f y ≠ 0 → i ∉ nearbyTerms S (B (excited o y)) →
      A i x y ≠ 0 → M i ⊆ excited o x)
    (hvac : ∀ i x, A i x o ≠ 0 → excited o x = S i)
    {lam : ℂ} (hf : f ≠ 0)
    (hlam : conjExp (creation σ T) (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i))
      (WithLp.toLp 1 f) = lam • WithLp.toLp 1 f) :
    let E₀ := conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o
    ∃ x, f x ≠ 0 ∧ ‖lam - (E₀ + energy ε x)‖ ≤ 2 * Real.exp 1 * v * d *
      ((τ + c) * (excited o x).card + k * (d : ℝ) / τ * (B (excited o x)).card) := by
  intro E₀
  let V := fun i ↦ conjExp (creation σ T) (ofMatrix (A i))
  have hv := h.nonneg
  refine exists_norm_le_of_weighted_blocks o p (W := fun J ↦ τ ^ packingNumber S M J)
    (r := fun J ↦ 2 * Real.exp 1 * v * d *
      ((τ + c) * J.card + k * (d : ℝ) / τ * (B J).card))
    (D := fun x ↦ lam - (E₀ + energy ε x)) (fun _ ↦ pow_pos hτ _) (fun _ ↦ by positivity)
    hf (fun J ↦ ∑ i, creationCommutator σ (V i) (part o J f)) ?_ ?_
  · rw [sum_comm]
    simp only [← creationCommutator_sum, sum_part]
    have hres := h.toIsWeakCoupling.conjExp_sub_eq_sum_commutator hTc heq f
    rw [hlam] at hres
    refine Eq.trans ?_ hres
    funext x
    exact sub_mul _ _ _
  · intro J
    have hm (y : Config X) (hy : part o J f y ≠ 0) : excited o y = J ∧ f y ≠ 0 :=
      ite_ne_right_iff.mp hy
    exact h.packing_block_le hTc hT hτ hτ' hc J (B J)
      (h.blockNorm_near_le_of_cluster hTc hT0 hT heq hc hle)
      hM (hb J) (fun y hy ↦ (hm y hy).1)
      (fun i hi x y hy ↦ hfill i x y (hm y hy).2 (by rwa [(hm y hy).1])) hvac

end IsWeakPerturbationIn

/-- **Packing estimate in the undressed vector.** Only the nonzero
coefficients of that vector must obey the filling rule. -/
theorem HasClusterDressing.packing_enclosure
    {U : (Matrix (Config X) (Config X) ℂ)ˣ} {E₀ : ℂ}
    (h : HasClusterDressing o p ε S A Δ v k d U E₀)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hc : 0 < c)
    (hle : 2 * Real.exp 1 * v * d * (k + 1) ≤ c * Δ)
    {M : ι → Finset E} (hM : ∀ i, M i ⊆ S i ∧ ((S i).Nonempty → (M i).Nonempty))
    (B : Finset E → Finset E) (hb : ∀ J j, M j ⊆ J → M j ⊆ B J)
    {lam : ℂ} {φ : Config X → ℂ} (hφ : φ ≠ 0)
    (hlam : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) *ᵥ φ = lam • φ)
    (hfill : ∀ i x y, (U⁻¹.val *ᵥ φ) y ≠ 0 → i ∉ nearbyTerms S (B (excited o y)) →
      A i x y ≠ 0 → M i ⊆ excited o x)
    (hvac : ∀ i x, A i x o ≠ 0 → excited o x = S i) :
    ∃ x, (U⁻¹.val *ᵥ φ) x ≠ 0 ∧ ‖lam - (E₀ + energy ε x)‖ ≤ 2 * Real.exp 1 * v * d *
      ((τ + c) * (excited o x).card + k * (d : ℝ) / τ * (B (excited o x)).card) := by
  obtain ⟨hw, T, hT0, hT, heq, hinv, rfl⟩ := h
  obtain ⟨hf, hconj⟩ := conjugated_eigenvector hinv hφ hlam
  rw [ofMatrix_add, ofMatrix_diagonal] at hconj
  exact hw.exists_norm_le_packing (ExchangeFactor.isCentralFun_trivial T) hT hτ hτ' hc
    hT0 heq hle hM B hb hfill hvac hf hconj

end LGT.ProductVacuum
