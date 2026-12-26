/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalTruncation

/-!
# Weighted column bounds of operators

Let the configurations have labels, for example the values of some energies, and let `p_l` be the
restriction to the label `l`. An operator `V` has the column bound `w` with the weight `g`
(`LGT.HasColumn`) if `∑_{l'} g(l') ‖p_{l'} V p_l‖ ≤ w(l)` for every `l`. The bounds compose
(`LGT.HasColumn.mul`): the bound of the first operator is the weight for the second. There may be
infinitely many labels.

The file mentions no gauge theory and belongs in QICLean.
-/

open LGT.FluxTail Filter Topology
open scoped lp

noncomputable section

namespace LGT

variable {X L : Type*} {ℓ : X → L} {g w w' : L → ℝ} {V W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- The restriction to the configurations with the label `l`. -/
def labelCut (ℓ : X → L) (l : L) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := cut {x | ℓ x = l}

theorem labelCut_apply [DecidableEq L] (l : L) (ψ : ℓ²(X, ℂ)) (x : X) :
    labelCut ℓ l ψ x = if ℓ x = l then ψ x else 0 := by
  by_cases h : ℓ x = l
  · rw [ite_eq_left h]
    exact cut_apply_of_mem (B := {x | ℓ x = l}) h ψ
  · rw [ite_eq_right h]
    exact cut_apply_of_notMem (B := {x | ℓ x = l}) h ψ

theorem norm_labelCut_le (l : L) : ‖labelCut ℓ l‖ ≤ 1 := norm_cut_le_one _

theorem labelCut_mul_self (l : L) : labelCut ℓ l * labelCut ℓ l = labelCut ℓ l := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut ℓ l (labelCut ℓ l ψ) x = _
  simp only [labelCut_apply]
  split_ifs <;> rfl

/-- **A weighted column bound**: `∑_{l'} g(l') ‖p_{l'} V p_l‖ ≤ w(l)`. -/
def HasColumn (ℓ : X → L) (g : L → ℝ) (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (w : L → ℝ) : Prop :=
  ∀ (l : L) (F : Finset L), ∑ l' ∈ F, g l' * ‖labelCut ℓ l' * V * labelCut ℓ l‖ ≤ w l

namespace HasColumn

theorem mono (h : HasColumn ℓ g V w) (hw : ∀ l, w l ≤ w' l) : HasColumn ℓ g V w' :=
  fun l F ↦ (h l F).trans (hw l)

theorem nonneg (h : HasColumn ℓ g V w) (l : L) : 0 ≤ w l := by simpa using h l ∅

theorem add (h : HasColumn ℓ g V w) (h' : HasColumn ℓ g W w') (hg : ∀ l, 0 ≤ g l) :
    HasColumn ℓ g (V + W) fun l ↦ w l + w' l := fun l F ↦ by
  refine le_trans ?_ (add_le_add (h l F) (h' l F))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l' _ ↦ ?_
  rw [mul_add, add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hg l')

theorem smul (h : HasColumn ℓ g V w) (c : ℂ) : HasColumn ℓ g (c • V) fun l ↦ ‖c‖ * w l :=
  fun l F ↦ by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h l F) (norm_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, norm_smul]
  ring

/-- **The column bounds compose.** The bound of `V` is the weight of the final labels of `W`. -/
theorem mul (hV : HasColumn ℓ g V w) (hW : HasColumn ℓ w W w') (hg : ∀ l, 0 ≤ g l) {c : ℝ}
    (hc : 0 < c) (hcw : ∀ l, c ≤ w l) : HasColumn ℓ g (V * W) w' := by
  classical
  intro l F
  -- the parts of `W p_l` are summable in norm
  have hsum : Summable fun l' ↦ labelCut ℓ l' * W * labelCut ℓ l := by
    refine Summable.of_norm (summable_of_sum_le (c := w' l / c) (fun _ ↦ norm_nonneg _) fun G ↦ ?_)
    rw [le_div_iff₀ hc, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun l' _ ↦ ?_) (hW l G)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcw l') (norm_nonneg _)
  have htsum : ∑' l', labelCut ℓ l' * W * labelCut ℓ l = W * labelCut ℓ l := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    have h1 : HasSum (fun l' ↦ (labelCut ℓ l' * W * labelCut ℓ l) ψ x)
        ((∑' l', labelCut ℓ l' * W * labelCut ℓ l) ψ x) :=
      (hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ ℓ²(X, ℂ) ψ)).mapL
        (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
    refine h1.unique ?_
    have h2 : ∀ l', (labelCut ℓ l' * W * labelCut ℓ l) ψ x =
        if l' = ℓ x then (W * labelCut ℓ l) ψ x else 0 := fun l' ↦ by
      change labelCut ℓ l' (W (labelCut ℓ l ψ)) x = _
      rw [labelCut_apply]
      by_cases h : ℓ x = l'
      · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp only [h2]
    exact hasSum_ite_eq (ℓ x) _
  -- the finite sums
  have key : ∀ G : Finset L, ∑ l' ∈ F, g l' *
      ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖ ≤ w' l := fun G ↦ by
    have h1 : ∀ l' ∈ F, g l' * ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖ ≤
        ∑ k ∈ G, g l' * ‖labelCut ℓ l' * V * labelCut ℓ k‖ * ‖labelCut ℓ k * W * labelCut ℓ l‖ := by
      intro l' _
      simp only [mul_assoc (g l')]
      rw [← Finset.mul_sum, Finset.mul_sum (a := labelCut ℓ l' * V)]
      refine mul_le_mul_of_nonneg_left ?_ (hg l')
      refine (norm_sum_le G _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have h2 : labelCut ℓ l' * V * (labelCut ℓ k * W * labelCut ℓ l) =
          labelCut ℓ l' * V * labelCut ℓ k * (labelCut ℓ k * W * labelCut ℓ l) := by
        conv_lhs => rw [← labelCut_mul_self k]
        simp only [mul_assoc]
      rw [h2]
      exact norm_mul_le _ _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hW l G)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hV k F) (norm_nonneg _)
  have hlim : Tendsto (fun G : Finset L ↦ ∑ l' ∈ F, g l' *
      ‖labelCut ℓ l' * V * ∑ k ∈ G, labelCut ℓ k * W * labelCut ℓ l‖) atTop
      (𝓝 (∑ l' ∈ F, g l' * ‖labelCut ℓ l' * V * (W * labelCut ℓ l)‖)) := by
    rw [← htsum]
    exact tendsto_finsetSum _ fun l' _ ↦
      ((Tendsto.const_mul (labelCut ℓ l' * V) hsum.hasSum).norm.const_mul (g l'))
  refine le_trans (le_of_eq ?_) (le_of_tendsto' hlim key)
  simp only [mul_assoc]

/-- **A finer labelling**: `V` changes the labels `ℓ₁ = f ∘ ℓ₂` only, that is, the final fine label
is determined by the final coarse label and the initial fine one. -/
theorem refine {L₂ : Type*} {ℓ₂ : X → L₂} {f : L₂ → L} (h : HasColumn (f ∘ ℓ₂) g V w)
    (hg : ∀ l, 0 ≤ g l)
    (hV : ∀ l k k', f k = f k' → labelCut ℓ₂ k * V * labelCut ℓ₂ l ≠ 0 →
      labelCut ℓ₂ k' * V * labelCut ℓ₂ l ≠ 0 → k = k') :
    HasColumn ℓ₂ (g ∘ f) V (w ∘ f) := by
  classical
  intro l F
  have hle : ∀ k, ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖ ≤
      ‖labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)‖ := fun k ↦ by
    have h1 : ∀ k, labelCut ℓ₂ k * labelCut (f ∘ ℓ₂) (f k) = labelCut ℓ₂ k ∧
        labelCut (f ∘ ℓ₂) (f k) * labelCut ℓ₂ k = labelCut ℓ₂ k := fun k ↦ by
      constructor <;> refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
      · change labelCut ℓ₂ k (labelCut (f ∘ ℓ₂) (f k) ψ) x = _
        simp only [labelCut_apply, Function.comp]
        by_cases hx : ℓ₂ x = k <;> simp [hx]
      · change labelCut (f ∘ ℓ₂) (f k) (labelCut ℓ₂ k ψ) x = _
        simp only [labelCut_apply, Function.comp]
        by_cases hx : ℓ₂ x = k <;> simp [hx]
    have h2 : labelCut ℓ₂ k * V * labelCut ℓ₂ l = labelCut ℓ₂ k *
        (labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)) * labelCut ℓ₂ l := by
      conv_lhs => rw [← (h1 k).1, ← (h1 l).2]
      simp only [mul_assoc]
    rw [h2]
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_labelCut_le _)
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_labelCut_le _)
  let F' : Finset L₂ := F.filter fun k : L₂ ↦ labelCut ℓ₂ k * V * labelCut ℓ₂ l ≠ 0
  have hinj : Set.InjOn f F' := fun k hk k' hk' hf ↦
    hV l k k' hf (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hk').2
  calc ∑ k ∈ F, (g ∘ f) k * ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖
      = ∑ k ∈ F', (g ∘ f) k * ‖labelCut ℓ₂ k * V * labelCut ℓ₂ l‖ := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hk' ↦ ?_).symm
        have h0 : labelCut ℓ₂ k * V * labelCut ℓ₂ l = 0 :=
          by_contra fun h0 ↦ hk' (Finset.mem_filter.2 ⟨hk, h0⟩)
        rw [h0, norm_zero, mul_zero]
    _ ≤ ∑ k ∈ F', g (f k) * ‖labelCut (f ∘ ℓ₂) (f k) * V * labelCut (f ∘ ℓ₂) (f l)‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hg _)
    _ = ∑ j ∈ F'.image f, g j * ‖labelCut (f ∘ ℓ₂) j * V * labelCut (f ∘ ℓ₂) (f l)‖ :=
        (Finset.sum_image (f := fun j ↦
          g j * ‖labelCut (f ∘ ℓ₂) j * V * labelCut (f ∘ ℓ₂) (f l)‖) hinj).symm
    _ ≤ w (f l) := h (f l) _

end HasColumn

end LGT

end
