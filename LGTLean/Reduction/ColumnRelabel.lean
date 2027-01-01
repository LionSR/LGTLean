/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColumnBound

/-!
# Column bounds for other labels

Let the configurations have two labels `k` and `ℓ`, each of which is determined by the other
together with a third label `ν` with finitely many values. A bound of the columns of an operator for
the label `k` gives one for the label `ℓ`, with a factor `|W|²` for the number `|W|` of values of
`ν` (`LGT.HasColumn.relabel`).

It is used to pass from the electric energies to the energies that contain the walls between
vertices, where `ν` are the numbers of fermions.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

variable {X L K W : Type*} {ℓ : X → L} {k : X → K} {ν : X → W} {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- A restriction to a set inside a label. -/
theorem cut_mul_labelCut {s : Set X} {a : K} (hs : ∀ x ∈ s, k x = a) :
    cut s * labelCut k a = cut s := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change cut s (labelCut k a ψ) x = cut s ψ x
  by_cases hx : x ∈ s
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, labelCut_apply, ite_eq_left (hs x hx)]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]

theorem labelCut_mul_cut {s : Set X} {a : K} (hs : ∀ x ∈ s, k x = a) :
    labelCut k a * cut s = cut s := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut k a (cut s ψ) x = cut s ψ x
  rw [labelCut_apply]
  split_ifs with hx
  · rfl
  · rw [cut_apply_of_notMem fun h ↦ hx (hs x h)]

/-- The restriction to a label is the sum over the values of a second label. -/
theorem labelCut_eq_sum [Fintype W] (l : L) :
    labelCut ℓ l = ∑ n : W, cut {x | ℓ x = l ∧ ν x = n} := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, labelCut_apply]
  rw [Finset.sum_eq_single (ν x)]
  · by_cases hx : ℓ x = l
    · rw [ite_eq_left hx, cut_apply_of_mem (B := {y | ℓ y = l ∧ ν y = ν x}) ⟨hx, rfl⟩]
    · rw [ite_eq_right hx, cut_apply_of_notMem (B := {y | ℓ y = l ∧ ν y = ν x}) fun h ↦ hx h.1]
  · exact fun n _ hn ↦ cut_apply_of_notMem (B := {y | ℓ y = l ∧ ν y = n}) (fun h ↦ hn h.2.symm) ψ
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Column bounds for other labels.** -/
theorem HasColumn.relabel [Fintype W] {w : K → ℝ} {w' : L → ℝ} (h : HasColumn k 1 V w)
    (h1 : ∀ x y, k x = k y → ν x = ν y → ℓ x = ℓ y) (h2 : ∀ x y, ℓ x = ℓ y → ν x = ν y → k x = k y)
    (hw : ∀ x, w (k x) ≤ w' (ℓ x)) (hw0 : ∀ l, 0 ≤ w' l) :
    HasColumn ℓ 1 V fun l ↦ (Fintype.card W : ℝ) ^ 2 * w' l := by
  classical
  intro l F
  simp only [Pi.one_apply, one_mul]
  let c : L → W → Set X := fun l n ↦ {x | ℓ x = l ∧ ν x = n}
  -- one value of the third label at both ends
  have key : ∀ n n' : W, ∑ l' ∈ F, ‖cut (c l' n') * V * cut (c l n)‖ ≤ w' l := by
    intro n n'
    by_cases hne : (c l n).Nonempty
    swap
    · have h3 : cut (c l n) = 0 := by
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
        exact cut_apply_of_notMem (fun hx ↦ hne ⟨x, hx⟩) ψ
      simp only [h3, mul_zero, norm_zero, Finset.sum_const_zero]
      exact hw0 l
    obtain ⟨x₀, hx₀, hx₀'⟩ := hne
    have h3 : labelCut k (k x₀) * cut (c l n) = cut (c l n) := labelCut_mul_cut fun x hx ↦
      h2 x x₀ (hx.1.trans hx₀.symm) (hx.2.trans hx₀'.symm)
    let G := F.filter fun l' ↦ (c l' n').Nonempty
    have hG : ∀ l' ∈ G, ∃ x, ℓ x = l' ∧ ν x = n' := fun l' hl' ↦ (Finset.mem_filter.1 hl').2
    have : Nonempty X := ⟨x₀⟩
    choose! y hy hy' using hG
    have hinj : Set.InjOn (fun l' ↦ k (y l')) G := fun a ha b hb hab ↦ by
      rw [← hy a ha, ← hy b hb]
      exact h1 _ _ hab ((hy' a ha).trans (hy' b hb).symm)
    calc ∑ l' ∈ F, ‖cut (c l' n') * V * cut (c l n)‖
        = ∑ l' ∈ G, ‖cut (c l' n') * V * cut (c l n)‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          split_ifs with hl'
          · rfl
          · have h4 : cut (c l' n') = 0 := by
              refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
              exact cut_apply_of_notMem (fun hx ↦ hl' ⟨x, hx⟩) ψ
            rw [h4, zero_mul, zero_mul, norm_zero]
      _ ≤ ∑ l' ∈ G, ‖labelCut k (k (y l')) * V * labelCut k (k x₀)‖ := by
          refine Finset.sum_le_sum fun l' hl' ↦ ?_
          have h4 : cut (c l' n') * labelCut k (k (y l')) = cut (c l' n') :=
            cut_mul_labelCut fun x hx ↦
              h2 x _ (hx.1.trans (hy l' hl').symm) (hx.2.trans (hy' l' hl').symm)
          have h5 : cut (c l' n') * V * cut (c l n) =
              cut (c l' n') * (labelCut k (k (y l')) * V * labelCut k (k x₀)) * cut (c l n) := by
            calc _ = (cut (c l' n') * labelCut k (k (y l'))) * V *
                  (labelCut k (k x₀) * cut (c l n)) := by rw [h3, h4]
              _ = _ := by simp only [mul_assoc]
          rw [h5]
          refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
            (norm_cut_le_one _)).trans ((norm_mul_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le_one _))))
      _ = ∑ a ∈ G.image fun l' ↦ k (y l'), ‖labelCut k a * V * labelCut k (k x₀)‖ :=
          (Finset.sum_image (f := fun a ↦ ‖labelCut k a * V * labelCut k (k x₀)‖) hinj).symm
      _ ≤ w (k x₀) := by simpa using h (k x₀) (G.image fun l' ↦ k (y l'))
      _ ≤ w' l := hx₀ ▸ hw x₀
  calc ∑ l' ∈ F, ‖labelCut ℓ l' * V * labelCut ℓ l‖
      ≤ ∑ l' ∈ F, ∑ n' : W, ∑ n : W, ‖cut (c l' n') * V * cut (c l n)‖ := by
        refine Finset.sum_le_sum fun l' _ ↦ ?_
        rw [labelCut_eq_sum (ν := ν) l', labelCut_eq_sum (ν := ν) l, Finset.sum_mul,
          Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' _ ↦ ?_)
        rw [Finset.mul_sum]
        exact norm_sum_le _ _
    _ = ∑ n' : W, ∑ n : W, ∑ l' ∈ F, ‖cut (c l' n') * V * cut (c l n)‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n' _ ↦ Finset.sum_comm
    _ ≤ ∑ _n' : W, ∑ _n : W, w' l :=
        Finset.sum_le_sum fun n' _ ↦ Finset.sum_le_sum fun n _ ↦ key n n'
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end LGT

end
