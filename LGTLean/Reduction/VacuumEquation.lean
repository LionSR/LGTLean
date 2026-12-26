/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumCreator

/-!
# The linear equation of a block-diagonalization above one of several vacua

Let `p` be a configuration, `K_Z` creators from `p` on the sets `Z`, and `V_Y` local operators that
vanish on `p`. This file solves the equation

`(change of the energy) O_Z + ∑_{X ∪ Y = Z} V_Y O_X P_Z = K_Z`

for creators `O_Z` from `p`, where `P_Z` is the projection on `p` inside `Z`, in the same
exponentially weighted norm (`LGT.PatternGap.exists_linear_solutionAt`). It generalizes
`LGT.PatternGap.exists_linear_solution` in three ways.

* The energies are measured from `p` by the sum of their changes (`LGT.PatternGap.excess`). Some of
  the energies can decrease, so that the change of the whole energy can be smaller than the excess;
  it is supposed to be at least half of it, for the configurations that the operators in `𝒞_X`
  reach from `p`.
* The operators `V_Y` are bounded by `v_Y` times the excess **plus a constant** `w_Y`. The second
  part is not paid by the energy: it costs the number `|X|` of the places where it meets a creator.
  It is allowed if the equation is restricted to a class `Sm` of small sets with
  `|X| (∑_{Y ∋ e} w_Y) ≤ q J`.
* The configurations without excitation inside `X` are given by a set `Λ X` of labels, which can
  contain other vacua than `p` and can depend on the size of `X`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

/-! ### The count -/

section Count

variable {𝔼 B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {I : B → Finset 𝔼}
  {Sm : Finset 𝔼 → Prop} {J : ℝ}

open Classical in
/-- The size of the terms `V_Y O_X P_Z` with `X ∪ Y = Z`, for sets that meet and a small `Z`. -/
def linearSizeAt (I : B → Finset 𝔼) (Sm : Finset 𝔼 → Prop) (J : ℝ) (v w : Finset 𝔼 → ℝ)
    (t : Finset 𝔼 → B → ℝ) (Z : Finset 𝔼) : ℝ :=
  ∑ X, ∑ Y, if X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z then
    v Y * ∑ b with I b ⊆ X ∩ Y, t X b + w Y * ((∑ b, t X b) / J) else 0

/-- **The count without a loss of the exponential weight.** -/
theorem sum_linearSizeAt_le {v w : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} {κ a a' n W q w₁ : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 < J) (hI : ∀ b, (I b).Nonempty) (hv : ∀ Y, 0 ≤ v Y) (hw : ∀ Y, 0 ≤ w Y)
    (ht : ∀ X b, 0 ≤ t X b)
    (ha : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * v Y ≤ a)
    (ha' : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * (Y.card * v Y) ≤ a')
    (hn : ∀ e, ∑ X with e ∈ X, Real.exp (κ * X.card) * ∑ b, t X b ≤ n) (ha0 : 0 ≤ a) (hn0 : 0 ≤ n)
    (hq0 : 0 ≤ q) (hW : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * w Y ≤ W)
    (hq : ∀ X, Sm X → X.card * W ≤ q * J)
    (hw₁ : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * (Y.card * w Y) ≤ w₁ * J)
    (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X) (e : 𝔼) :
    ∑ Z with e ∈ Z, Real.exp (κ * Z.card) * linearSizeAt I Sm J v w t Z ≤
      (a + a' + q + w₁) * n := by
  classical
  let E : Finset 𝔼 → ℝ := fun X ↦ Real.exp (κ * X.card)
  have hE : ∀ X, 0 < E X := fun X ↦ Real.exp_pos _
  have hEu : ∀ X Y, E (X ∪ Y) ≤ E X * E Y := fun X Y ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le X Y) hκ
  let τ : Finset 𝔼 → ℝ := fun X ↦ ∑ b, t X b
  have hτ : ∀ X, 0 ≤ τ X := fun X ↦ Finset.sum_nonneg fun b _ ↦ ht X b
  -- the second part of the size
  let r : Finset 𝔼 → ℝ := fun Z ↦ ∑ X, ∑ Y,
    if X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z then w Y * (τ X / J) else 0
  have hsplit : ∀ Z, linearSizeAt I Sm J v w t Z ≤ linearSize I v t Z + r Z := fun Z ↦ by
    simp only [linearSizeAt, linearSize, r, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ ?_
    have h0 : 0 ≤ v Y * ∑ b with I b ⊆ X ∩ Y, t X b :=
      mul_nonneg (hv Y) (Finset.sum_nonneg fun b _ ↦ ht X b)
    by_cases h1 : X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1.1]
    · rw [ite_eq_right h1, ite_eq_right h1, add_zero]
      split_ifs
      exacts [h0, le_rfl]
  -- the count of the second part
  have hr : ∑ Z with e ∈ Z, E Z * r Z ≤ (q + w₁) * n := by
    let c : Finset 𝔼 → Finset 𝔼 → ℝ := fun X Y ↦ E X * E Y * (w Y * (τ X / J))
    have hc : ∀ X Y, 0 ≤ c X Y := fun X Y ↦
      mul_nonneg (mul_pos (hE X) (hE Y)).le (mul_nonneg (hw Y) (div_nonneg (hτ X) hJ.le))
    have h1 : ∑ Z with e ∈ Z, E Z * r Z ≤
        ∑ X, ∑ Y, ((if e ∈ X ∧ (X ∩ Y).Nonempty ∧ Sm X then c X Y else 0) +
          if e ∈ Y ∧ (X ∩ Y).Nonempty then c X Y else 0) := by
      simp only [r, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Y _ ↦ ?_
      have h0 : 0 ≤ (if e ∈ X ∧ (X ∩ Y).Nonempty ∧ Sm X then c X Y else 0) +
          if e ∈ Y ∧ (X ∩ Y).Nonempty then c X Y else 0 := by
        have := hc X Y
        split_ifs <;> linarith
      have h2 : ∀ Z, (E Z * if X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z then w Y * (τ X / J) else 0) =
          if X ∪ Y = Z then (if (X ∩ Y).Nonempty ∧ Sm Z then E Z * (w Y * (τ X / J)) else 0)
            else 0 := fun Z ↦ by
        by_cases h3 : X ∪ Y = Z <;> simp [h3]
      simp only [h2]
      rw [Finset.sum_ite_eq]
      by_cases he : X ∪ Y ∈ Finset.univ.filter fun Z ↦ e ∈ Z
      swap
      · rw [ite_eq_right he]; exact h0
      rw [ite_eq_left he]
      by_cases h3 : (X ∩ Y).Nonempty ∧ Sm (X ∪ Y)
      swap
      · rw [ite_eq_right h3]; exact h0
      rw [ite_eq_left h3]
      have h4 : E (X ∪ Y) * (w Y * (τ X / J)) ≤ c X Y :=
        mul_le_mul_of_nonneg_right (hEu X Y) (mul_nonneg (hw Y) (div_nonneg (hτ X) hJ.le))
      have h5 := hSm X _ Finset.subset_union_left h3.2
      have h6 := hc X Y
      rcases Finset.mem_union.1 (Finset.mem_filter.1 he).2 with hX | hY
      · rw [ite_eq_left ⟨hX, h3.1, h5⟩]
        split_ifs <;> linarith
      · rw [ite_eq_left (show e ∈ Y ∧ (X ∩ Y).Nonempty from ⟨hY, h3.1⟩)]
        split_ifs <;> linarith
    refine h1.trans ?_
    simp only [Finset.sum_add_distrib]
    rw [add_mul]
    -- the number of the places is bounded by the number of the sites
    have hmeet : ∀ (X : Finset 𝔼) (f : Finset 𝔼 → ℝ), (∀ Y, 0 ≤ f Y) →
        ∑ Y, (if (X ∩ Y).Nonempty then f Y else 0) ≤ ∑ e' ∈ X, ∑ Y with e' ∈ Y, f Y := by
      intro X f hf
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun Y _ ↦ ?_
      have h0 : ∀ e' ∈ X, 0 ≤ if e' ∈ Y then f Y else 0 := fun e' _ ↦ by
        split_ifs
        exacts [hf Y, le_rfl]
      split_ifs with h3
      · obtain ⟨e', he'⟩ := h3
        refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_inter.1 he').1)
        rw [ite_eq_left (Finset.mem_inter.1 he').2]
      · exact Finset.sum_nonneg h0
    refine add_le_add ?_ ?_
    · calc ∑ X, ∑ Y, (if e ∈ X ∧ (X ∩ Y).Nonempty ∧ Sm X then c X Y else 0)
          ≤ ∑ X, if e ∈ X then q * (E X * τ X) else 0 := by
            refine Finset.sum_le_sum fun X _ ↦ ?_
            by_cases hX : e ∈ X ∧ Sm X
            · have h2 : ∀ Y, (if e ∈ X ∧ (X ∩ Y).Nonempty ∧ Sm X then c X Y else 0) =
                  E X * τ X / J * if (X ∩ Y).Nonempty then E Y * w Y else 0 := fun Y ↦ by
                by_cases h3 : (X ∩ Y).Nonempty
                · rw [ite_eq_left ⟨hX.1, h3, hX.2⟩, ite_eq_left h3]
                  simp only [c]; ring
                · rw [ite_eq_right fun h4 ↦ h3 h4.2.1, ite_eq_right h3, mul_zero]
              simp only [h2]
              rw [← Finset.mul_sum, ite_eq_left hX.1]
              have h4 := (hmeet X (fun Y ↦ E Y * w Y) fun Y ↦ mul_nonneg (hE Y).le (hw Y)).trans
                ((Finset.sum_le_card_nsmul _ _ W fun e' _ ↦ hW e').trans_eq (nsmul_eq_mul _ _))
              have h5 : 0 ≤ E X * τ X / J := div_nonneg (mul_nonneg (hE X).le (hτ X)) hJ.le
              refine (mul_le_mul_of_nonneg_left (h4.trans (hq X hX.2)) h5).trans (le_of_eq ?_)
              field_simp
            · by_cases h3 : e ∈ X
              · -- a set that is not small does not occur
                rw [ite_eq_left h3]
                have h6 : ∀ Y, (if e ∈ X ∧ (X ∩ Y).Nonempty ∧ Sm X then c X Y else 0) = 0 :=
                  fun Y ↦ ite_eq_right fun h4 ↦ hX ⟨h4.1, h4.2.2⟩
                simp only [h6, Finset.sum_const_zero]
                exact mul_nonneg hq0 (mul_nonneg (hE X).le (hτ X))
              · rw [ite_eq_right h3]
                exact (Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h4 ↦ h3 h4.1).le
        _ = q * ∑ X with e ∈ X, E X * τ X := by rw [← Finset.sum_filter, Finset.mul_sum]
        _ ≤ q * n := mul_le_mul_of_nonneg_left (hn e) hq0
    · calc ∑ X, ∑ Y, (if e ∈ Y ∧ (X ∩ Y).Nonempty then c X Y else 0)
          ≤ ∑ Y, if e ∈ Y then E Y * (Y.card * w Y) * (n / J) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun Y _ ↦ ?_
            by_cases hY : e ∈ Y
            · have h2 : ∀ X, (if e ∈ Y ∧ (X ∩ Y).Nonempty then c X Y else 0) =
                  E Y * w Y / J * if (Y ∩ X).Nonempty then E X * τ X else 0 := fun X ↦ by
                rw [Finset.inter_comm Y X]
                by_cases h3 : (X ∩ Y).Nonempty
                · rw [ite_eq_left ⟨hY, h3⟩, ite_eq_left h3]
                  simp only [c]; ring
                · rw [ite_eq_right fun h4 ↦ h3 h4.2, ite_eq_right h3, mul_zero]
              simp only [h2]
              rw [← Finset.mul_sum, ite_eq_left hY]
              have h4 := (hmeet Y (fun X ↦ E X * τ X) fun X ↦ mul_nonneg (hE X).le (hτ X)).trans
                ((Finset.sum_le_card_nsmul _ _ n fun e' _ ↦ hn e').trans_eq (nsmul_eq_mul _ _))
              have h5 : 0 ≤ E Y * w Y / J := div_nonneg (mul_nonneg (hE Y).le (hw Y)) hJ.le
              exact (mul_le_mul_of_nonneg_left h4 h5).trans (le_of_eq (by ring))
            · rw [ite_eq_right hY]
              exact (Finset.sum_eq_zero fun X _ ↦ ite_eq_right fun h4 ↦ hY h4.1).le
        _ = (∑ Y with e ∈ Y, E Y * (Y.card * w Y)) * (n / J) := by
            rw [← Finset.sum_filter, Finset.sum_mul]
        _ ≤ w₁ * J * (n / J) := mul_le_mul_of_nonneg_right (hw₁ e) (div_nonneg hn0 hJ.le)
        _ = w₁ * n := by field_simp
  calc ∑ Z with e ∈ Z, E Z * linearSizeAt I Sm J v w t Z
      ≤ ∑ Z with e ∈ Z, (E Z * linearSize I v t Z + E Z * r Z) :=
        Finset.sum_le_sum fun Z _ ↦ by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hsplit Z) (hE Z).le
    _ ≤ (a + a') * n + (q + w₁) * n := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (sum_linearSize_le hκ hI hv ht ha ha' hn ha0 hn0 e) hr
    _ = _ := by ring

end Count

/-! ### The terms -/

section Solution

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] [Fintype 𝔼] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {p : 𝔼 → κ} {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)} {J : ℝ}
  {ω : B → ℝ}

open Classical in
/-- The sum of the terms `V_Y O_X P_Z` with `X ∪ Y = Z`, for sets that meet and a small `Z`. -/
def linearTermAt (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (p : 𝔼 → κ) (Sm : Finset 𝔼 → Prop)
    (V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ X, ∑ Y, if X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z then V Y * O X * vacCut h I p Z else 0

omit [Fintype B] in
theorem linearTermAt_mul_vacCut
    (V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    linearTermAt h I p Sm V O Z * vacCut h I p Z = linearTermAt h I p Sm V O Z := by
  rw [linearTermAt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [mul_assoc, vacCut_mul_self]
  · exact zero_mul _

omit [Fintype B] in
/-- The terms do not lead to low configurations. -/
theorem lowCut_mul_linearTermAt {V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hΛV : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * A = 0 → lowCut h I Λ (X ∪ Y) * (V Y * A) = 0)
    (hO : ∀ X, lowCut h I Λ X * O X = 0) (Z : Finset 𝔼) :
    lowCut h I Λ Z * linearTermAt h I p Sm V O Z = 0 := by
  rw [linearTermAt, Finset.mul_sum]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  split_ifs with h0
  · obtain ⟨rfl, h2, h1⟩ := h0
    rw [← mul_assoc, hΛV X Y h2 h1 _ (hO X), zero_mul]
  · exact mul_zero _

/-- The size of the sum of the terms. -/
theorem hasColumn_linearTermAt {V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v w : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} (hJ : 0 < J)
    (hVa : ∀ Y, IsAdmissible h I Y (V Y)) (hv0 : ∀ Y, 0 ≤ v Y) (hw0 : ∀ Y, 0 ≤ w Y)
    (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X)
    (hv : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (V Y) fun l ↦
      v Y * excess ω h I p Y l + w Y)
    (hΛ : ∀ X x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I p X (energyLabel h I X x))
    (hO : ∀ X, IsCreatorAt ω h I p X (O X) (t X)) (hΛO : ∀ X, lowCut h I Λ X * O X = 0)
    (Z : Finset 𝔼) : HasColumn (energyLabel h I Z) 1 (linearTermAt h I p Sm V O Z)
      fun _ ↦ linearSizeAt I Sm J v w t Z := by
  refine HasColumn.sum (fun _ ↦ zero_le_one) _ fun X _ ↦
    HasColumn.sum (fun _ ↦ zero_le_one) _ fun Y _ ↦ ?_
  by_cases h1 : X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z
  · simp only [ite_eq_left h1]
    obtain ⟨rfl, -, h2⟩ := h1
    exact (hO X).hasColumn_mul ((hO X).one_column (hΛO X) hJ (hΛ X)) (hVa Y) (hv0 Y) (hw0 Y)
      (hv Y (hSm Y _ Finset.subset_union_right h2))
  · simp only [ite_eq_right h1]
    exact HasColumn.zero fun _ ↦ le_rfl

/-- **The solution of the linear equation above one vacuum, in the same norm.** `𝒞_Z` are closed
spaces of admissible operators that contain the terms of the equation. The sets in `Sm` are the
small ones; the equation contains the interaction for a small union only. The part `w` of the
interaction that is not bounded by the excess is small compared with `J / |X|` for small `X`. -/
theorem exists_linear_solutionAt {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v w k : Finset 𝔼 → ℝ} {c a a' n W q w₁ : ℝ} (hc : 0 ≤ c) (hJ : 0 < J)
    (hI : ∀ b, (I b).Nonempty) (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X)
    (hΛ : ∀ X x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I p X (energyLabel h I X x))
    (hVa : ∀ Y, IsAdmissible h I Y (V Y)) (hv0 : ∀ Y, 0 ≤ v Y) (hw0 : ∀ Y, 0 ≤ w Y)
    (hv : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (V Y) fun l ↦
      v Y * excess ω h I p Y l + w Y)
    (hΛV : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * A = 0 → lowCut h I Λ (X ∪ Y) * (V Y * A) = 0)
    (ha : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * v Y ≤ a)
    (ha' : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * (Y.card * v Y) ≤ a') (ha0 : 0 ≤ a)
    (hW : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * w Y ≤ W) (hq0 : 0 ≤ q)
    (hq : ∀ X, Sm X → X.card * W ≤ q * J)
    (hw₁ : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * (Y.card * w Y) ≤ w₁ * J)
    (haa : a + a' + q + w₁ ≤ 1 / 4)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hch : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I p X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ X → excess ω h I p X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X p)))
    (h𝒞 : ∀ Z, IsClosed (𝒞 Z : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)))
    (h𝒞a : ∀ Z, ∀ A ∈ 𝒞 Z, IsAdmissible h I Z A)
    (h𝒞R : ∀ Z, ∀ A ∈ 𝒞 Z, invChange ω h I p Z J hJ * A ∈ 𝒞 Z)
    (h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, V Y * A * vacCut h I p (X ∪ Y) ∈ 𝒞 (X ∪ Y))
    (hK𝒞 : ∀ Z, K Z ∈ 𝒞 Z) (hKP : ∀ Z, K Z * vacCut h I p Z = K Z)
    (hPK : ∀ Z, lowCut h I Λ Z * K Z = 0)
    (hk : ∀ Z, HasColumn (energyLabel h I Z) 1 (K Z) fun _ ↦ k Z)
    (hn : ∀ e, ∑ Z with e ∈ Z, Real.exp (c * Z.card) * k Z ≤ n) (hn0 : 0 ≤ n) :
    ∃ (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → B → ℝ),
      (∀ X, O X ∈ 𝒞 X) ∧ (∀ X, IsCreatorAt ω h I p X (O X) (t X)) ∧
      (∀ X, lowCut h I Λ X * O X = 0) ∧
      (∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 4 * n) ∧
      (∀ Z, O Z = invChange ω h I p Z J hJ * (K Z - linearTermAt h I p Sm V O Z)) ∧
      ∀ Z, lowCut h I Λ Z * (K Z - linearTermAt h I p Sm V O Z) = 0 := by
  classical
  let R := fun Z ↦ invChange ω h I p Z J hJ
  -- the inverse of the excess does not lead to low configurations
  have hPR : ∀ Z (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), lowCut h I Λ Z * A = 0 →
      lowCut h I Λ Z * (R Z * A) = 0 := fun Z A hA ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change lowCut h I Λ Z (invChange ω h I p Z J hJ (A ψ)) x = 0
    by_cases hx : energyLabel h I Z x ∈ Λ Z
    · have h1 := congrArg (fun T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ T ψ x) hA
      change lowCut h I Λ Z (A ψ) x = 0 at h1
      rw [lowCut_apply_of_mem hx] at h1
      rw [lowCut_apply_of_mem hx, invChange_apply, h1, mul_zero]
    · exact lowCut_apply_of_notMem hx _
  have hLT : ∀ O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, (∀ X, lowCut h I Λ X * O X = 0) →
      ∀ Z, lowCut h I Λ Z * linearTermAt h I p Sm V O Z = 0 := fun O hO Z ↦
    lowCut_mul_linearTermAt hΛV hO Z
  -- the good families
  let Good : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) × (Finset 𝔼 → B → ℝ) → Prop := fun g ↦
    (∀ X, g.1 X ∈ 𝒞 X) ∧ (∀ X, IsCreatorAt ω h I p X (g.1 X) (g.2 X)) ∧
      ∀ X, lowCut h I Λ X * g.1 X = 0
  -- the beginning
  have h0 : ∃ g, Good g ∧ (∀ X, g.1 X = R X * K X) ∧ ∀ X, ∑ b, g.2 X b ≤ 2 * k X := by
    have h1 : ∀ X, ∃ t, IsCreatorAt ω h I p X (R X * K X) t ∧ ∑ b, t b ≤ 2 * k X := fun X ↦
      exists_sizesAt (h𝒞a X _ (h𝒞R X _ (hK𝒞 X))) (by rw [mul_assoc, hKP])
        (hasColumn_invChange_mul hJ (hPK X) (hch X _ (hK𝒞 X) (hKP X)) (hk X))
    choose t ht htk using h1
    exact ⟨(fun X ↦ R X * K X, t), ⟨fun X ↦ h𝒞R X _ (hK𝒞 X), ht, fun X ↦ hPR X _ (hPK X)⟩,
      fun _ ↦ rfl, htk⟩
  -- the step
  have hstep : ∀ g, Good g → ∃ g', Good g' ∧
      (∀ X, g'.1 X = -(R X * linearTermAt h I p Sm V g.1 X)) ∧
      ∀ X, ∑ b, g'.2 X b ≤ 2 * linearSizeAt I Sm J v w g.2 X := by
    rintro ⟨O, t⟩ ⟨hO1, hO2, hO3⟩
    have hcol := hasColumn_linearTermAt hJ hVa hv0 hw0 hSm hv hΛ hO2 hO3
    have hmem : ∀ Z, linearTermAt h I p Sm V O Z ∈ 𝒞 Z := fun Z ↦ by
      refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
      split_ifs with h1
      · obtain ⟨rfl, h2, -⟩ := h1
        exact h𝒞V X Y h2 _ (hO1 X)
      · exact Submodule.zero_mem _
    have hTP := linearTermAt_mul_vacCut (h := h) (I := I) (p := p) (Sm := Sm) V O
    have h1 : ∀ X, ∃ t', IsCreatorAt ω h I p X (-(R X * linearTermAt h I p Sm V O X)) t' ∧
        ∑ b, t' b ≤ 2 * linearSizeAt I Sm J v w t X := fun X ↦ by
      refine exists_sizesAt (h𝒞a X _ (Submodule.neg_mem _ (h𝒞R X _ (hmem X))))
        (by rw [neg_mul, mul_assoc, hTP]) fun l F ↦ ?_
      simpa only [mul_neg, neg_mul, norm_neg] using
        hasColumn_invChange_mul hJ (hLT O hO3 X) (hch X _ (hmem X) (hTP X)) (hcol X) l F
    choose t' ht' htk using h1
    exact ⟨(fun X ↦ -(R X * linearTermAt h I p Sm V O X), t'),
      ⟨fun X ↦ Submodule.neg_mem _ (h𝒞R X _ (hmem X)), ht', fun X ↦ by
        rw [mul_neg, hPR X _ (hLT O hO3 X), neg_zero]⟩, fun _ ↦ rfl, htk⟩
  -- the sequence
  obtain ⟨f₀, hf₀, hf₀K, hf₀k⟩ := h0
  choose! next hnext using hstep
  let f : ℕ → _ := fun j ↦ next^[j] f₀
  have hfS : ∀ j, f (j + 1) = next (f j) := fun j ↦ Function.iterate_succ_apply' next j f₀
  have hgood : ∀ j, Good (f j) := fun j ↦ by
    induction j with
    | zero => exact hf₀
    | succ j ih => rw [hfS]; exact (hnext _ ih).1
  have ht0 : ∀ j X b, 0 ≤ (f j).2 X b := fun j X b ↦ ((hgood j).2.1 X).nonneg b
  have hsize : ∀ j e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, (f j).2 X b ≤
      (1 / 2) ^ j * (2 * n) := fun j ↦ by
    have htwo : ∀ (g : Finset 𝔼 → ℝ) e, ∑ X with e ∈ X, Real.exp (c * X.card) * (2 * g X) =
        2 * ∑ X with e ∈ X, Real.exp (c * X.card) * g X := fun g e ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    induction j with
    | zero =>
      intro e
      rw [pow_zero, one_mul]
      refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hf₀k X)
        (Real.exp_pos _).le).trans ?_
      rw [htwo]
      exact mul_le_mul_of_nonneg_left (hn e) zero_le_two
    | succ j ih =>
      intro e
      have h1 := sum_linearSizeAt_le hc hJ hI hv0 hw0 (ht0 j) ha ha' ih ha0 (by positivity)
        hq0 hW hq hw₁ hSm e
      rw [hfS]
      refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left ((hnext _ (hgood j)).2.2 X)
        (Real.exp_pos _).le).trans ?_
      rw [htwo]
      refine (mul_le_mul_of_nonneg_left h1 zero_le_two).trans ?_
      have h2 : (0 : ℝ) ≤ (1 / 2) ^ j * (2 * n) := by positivity
      have h3 := mul_le_mul_of_nonneg_right haa h2
      refine (mul_le_mul_of_nonneg_left h3 zero_le_two).trans (le_of_eq (by ring))
  -- the sizes of the terms decay
  have hsum0 : ∀ j X, 0 ≤ ∑ b, (f j).2 X b := fun j X ↦ Finset.sum_nonneg fun b _ ↦ ht0 j X b
  have hdecay : ∀ X, ∃ M, 0 ≤ M ∧ ∀ j, ∑ b, (f j).2 X b ≤ M * (1 / 2) ^ j := fun X ↦ by
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · refine ⟨∑ b, (f 0).2 ∅ b, hsum0 0 ∅, fun j ↦ ?_⟩
      cases j with
      | zero => simp
      | succ j =>
        rw [hfS]
        refine ((hnext _ (hgood j)).2.2 ∅).trans (le_trans (le_of_eq ?_)
          (mul_nonneg (hsum0 0 ∅) (by positivity)))
        refine (mul_eq_zero_of_right 2 ?_)
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h1 ↦ ?_
        have h2 := h1.2.1.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
        rw [h1.1] at h2
        exact Finset.not_nonempty_empty h2
    · refine ⟨2 * n, by positivity, fun j ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun X : Finset 𝔼 ↦
        Real.exp (c * X.card) * ∑ b, (f j).2 X b) (fun X _ ↦ mul_nonneg (Real.exp_pos _).le
          (hsum0 j X)) (show X ∈ Finset.univ.filter fun X ↦ e ∈ X from
            Finset.mem_filter.2 ⟨Finset.mem_univ X, he⟩)
      refine le_trans ?_ ((h1.trans (hsize j e)).trans (le_of_eq (mul_comm _ _)))
      exact le_mul_of_one_le_left (hsum0 j X) (Real.one_le_exp (by positivity))
  have hgeo : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j := summable_geometric_two
  have hsumO : ∀ X, Summable fun j ↦ (f j).1 X := fun X ↦ by
    obtain ⟨M, -, hM⟩ := hdecay X
    refine Summable.of_norm_bounded (g := fun j ↦ M / J * (1 / 2) ^ j) (hgeo.mul_left _) fun j ↦ ?_
    have h1 := (((hgood j).2.1 X).one_column ((hgood j).2.2 X) hJ (hΛ X)).norm_le
      (l := energyLabel h I X p) ((hgood j).2.1 X).mul_vac
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hM j) hJ.le
  have hsumt : ∀ X b, Summable fun j ↦ (f j).2 X b := fun X b ↦ by
    obtain ⟨M, -, hM⟩ := hdecay X
    refine Summable.of_nonneg_of_le (fun j ↦ ht0 j X b) (fun j ↦ ?_) (hgeo.mul_left M)
    exact (Finset.single_le_sum (fun b _ ↦ ht0 j X b) (Finset.mem_univ b)).trans (hM j)
  let O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦ ∑' j, (f j).1 X
  let t : Finset 𝔼 → B → ℝ := fun X b ↦ ∑' j, (f j).2 X b
  have hO : ∀ X, HasSum (fun j ↦ (f j).1 X) (O X) := fun X ↦ (hsumO X).hasSum
  have hmem : ∀ X, O X ∈ 𝒞 X := fun X ↦
    (h𝒞 X).mem_of_tendsto (hO X) (Eventually.of_forall fun s ↦
      Submodule.sum_mem _ fun j _ ↦ (hgood j).1 X)
  have hPO : ∀ X, lowCut h I Λ X * O X = 0 := fun X ↦ by
    refine ((hO X).mul_left (lowCut h I Λ X)).unique ?_
    simp only [fun j ↦ (hgood j).2.2 X]
    exact hasSum_zero
  -- the equation
  have heq : ∀ Z, O Z = R Z * (K Z - linearTermAt h I p Sm V O Z) := fun Z ↦ by
    have h1 : HasSum (fun j ↦ linearTermAt h I p Sm V (f j).1 Z) (linearTermAt h I p Sm V O Z) := by
      refine hasSum_sum fun X _ ↦ hasSum_sum fun Y _ ↦ ?_
      by_cases h2 : X ∪ Y = Z ∧ (X ∩ Y).Nonempty ∧ Sm Z
      · simp only [ite_eq_left h2]
        exact ((hO X).mul_left (V Y)).mul_right (vacCut h I p Z)
      · simp only [ite_eq_right h2]
        exact hasSum_zero
    have h2 : HasSum (fun j ↦ (f (j + 1)).1 Z) (-(R Z * linearTermAt h I p Sm V O Z)) := by
      have h3 := (h1.mul_left (R Z)).neg
      refine h3.congr_fun fun j ↦ ?_
      rw [hfS]
      exact (hnext _ (hgood j)).2.1 Z
    have h3 := (hasSum_nat_add_iff' (f := fun j ↦ (f j).1 Z) 1).2 (hO Z)
    have h4 := h3.unique h2
    rw [Finset.sum_range_one] at h4
    have h5 : (f 0).1 Z = R Z * K Z := hf₀K Z
    rw [h5] at h4
    rw [mul_sub, sub_eq_add_neg, ← h4]
    abel
  refine ⟨O, t, hmem, fun X ↦ ⟨h𝒞a X _ (hmem X), ?_, fun b ↦ ?_⟩, hPO, fun e ↦ ?_, heq, fun Z ↦ ?_⟩
  · refine ((hO X).mul_right (vacCut h I p X)).unique ?_
    simp only [fun j ↦ ((hgood j).2.1 X).mul_vac]
    exact hO X
  · refine HasColumn.of_tendsto (F := atTop) (V := fun s : Finset ℕ ↦ ∑ j ∈ s, (f j).1 X)
      (W := fun s _ ↦ ∑ j ∈ s, (f j).2 X b) (fun s ↦ ?_) (hO X) fun _ ↦ (hsumt X b).hasSum
    exact HasColumn.sum (fun _ ↦ excessAt_nonneg _ b) s fun j _ ↦ ((hgood j).2.1 X).column b
  · have h1 : HasSum (fun j ↦ ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, (f j).2 X b)
        (∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b) :=
      hasSum_sum fun X _ ↦ (hasSum_sum fun b _ ↦ (hsumt X b).hasSum).mul_left _
    have h2 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (2 * n)) (4 * n) := by
      have h3 := hasSum_geometric_two.mul_right (2 * n)
      rwa [show 2 * (2 * n) = 4 * n by ring] at h3
    exact hasSum_le (fun j ↦ hsize j e) h1 h2
  · rw [mul_sub, hPK, hLT _ hPO, sub_zero]

/-- **The solution of the linear equation is unique**: under the hypotheses of
`LGT.PatternGap.exists_linear_solutionAt` a family of creators with finite sizes that solves the
homogeneous equation is zero. -/
theorem linear_solutionAt_unique {V D : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v w : Finset 𝔼 → ℝ} {c a a' n W q w₁ : ℝ} (hc : 0 ≤ c) (hJ : 0 < J)
    (hI : ∀ b, (I b).Nonempty) (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X)
    (hΛ : ∀ X x, energyLabel h I X x ∉ Λ X → J ≤ excess ω h I p X (energyLabel h I X x))
    (hVa : ∀ Y, IsAdmissible h I Y (V Y)) (hv0 : ∀ Y, 0 ≤ v Y) (hw0 : ∀ Y, 0 ≤ w Y)
    (hv : ∀ Y, Sm Y → HasColumn (energyLabel h I Y) 1 (V Y) fun l ↦
      v Y * excess ω h I p Y l + w Y)
    (hΛV : ∀ X Y, (X ∩ Y).Nonempty → Sm (X ∪ Y) → ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      lowCut h I Λ X * A = 0 → lowCut h I Λ (X ∪ Y) * (V Y * A) = 0)
    (ha : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * v Y ≤ a)
    (ha' : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * (Y.card * v Y) ≤ a') (ha0 : 0 ≤ a)
    (hW : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * w Y ≤ W) (hq0 : 0 ≤ q)
    (hq : ∀ X, Sm X → X.card * W ≤ q * J)
    (hw₁ : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * (Y.card * w Y) ≤ w₁ * J)
    (haa : a + a' + q + w₁ ≤ 1 / 4)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hch : ∀ X, ∀ A ∈ 𝒞 X, A * vacCut h I p X = A → ∀ ψ x, A ψ x ≠ 0 →
      energyLabel h I X x ∉ Λ X → excess ω h I p X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X p)))
    (h𝒞 : ∀ Z, IsClosed (𝒞 Z : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)))
    (h𝒞a : ∀ Z, ∀ A ∈ 𝒞 Z, IsAdmissible h I Z A)
    (h𝒞R : ∀ Z, ∀ A ∈ 𝒞 Z, invChange ω h I p Z J hJ * A ∈ 𝒞 Z)
    (h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, V Y * A * vacCut h I p (X ∪ Y) ∈ 𝒞 (X ∪ Y))
    {t₀ : Finset 𝔼 → B → ℝ} (hn0 : 0 ≤ n) (hD𝒞 : ∀ X, D X ∈ 𝒞 X)
    (hD : ∀ X, IsCreatorAt ω h I p X (D X) (t₀ X)) (hΛD : ∀ X, lowCut h I Λ X * D X = 0)
    (hDw : ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t₀ X b ≤ n)
    (heq : ∀ Z, D Z = -(invChange ω h I p Z J hJ * linearTermAt h I p Sm V D Z)) (X : Finset 𝔼) :
    D X = 0 := by
  classical
  have hLT : ∀ Z, lowCut h I Λ Z * linearTermAt h I p Sm V D Z = 0 :=
    lowCut_mul_linearTermAt hΛV hΛD
  have hmem : ∀ Z, linearTermAt h I p Sm V D Z ∈ 𝒞 Z := fun Z ↦ by
    refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
    split_ifs with h1
    · obtain ⟨rfl, h2, -⟩ := h1
      exact h𝒞V X Y h2 _ (hD𝒞 X)
    · exact Submodule.zero_mem _
  -- the sizes can be halved again and again
  have key : ∀ j : ℕ, ∃ t : Finset 𝔼 → B → ℝ, (∀ X, IsCreatorAt ω h I p X (D X) (t X)) ∧
      ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ (1 / 2) ^ j * n := fun j ↦ by
    induction j with
    | zero => exact ⟨t₀, hD, by simpa using hDw⟩
    | succ j ih =>
      obtain ⟨t, ht, htw⟩ := ih
      have hcol := hasColumn_linearTermAt hJ hVa hv0 hw0 hSm hv hΛ ht hΛD
      have h1 : ∀ X, ∃ t', IsCreatorAt ω h I p X (D X) t' ∧
          ∑ b, t' b ≤ 2 * linearSizeAt I Sm J v w t X := fun X ↦ by
        have h2 : D X * vacCut h I p X = D X := (hD X).mul_vac
        refine exists_sizesAt (hD X).admissible h2 fun l F ↦ ?_
        rw [heq X]
        simpa only [mul_neg, neg_mul, norm_neg] using
          hasColumn_invChange_mul hJ (hLT X)
            (hch X _ (hmem X) (linearTermAt_mul_vacCut V D X)) (hcol X) l F
      choose t' ht' htk using h1
      refine ⟨t', ht', fun e ↦ ?_⟩
      have h3 := sum_linearSizeAt_le hc hJ hI hv0 hw0 (fun X b ↦ (ht X).nonneg b) ha ha' htw ha0
        (by positivity) hq0 hW hq hw₁ hSm e
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ j * n := by positivity
      calc _ ≤ ∑ X with e ∈ X, Real.exp (c * X.card) * (2 * linearSizeAt I Sm J v w t X) :=
            Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (htk X) (Real.exp_pos _).le
        _ = 2 * ∑ X with e ∈ X, Real.exp (c * X.card) * linearSizeAt I Sm J v w t X := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun X _ ↦ by ring
        _ ≤ 2 * ((a + a' + q + w₁) * ((1 / 2) ^ j * n)) := mul_le_mul_of_nonneg_left h3 zero_le_two
        _ ≤ 2 * (1 / 4 * ((1 / 2) ^ j * n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haa h4) zero_le_two
        _ = _ := by ring
  rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · have h1 : linearTermAt h I p Sm V D ∅ = 0 := by
      refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h0 ↦ ?_
      have h1 := h0.2.1.mono (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y)))
      rw [h0.1] at h1
      exact Finset.not_nonempty_empty h1
    rw [heq, h1, mul_zero, neg_zero]
  · have h1 : ∀ j : ℕ, ‖D X‖ ≤ (1 / 2 : ℝ) ^ j * (n / J) := fun j ↦ by
      obtain ⟨t, ht, htw⟩ := key j
      have hs0 : ∀ X, 0 ≤ ∑ b, t X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ (ht X).nonneg b
      have h2 := ((ht X).one_column (hΛD X) hJ (hΛ X)).norm_le (l := energyLabel h I X p)
        (ht X).mul_vac
      have h3 := Finset.single_le_sum (f := fun X : Finset 𝔼 ↦
        Real.exp (c * X.card) * ∑ b, t X b) (fun X _ ↦ mul_nonneg (Real.exp_pos _).le (hs0 X))
          (show X ∈ Finset.univ.filter fun X ↦ e ∈ X from
            Finset.mem_filter.2 ⟨Finset.mem_univ X, he⟩)
      have h4 : ∑ b, t X b ≤ (1 / 2) ^ j * n :=
        (le_mul_of_one_le_left (hs0 X) (Real.one_le_exp (by positivity))).trans (h3.trans (htw e))
      calc ‖D X‖ ≤ (∑ b, t X b) / J := h2
        _ ≤ (1 / 2) ^ j * n / J := div_le_div_of_nonneg_right h4 hJ.le
        _ = _ := by ring
    have h2 : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (n / J)) atTop (𝓝 (0 * (n / J))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at h2
    exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)

end Solution

end PatternGap

end LGT

end
