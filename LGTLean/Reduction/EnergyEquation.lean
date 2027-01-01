/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyCreator

/-!
# The linear equation of the block-diagonalization above patterns

Let `V_Y` be local operators that vanish on the patterns of `Y`, and let `K_Z` be creators. The
equation for creators `O_Z`

`E_Z O_Z + ∑_{X ∪ Y = Z} V_Y O_X P_Z = K_Z`

has a solution if the `V_Y` are small relative to the energies
(`LGT.PatternGap.exists_linear_solution`). The bound is **in the same norm with the same exponential
weight** as that of `K`: the number of the places where the `V_Y` act is paid by the energy that
`O_X` has created, and not by a part of the weight.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

/-! ### Limits of column bounds -/

section Limits

variable {X L : Type*} {ℓ : X → L} {g w : L → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem HasColumn.of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {V : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {W : ι → L → ℝ} (h : ∀ i, HasColumn ℓ g (V i) (W i))
    (hV : Tendsto V F (𝓝 A)) (hW : ∀ l, Tendsto (fun i ↦ W i l) F (𝓝 (w l))) :
    HasColumn ℓ g A w := fun l G ↦
  le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun l' _ ↦
    (((hV.const_mul (labelCut ℓ l')).mul_const (labelCut ℓ l)).norm.const_mul (g l'))) (hW l)
      fun i ↦ h i l G

theorem HasColumn.zero (hw : ∀ l, 0 ≤ w l) : HasColumn ℓ g 0 w := fun l F ↦ by simpa using hw l

theorem HasColumn.sum {ι : Type*} {V : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {W : ι → L → ℝ}
    (hg : ∀ l, 0 ≤ g l) (s : Finset ι) (h : ∀ i ∈ s, HasColumn ℓ g (V i) (W i)) :
    HasColumn ℓ g (∑ i ∈ s, V i) fun l ↦ ∑ i ∈ s, W i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasColumn.zero (ℓ := ℓ) (g := g) (w := fun _ ↦ 0) fun _ ↦ le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) hg

/-- The operator norm on one label is at most the column sum. -/
theorem HasColumn.norm_le {l : L} (h : HasColumn ℓ 1 A w) (hA : A * labelCut ℓ l = A) :
    ‖A‖ ≤ w l := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (h.nonneg l) fun ψ ↦ ?_
  refine le_of_tendsto' ((tendsto_cut (A ψ)).norm) fun S ↦ ?_
  have h1 : cut (S : Set X) (A ψ) =
      ∑ k ∈ S.image ℓ, cut (S : Set X) ((labelCut ℓ k * A * labelCut ℓ l) ψ) := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hx : x ∈ (S : Set X)
    · simp only [cut_apply_of_mem hx]
      have h2 : ∀ k, (labelCut ℓ k * A * labelCut ℓ l) ψ x = if ℓ x = k then A ψ x else 0 :=
        fun k ↦ by
        rw [mul_assoc, hA]
        exact labelCut_apply k (A ψ) x
      simp only [h2]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hx)]
    · simp only [cut_apply_of_notMem hx, Finset.sum_const_zero]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun k ↦ ‖labelCut ℓ k * A * labelCut ℓ l‖ * ‖ψ‖) fun k _ ↦ ?_).trans ?_)
  · exact (((cut (S : Set X)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_cut_le_one _))).trans (ContinuousLinearMap.le_opNorm _ _)
  · rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using h l (S.image ℓ)

end Limits

namespace PatternGap

/-! ### The count -/

section Count

variable {𝔼 B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {I : B → Finset 𝔼}

/-- The size of the terms `V_Y O_X P_Z` with `X ∪ Y = Z`. -/
def linearSize (I : B → Finset 𝔼) (v : Finset 𝔼 → ℝ) (t : Finset 𝔼 → B → ℝ) (Z : Finset 𝔼) : ℝ :=
  ∑ X, ∑ Y, if X ∪ Y = Z then v Y * ∑ b with I b ⊆ X ∩ Y, t X b else 0

/-- **The count without a loss of the exponential weight.** -/
theorem sum_linearSize_le {v : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} {κ a a' n : ℝ} (hκ : 0 ≤ κ)
    (hI : ∀ b, (I b).Nonempty) (hv : ∀ Y, 0 ≤ v Y) (ht : ∀ X b, 0 ≤ t X b)
    (ha : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * v Y ≤ a)
    (ha' : ∀ e, ∑ Y with e ∈ Y, Real.exp (κ * Y.card) * (Y.card * v Y) ≤ a')
    (hn : ∀ e, ∑ X with e ∈ X, Real.exp (κ * X.card) * ∑ b, t X b ≤ n) (ha0 : 0 ≤ a) (hn0 : 0 ≤ n)
    (e : 𝔼) : ∑ Z with e ∈ Z, Real.exp (κ * Z.card) * linearSize I v t Z ≤ (a + a') * n := by
  let E : Finset 𝔼 → ℝ := fun X ↦ Real.exp (κ * X.card)
  have hE : ∀ X, 0 < E X := fun X ↦ Real.exp_pos _
  have hEu : ∀ X Y, E (X ∪ Y) ≤ E X * E Y := fun X Y ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le X Y) hκ
  let s : Finset 𝔼 → Finset 𝔼 → ℝ := fun X Y ↦ ∑ b with I b ⊆ X ∩ Y, t X b
  have hs : ∀ X Y, 0 ≤ s X Y := fun X Y ↦ Finset.sum_nonneg fun b _ ↦ ht X b
  -- sum over `Z` first
  have h1 : ∑ Z with e ∈ Z, E Z * linearSize I v t Z =
      ∑ X, ∑ Y, if e ∈ X ∪ Y then E (X ∪ Y) * (v Y * s X Y) else 0 := by
    simp only [linearSize, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h0 : e ∈ X ∪ Y
    · have h3 : X ∪ Y ∈ Finset.univ.filter fun Z ↦ e ∈ Z :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
      rw [ite_eq_left h3, ite_eq_left h0, ← Finset.mul_sum]
    · have h3 : X ∪ Y ∉ Finset.univ.filter fun Z ↦ e ∈ Z := fun h3 ↦
        h0 (Finset.mem_filter.1 h3).2
      rw [ite_eq_right h3, ite_eq_right h0]
  change ∑ Z with e ∈ Z, E Z * linearSize I v t Z ≤ _
  rw [h1]
  have h2 : ∀ X Y, (if e ∈ X ∪ Y then E (X ∪ Y) * (v Y * s X Y) else 0) ≤
      (if e ∈ X then E X * E Y * (v Y * s X Y) else 0) +
        if e ∈ Y then E X * E Y * (v Y * s X Y) else 0 := fun X Y ↦ by
    have h3 : 0 ≤ E X * E Y * (v Y * s X Y) :=
      mul_nonneg (mul_pos (hE X) (hE Y)).le (mul_nonneg (hv Y) (hs X Y))
    have h4 : E (X ∪ Y) * (v Y * s X Y) ≤ E X * E Y * (v Y * s X Y) :=
      mul_le_mul_of_nonneg_right (hEu X Y) (mul_nonneg (hv Y) (hs X Y))
    by_cases hX : e ∈ X <;> by_cases hY : e ∈ Y <;> simp [hX, hY] <;> linarith
  refine (Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦ h2 X Y).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · -- the site belongs to the creator: its energies pay for the places of `V`
    have h3 : ∀ X, ∑ Y, E Y * (v Y * s X Y) ≤ a * ∑ b, t X b := fun X ↦ by
      calc ∑ Y, E Y * (v Y * s X Y)
          = ∑ b, ∑ Y, if I b ⊆ X ∩ Y then E Y * v Y * t X b else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            simp only [s, Finset.mul_sum]
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
        _ ≤ ∑ b, a * t X b := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            obtain ⟨e', he'⟩ := hI b
            refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha e') (ht X b))
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_le_sum fun Y _ ↦ ?_
            have h4 : 0 ≤ E Y * v Y * t X b := mul_nonneg (mul_nonneg (hE Y).le (hv Y)) (ht X b)
            by_cases hb : I b ⊆ X ∩ Y
            · rw [ite_eq_left hb, ite_eq_left (Finset.mem_inter.1 (hb he')).2]
            · rw [ite_eq_right hb]
              split_ifs
              exacts [h4, le_rfl]
        _ = a * ∑ b, t X b := (Finset.mul_sum _ _ _).symm
    calc ∑ X, ∑ Y, (if e ∈ X then E X * E Y * (v Y * s X Y) else 0)
        = ∑ X with e ∈ X, E X * ∑ Y, E Y * (v Y * s X Y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          split_ifs
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y _ ↦ by ring
          · exact Finset.sum_const_zero
      _ ≤ ∑ X with e ∈ X, a * (E X * ∑ b, t X b) := by
          refine Finset.sum_le_sum fun X _ ↦ ?_
          refine (mul_le_mul_of_nonneg_left (h3 X) (hE X).le).trans (le_of_eq (by ring))
      _ ≤ a * n := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hn e) ha0
  · -- the site belongs to `V`
    have h3 : ∀ Y, ∑ X, E X * s X Y ≤ Y.card * n := fun Y ↦ by
      calc ∑ X, E X * s X Y ≤ ∑ X, ∑ e' ∈ Y, if e' ∈ X then E X * ∑ b, t X b else 0 := by
            refine Finset.sum_le_sum fun X _ ↦ ?_
            have h5 : 0 ≤ E X * ∑ b, t X b :=
              mul_nonneg (hE X).le (Finset.sum_nonneg fun b _ ↦ ht X b)
            have h6 : ∀ e' ∈ Y, 0 ≤ if e' ∈ X then E X * ∑ b, t X b else 0 := fun e' _ ↦ by
              split_ifs
              exacts [h5, le_rfl]
            by_cases h4 : (X ∩ Y).Nonempty
            · obtain ⟨e', he'⟩ := h4
              refine le_trans ?_ (Finset.single_le_sum h6 (Finset.mem_inter.1 he').2)
              rw [ite_eq_left (Finset.mem_inter.1 he').1]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun b _ _ ↦ ht X b) (hE X).le
            · have h7 : s X Y = 0 := Finset.sum_eq_zero fun b hb ↦
                absurd ((hI b).mono (Finset.mem_filter.1 hb).2) h4
              rw [h7, mul_zero]
              exact Finset.sum_nonneg h6
        _ = ∑ e' ∈ Y, ∑ X with e' ∈ X, E X * ∑ b, t X b := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e' _ ↦ (Finset.sum_filter _ _).symm
        _ ≤ ∑ _e' ∈ Y, n := Finset.sum_le_sum fun e' _ ↦ hn e'
        _ = Y.card * n := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ X, ∑ Y, (if e ∈ Y then E X * E Y * (v Y * s X Y) else 0)
        = ∑ Y with e ∈ Y, E Y * v Y * ∑ X, E X * s X Y := by
          rw [Finset.sum_comm, Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          split_ifs
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun X _ ↦ by ring
          · exact Finset.sum_const_zero
      _ ≤ ∑ Y with e ∈ Y, E Y * (Y.card * v Y) * n := by
          refine Finset.sum_le_sum fun Y _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (h3 Y) (mul_nonneg (hE Y).le (hv Y))).trans
            (le_of_eq (by ring))
      _ ≤ a' * n := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (ha' e) hn0

end Count

/-! ### The inverse of the energy -/

section Solution

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X Y Z : Finset 𝔼} {A O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v T : ℝ} {t : B → ℝ}

/-- The energy inside `X` is zero or at least `J`. -/
theorem labelEnergy_zero_or_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (x : 𝔼 → κ) :
    energyLabel h I X x = 0 ∨ J ≤ labelEnergy (energyLabel h I X x) := by
  by_cases h0 : energyLabel h I X x = 0
  · exact .inl h0
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 h0
    refine .inr ?_
    have hbX : I b ⊆ X := by
      by_contra h1
      exact hb (ite_eq_right h1)
    have h2 : energyLabel h I X x b = h b x := ite_eq_left hbX
    have h3 : h b x ≠ 0 := fun h4 ↦ hb (h2.trans h4)
    exact ((hh b x).resolve_left h3).trans ((h2 ▸ le_abs_self _ : h b x ≤
      |energyLabel h I X x b|).trans (Finset.single_le_sum
        (f := fun b ↦ |energyLabel h I X x b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)))

/-- The inverse of the energy inside `X`, and zero on the patterns. -/
def invEnergy (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼) (J : ℝ)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  mulOp (fun x ↦ (labelEnergy (energyLabel h I X x))⁻¹) J⁻¹ fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.2 (labelEnergy_nonneg _))]
    rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h0 | h0
    · rw [h0]
      simp [labelEnergy, hJ.le]
    · exact inv_anti₀ hJ h0

theorem invEnergy_apply (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (ψ : ConfigL2 𝔼 κ)
    (x : 𝔼 → κ) : invEnergy h I X J hJ hh ψ x =
      ((labelEnergy (energyLabel h I X x))⁻¹ : ℝ) * ψ x := rfl

theorem labelCut_mul_invEnergy (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (k : B → ℝ) :
    labelCut (energyLabel h I X) k * invEnergy h I X J hJ hh =
      (((labelEnergy k)⁻¹ : ℝ) : ℂ) • labelCut (energyLabel h I X) k := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut _ k (invEnergy h I X J hJ hh ψ) x = _ * labelCut _ k ψ x
  rw [labelCut_apply, labelCut_apply, invEnergy_apply]
  by_cases hx : energyLabel h I X x = k
  · rw [ite_eq_left hx, ite_eq_left hx, hx]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

/-- The inverse of the energy turns the plain size into the size with the energy as a weight. -/
theorem hasColumn_invEnergy_mul (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    {w : (B → ℝ) → ℝ} (hA : HasColumn (energyLabel h I X) 1 A w) :
    HasColumn (energyLabel h I X) labelEnergy (invEnergy h I X J hJ hh * A) w := fun l F ↦ by
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hA l F)
  rw [← mul_assoc, labelCut_mul_invEnergy, smul_mul_assoc, smul_mul_assoc, norm_smul, ← mul_assoc,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (labelEnergy_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_inv_le_one

omit [Fintype B] in
theorem patternCut_mul_of_admissible_zero {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hW : patternCut h I Y * W = 0) (hYZ : Y ⊆ Z) : patternCut h I Z * W = 0 := by
  classical
  have h1 : patternCut h I Z * patternCut h I Y = patternCut h I Z := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change labelCut _ _ (labelCut _ _ ψ) x = labelCut _ _ ψ x
    simp only [labelCut_apply]
    by_cases hx : energyLabel h I Z x = 0
    · have h2 : energyLabel h I Y x = 0 := by
        rw [← restrictLabel_comp hYZ, Function.comp, hx]
        funext b
        simp [restrictLabel]
      rw [ite_eq_left hx, ite_eq_left h2, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  rw [← h1, mul_assoc, hW, mul_zero]

/-- The plain size of a creator that does not lead to patterns. -/
theorem IsCreator.one_column (hO : IsCreator h I X O t) (hP : patternCut h I X * O = 0)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    HasColumn (energyLabel h I X) 1 O fun _ ↦ (∑ b, t b) / J := fun l F ↦ by
  rw [le_div_iff₀ hJ]
  calc (∑ k ∈ F, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k * O *
        labelCut (energyLabel h I X) l‖) * J
      ≤ ∑ k ∈ F, ∑ b, |k b| * ‖labelCut (energyLabel h I X) k * O *
          labelCut (energyLabel h I X) l‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← Finset.sum_mul, Pi.one_apply, one_mul, mul_comm]
        by_cases hk : labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) l = 0
        · rw [hk, norm_zero, mul_zero, mul_zero]
        · obtain ⟨x, y, hx, -, -⟩ := exists_of_labelCut_ne_zero hk
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h0 | h0
          · refine absurd ?_ hk
            rw [← hx, h0]
            change patternCut h I X * O * _ = 0
            rw [hP, zero_mul]
          · rwa [hx] at h0
    _ ≤ ∑ b, t b := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun b _ ↦ hO.column b l F

variable [Fintype 𝔼]

/-- The sum of the terms `V_Y O_X P_Z` with `X ∪ Y = Z`. -/
def linearTerm (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ X, ∑ Y, if X ∪ Y = Z then V Y * O X * patternCut h I Z else 0

theorem linearTerm_mul_patternCut
    (V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    linearTerm h I V O Z * patternCut h I Z = linearTerm h I V O Z := by
  rw [linearTerm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [mul_assoc, patternCut, labelCut_mul_self]
  · exact zero_mul _

theorem patternCut_mul_linearTerm {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hPV : ∀ Y, patternCut h I Y * V Y = 0)
    (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    patternCut h I Z * linearTerm h I V O Z = 0 := by
  rw [linearTerm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  split_ifs with h0
  · rw [← mul_assoc, ← mul_assoc, patternCut_mul_of_admissible_zero (hPV Y)
      (h0 ▸ Finset.subset_union_right), zero_mul, zero_mul]
  · exact mul_zero _

/-- The size of the sum of the terms `V_Y O_X P_Z`. -/
theorem hasColumn_linearTerm {V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hVa : ∀ Y, IsAdmissible h I Y (V Y)) (hv : ∀ Y, HasEnergyColumn h I J Y (V Y) (v Y))
    (hv0 : ∀ Y, 0 ≤ v Y) (hVP : ∀ Y, V Y * patternCut h I Y = 0)
    (hO : ∀ X, IsCreator h I X (O X) (t X)) (Z : Finset 𝔼) :
    HasColumn (energyLabel h I Z) 1 (linearTerm h I V O Z) fun _ ↦ linearSize I v t Z := by
  refine HasColumn.sum (fun _ ↦ zero_le_one) _ fun X _ ↦
    HasColumn.sum (fun _ ↦ zero_le_one) _ fun Y _ ↦ ?_
  by_cases h1 : X ∪ Y = Z
  · subst h1
    simp only [ite_true]
    exact (hO X).hasColumn_mul (hVa Y) (hv Y) (hv0 Y) hJ hh (hVP Y)
  · simp only [ite_eq_right h1]
    exact HasColumn.zero fun _ ↦ le_rfl

/-- The terms are in the given spaces: those of disjoint sets vanish. -/
theorem linearTerm_mem {V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v : Finset 𝔼 → ℝ} {t : Finset 𝔼 → B → ℝ} (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) (hVa : ∀ Y, IsAdmissible h I Y (V Y))
    (hv : ∀ Y, HasEnergyColumn h I J Y (V Y) (v Y)) (hv0 : ∀ Y, 0 ≤ v Y)
    (hVP : ∀ Y, V Y * patternCut h I Y = 0) (hO : ∀ X, IsCreator h I X (O X) (t X))
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, V Y * A * patternCut h I (X ∪ Y) ∈ 𝒞 (X ∪ Y))
    (hO𝒞 : ∀ X, O X ∈ 𝒞 X) (Z : Finset 𝔼) : linearTerm h I V O Z ∈ 𝒞 Z := by
  refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
  by_cases h1 : X ∪ Y = Z
  · subst h1
    rw [ite_eq_left rfl]
    by_cases h2 : (X ∩ Y).Nonempty
    · exact h𝒞V X Y h2 _ (hO𝒞 X)
    · have h3 : V Y * O X * patternCut h I (X ∪ Y) = 0 := by
        refine norm_le_zero_iff.1 ((((hO X).hasColumn_mul (hVa Y) (hv Y) (hv0 Y) hJ hh
          (hVP Y)).norm_le (l := 0) ?_).trans (le_of_eq ?_))
        · rw [mul_assoc, patternCut, labelCut_mul_self]
        · rw [Finset.sum_eq_zero fun b hb ↦
            absurd ((hI b).mono (Finset.mem_filter.1 hb).2) h2, mul_zero]
      rw [h3]
      exact Submodule.zero_mem _
  · rw [ite_eq_right h1]
    exact Submodule.zero_mem _

/-- The terms of the series for the solution of the linear equation. -/
def solutionTerm (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ℕ → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ
  | 0 => fun Z ↦ invEnergy h I Z J hJ hh * K Z
  | j + 1 => fun Z ↦ -(invEnergy h I Z J hJ hh * linearTerm h I V (solutionTerm hJ hh V K j) Z)

/-- **The solution of the linear equation, in the same norm.** `𝒞_Z` are closed spaces of admissible
operators that contain the terms of the equation. The solution is the sum of an explicit series, so
that it has the symmetries of the equation. -/
theorem exists_linear_solution {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v k : Finset 𝔼 → ℝ} {c a a' n : ℝ} (hc : 0 ≤ c) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hVa : ∀ Y, IsAdmissible h I Y (V Y)) (hv : ∀ Y, HasEnergyColumn h I J Y (V Y) (v Y))
    (hv0 : ∀ Y, 0 ≤ v Y) (hVP : ∀ Y, V Y * patternCut h I Y = 0)
    (hPV : ∀ Y, patternCut h I Y * V Y = 0)
    (ha : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * v Y ≤ a)
    (ha' : ∀ e, ∑ Y with e ∈ Y, Real.exp (c * Y.card) * (Y.card * v Y) ≤ a') (ha0 : 0 ≤ a)
    (haa : a + a' ≤ 1 / 2)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (h𝒞 : ∀ Z, IsClosed (𝒞 Z : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)))
    (h𝒞a : ∀ Z, ∀ A ∈ 𝒞 Z, IsAdmissible h I Z A)
    (h𝒞R : ∀ Z, ∀ A ∈ 𝒞 Z, invEnergy h I Z J hJ hh * A ∈ 𝒞 Z)
    (h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ A ∈ 𝒞 X, V Y * A * patternCut h I (X ∪ Y) ∈ 𝒞 (X ∪ Y))
    (hK𝒞 : ∀ Z, K Z ∈ 𝒞 Z) (hKP : ∀ Z, K Z * patternCut h I Z = K Z)
    (hPK : ∀ Z, patternCut h I Z * K Z = 0)
    (hk : ∀ Z, HasColumn (energyLabel h I Z) 1 (K Z) fun _ ↦ k Z)
    (hn : ∀ e, ∑ Z with e ∈ Z, Real.exp (c * Z.card) * k Z ≤ n) (hn0 : 0 ≤ n) :
    ∃ (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → B → ℝ),
      (∀ X, O X ∈ 𝒞 X) ∧ (∀ X, IsCreator h I X (O X) (t X)) ∧
      (∀ X, patternCut h I X * O X = 0) ∧
      (∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * n) ∧
      (∀ Z, O Z = invEnergy h I Z J hJ hh * (K Z - linearTerm h I V O Z)) ∧
      (∀ Z, patternCut h I Z * (K Z - linearTerm h I V O Z) = 0) ∧
      ∀ Z, HasSum (fun j ↦ solutionTerm (I := I) hJ hh V K j Z) (O Z) := by
  classical
  let R := fun Z ↦ invEnergy h I Z J hJ hh
  have hPR : ∀ Z, patternCut h I Z * R Z = 0 := fun Z ↦ by
    change labelCut _ 0 * invEnergy h I Z J hJ hh = 0
    rw [labelCut_mul_invEnergy]
    simp [labelEnergy]
  have hPT := fun O Z ↦ patternCut_mul_linearTerm (h := h) (I := I) hPV O Z
  -- the good families
  let Good : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) × (Finset 𝔼 → B → ℝ) → Prop := fun p ↦
    (∀ X, p.1 X ∈ 𝒞 X) ∧ (∀ X, IsCreator h I X (p.1 X) (p.2 X)) ∧
      ∀ X, patternCut h I X * p.1 X = 0
  -- the beginning
  have h0 : ∃ p, Good p ∧ (∀ X, p.1 X = R X * K X) ∧ ∀ X, ∑ b, p.2 X b ≤ k X := by
    have h1 : ∀ X, ∃ t, IsCreator h I X (R X * K X) t ∧ ∑ b, t b ≤ k X := fun X ↦
      exists_sizes (h𝒞a X _ (h𝒞R X _ (hK𝒞 X))) (by rw [mul_assoc, hKP])
        (hasColumn_invEnergy_mul hJ hh (hk X))
    choose t ht htk using h1
    exact ⟨(fun X ↦ R X * K X, t), ⟨fun X ↦ h𝒞R X _ (hK𝒞 X), ht, fun X ↦ by
      rw [← mul_assoc, hPR, zero_mul]⟩, fun _ ↦ rfl, htk⟩
  -- the step
  have hstep : ∀ p, Good p → ∃ p', Good p' ∧ (∀ X, p'.1 X = -(R X * linearTerm h I V p.1 X)) ∧
      ∀ X, ∑ b, p'.2 X b ≤ linearSize I v p.2 X := by
    rintro ⟨O, t⟩ ⟨hO1, hO2, hO3⟩
    have hcol := hasColumn_linearTerm hJ hh hVa hv hv0 hVP hO2
    have hmem := linearTerm_mem hJ hh hI hVa hv hv0 hVP hO2 h𝒞V hO1
    have hTP := linearTerm_mul_patternCut (h := h) (I := I) V O
    have h1 : ∀ X, ∃ t', IsCreator h I X (-(R X * linearTerm h I V O X)) t' ∧
        ∑ b, t' b ≤ linearSize I v t X := fun X ↦ by
      refine exists_sizes (h𝒞a X _ (Submodule.neg_mem _ (h𝒞R X _ (hmem X))))
        (by rw [neg_mul, mul_assoc, hTP]) fun l F ↦ ?_
      simpa only [mul_neg, neg_mul, norm_neg] using
        hasColumn_invEnergy_mul hJ hh (hcol X) l F
    choose t' ht' htk using h1
    exact ⟨(fun X ↦ -(R X * linearTerm h I V O X), t'),
      ⟨fun X ↦ Submodule.neg_mem _ (h𝒞R X _ (hmem X)), ht', fun X ↦ by
        rw [mul_neg, ← mul_assoc, hPR, zero_mul, neg_zero]⟩, fun _ ↦ rfl, htk⟩
  -- the sequence
  obtain ⟨p₀, hp₀, hp₀K, hp₀k⟩ := h0
  choose! next hnext using hstep
  let p : ℕ → _ := fun j ↦ next^[j] p₀
  have hpS : ∀ j, p (j + 1) = next (p j) := fun j ↦ Function.iterate_succ_apply' next j p₀
  have hgood : ∀ j, Good (p j) := fun j ↦ by
    induction j with
    | zero => exact hp₀
    | succ j ih => rw [hpS]; exact (hnext _ ih).1
  have ht0 : ∀ j X b, 0 ≤ (p j).2 X b := fun j X b ↦ ((hgood j).2.1 X).nonneg b
  have hsize : ∀ j e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, (p j).2 X b ≤
      (1 / 2) ^ j * n := fun j ↦ by
    induction j with
    | zero =>
      intro e
      rw [pow_zero, one_mul]
      exact (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (hp₀k X)
        (Real.exp_pos _).le).trans (hn e)
    | succ j ih =>
      intro e
      have h1 := sum_linearSize_le hc hI hv0 (ht0 j) ha ha' ih ha0 (by positivity) e
      rw [hpS]
      refine (Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left ((hnext _ (hgood j)).2.2 X)
        (Real.exp_pos _).le).trans (h1.trans ?_)
      have h2 : (0 : ℝ) ≤ (1 / 2) ^ j * n := by positivity
      exact (mul_le_mul_of_nonneg_right haa h2).trans (le_of_eq (by ring))
  -- the sizes of the terms decay
  have hsum0 : ∀ j X, 0 ≤ ∑ b, (p j).2 X b := fun j X ↦ Finset.sum_nonneg fun b _ ↦ ht0 j X b
  have hdecay : ∀ X, ∃ M, 0 ≤ M ∧ ∀ j, ∑ b, (p j).2 X b ≤ M * (1 / 2) ^ j := fun X ↦ by
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · refine ⟨∑ b, (p 0).2 ∅ b, hsum0 0 ∅, fun j ↦ ?_⟩
      cases j with
      | zero => simp
      | succ j =>
        rw [hpS]
        refine ((hnext _ (hgood j)).2.2 ∅).trans (le_trans (le_of_eq ?_)
          (mul_nonneg (hsum0 0 ∅) (by positivity)))
        refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
        split_ifs with h1
        · rw [Finset.sum_eq_zero fun b hb ↦ ?_, mul_zero]
          have h2 := (hI b).mono ((Finset.mem_filter.1 hb).2.trans
            (Finset.inter_subset_left.trans (Finset.subset_union_left (s₂ := Y))))
          rw [h1] at h2
          exact absurd h2 Finset.not_nonempty_empty
        · rfl
    · refine ⟨n, hn0, fun j ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun X : Finset 𝔼 ↦
        Real.exp (c * X.card) * ∑ b, (p j).2 X b) (fun X _ ↦ mul_nonneg (Real.exp_pos _).le
          (hsum0 j X)) (show X ∈ Finset.univ.filter fun X ↦ e ∈ X from
            Finset.mem_filter.2 ⟨Finset.mem_univ X, he⟩)
      refine le_trans ?_ ((h1.trans (hsize j e)).trans (le_of_eq (mul_comm _ _)))
      exact le_mul_of_one_le_left (hsum0 j X) (Real.one_le_exp (by positivity))
  have hgeo : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j := summable_geometric_two
  have hsumO : ∀ X, Summable fun j ↦ (p j).1 X := fun X ↦ by
    obtain ⟨M, -, hM⟩ := hdecay X
    refine Summable.of_norm_bounded (g := fun j ↦ M / J * (1 / 2) ^ j) (hgeo.mul_left _) fun j ↦ ?_
    have h1 := (((hgood j).2.1 X).one_column ((hgood j).2.2 X) hJ hh).norm_le (l := 0)
      ((hgood j).2.1 X).mul_pattern
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hM j) hJ.le
  have hsumt : ∀ X b, Summable fun j ↦ (p j).2 X b := fun X b ↦ by
    obtain ⟨M, -, hM⟩ := hdecay X
    refine Summable.of_nonneg_of_le (fun j ↦ ht0 j X b) (fun j ↦ ?_) (hgeo.mul_left M)
    exact (Finset.single_le_sum (fun b _ ↦ ht0 j X b) (Finset.mem_univ b)).trans (hM j)
  let O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦ ∑' j, (p j).1 X
  let t : Finset 𝔼 → B → ℝ := fun X b ↦ ∑' j, (p j).2 X b
  have hO : ∀ X, HasSum (fun j ↦ (p j).1 X) (O X) := fun X ↦ (hsumO X).hasSum
  have hmem : ∀ X, O X ∈ 𝒞 X := fun X ↦
    (h𝒞 X).mem_of_tendsto (hO X) (Eventually.of_forall fun s ↦
      Submodule.sum_mem _ fun j _ ↦ (hgood j).1 X)
  have hPO : ∀ X, patternCut h I X * O X = 0 := fun X ↦ by
    refine ((hO X).mul_left (patternCut h I X)).unique ?_
    simp only [fun j ↦ (hgood j).2.2 X]
    exact hasSum_zero
  -- the equation
  have heq : ∀ Z, O Z = R Z * (K Z - linearTerm h I V O Z) := fun Z ↦ by
    have h1 : HasSum (fun j ↦ linearTerm h I V (p j).1 Z) (linearTerm h I V O Z) := by
      refine hasSum_sum fun X _ ↦ hasSum_sum fun Y _ ↦ ?_
      by_cases h2 : X ∪ Y = Z
      · simp only [ite_eq_left h2]
        exact ((hO X).mul_left (V Y)).mul_right (patternCut h I Z)
      · simp only [ite_eq_right h2]
        exact hasSum_zero
    have h2 : HasSum (fun j ↦ (p (j + 1)).1 Z) (-(R Z * linearTerm h I V O Z)) := by
      have h3 := (h1.mul_left (R Z)).neg
      refine h3.congr_fun fun j ↦ ?_
      rw [hpS]
      exact (hnext _ (hgood j)).2.1 Z
    have h3 := (hasSum_nat_add_iff' (f := fun j ↦ (p j).1 Z) 1).2 (hO Z)
    have h4 := h3.unique h2
    rw [Finset.sum_range_one] at h4
    have h5 : (p 0).1 Z = R Z * K Z := hp₀K Z
    rw [h5] at h4
    rw [mul_sub, sub_eq_add_neg, ← h4]
    abel
  refine ⟨O, t, hmem, fun X ↦ ⟨h𝒞a X _ (hmem X), ?_, fun b ↦ ?_⟩, hPO, fun e ↦ ?_, heq, fun Z ↦ ?_,
    fun Z ↦ ?_⟩
  · refine ((hO X).mul_right (patternCut h I X)).unique ?_
    simp only [fun j ↦ ((hgood j).2.1 X).mul_pattern]
    exact hO X
  · refine HasColumn.of_tendsto (F := atTop) (V := fun s : Finset ℕ ↦ ∑ j ∈ s, (p j).1 X)
      (W := fun s _ ↦ ∑ j ∈ s, (p j).2 X b) (fun s ↦ ?_) (hO X) fun _ ↦ (hsumt X b).hasSum
    exact HasColumn.sum (fun _ ↦ abs_nonneg _) s fun j _ ↦ ((hgood j).2.1 X).column b
  · have h1 : HasSum (fun j ↦ ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, (p j).2 X b)
        (∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b) :=
      hasSum_sum fun X _ ↦ (hasSum_sum fun b _ ↦ (hsumt X b).hasSum).mul_left _
    have h2 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * n) (2 * n) := hasSum_geometric_two.mul_right n
    exact hasSum_le (fun j ↦ hsize j e) h1 h2
  · rw [mul_sub, hPK, hPT, sub_zero]
  · have h1 : ∀ j, solutionTerm hJ hh V K j = (p j).1 := fun j ↦ by
      induction j with
      | zero => exact (funext hp₀K).symm
      | succ j ih =>
        rw [hpS]
        refine funext fun X ↦ ?_
        rw [(hnext _ (hgood j)).2.1 X, ← ih]
        rfl
    simp only [h1]
    exact hO Z

end Solution

end PatternGap

end LGT

end
