/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxSteps

/-!
# The second order of the steps with respect to the flux

Let the perturbation be a sum of self-adjoint terms `t_i` on the sets `s_i`. Suppose that every term
maps the states without energy inside its set to states of one energy `ε_i > 0`, and that between
the states without energy the products `t_i t_j` of two different terms vanish. Then the second
order `½ [S, K]` of the first step (`LGT.PatternGap.exists_flux_steps`) is, between the states
without energy inside `X`,

`-∑_{i : s_i = X} ε_i⁻¹ P_X t_i² P_X`

(`LGT.PatternGap.patternPart_commFamily_termFamily`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [Fintype ι]
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {X Y Z : Finset 𝔼}
  {t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {s : ι → Finset 𝔼} {ε : ι → ℝ}

/-- The terms with the same set. -/
def termFamily (s : ι → Finset 𝔼) (t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ i with s i = X, t i

theorem sum_termFamily : ∑ X, termFamily s t X = ∑ i, t i :=
  Finset.sum_fiberwise _ _ _

/-- **Terms that create one energy each**, and whose products vanish between the states without
energy unless a term annihilates what it has created. -/
structure IsCreatorFamily (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (s : ι → Finset 𝔼)
    (t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ε : ι → ℝ) : Prop where
  isSelfAdjoint : ∀ i, IsSelfAdjoint (t i)
  nonempty : ∀ i, (s i).Nonempty
  /-- No element between the states without energy. -/
  pattern : ∀ i, patternCut h I (s i) * t i * patternCut h I (s i) = 0
  /-- The energy after the term. -/
  energy : ∀ i x y, energyLabel h I (s i) y = 0 → t i (ketL2 y) x ≠ 0 →
    labelEnergy (energyLabel h I (s i) x) = ε i
  /-- Different terms. -/
  cross : ∀ i j, i ≠ j → ∀ X, s i ⊆ X → s j ⊆ X →
    patternCut h I X * (t i * t j) * patternCut h I X = 0

namespace IsCreatorFamily

variable (ht : IsCreatorFamily h I s t ε)

include ht

omit [Fintype 𝔼] in
theorem isSelfAdjoint_termFamily (X : Finset 𝔼) : IsSelfAdjoint (termFamily s t X) :=
  isSelfAdjoint_sum _ fun i _ ↦ ht.isSelfAdjoint i

omit [Fintype 𝔼] in
theorem patternPart_termFamily (X : Finset 𝔼) : patternPart h I X (termFamily s t X) = 0 := by
  rw [patternPart, termFamily, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.1 hi).2 ▸ ht.pattern i

omit [Fintype 𝔼] in
theorem creatorPart_termFamily (X : Finset 𝔼) :
    creatorPart h I X (termFamily s t X) = termFamily s t X * patternCut h I X := by
  have h1 := ht.patternPart_termFamily X
  rw [patternPart] at h1
  rw [creatorPart, h1, sub_zero]

omit [Fintype 𝔼] in
/-- The inverse of the energy after the creators. -/
theorem invEnergy_mul_creatorPart (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (X : Finset 𝔼) :
    invEnergy h I X J hJ hh * creatorPart h I X (termFamily s t X) =
      termFamily s (fun i ↦ ((ε i)⁻¹ : ℂ) • t i) X * patternCut h I X := by
  classical
  rw [ht.creatorPart_termFamily, termFamily, termFamily, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ext_ketL2_apply fun x y ↦ ?_
  obtain rfl := (Finset.mem_filter.1 hi).2
  have hP : patternCut h I (s i) (ketL2 y) =
      (if energyLabel h I (s i) y = 0 then 1 else 0 : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [patternCut, labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z = y
    · subst hz; simp
    · simp [hz]
  change invEnergy h I (s i) J hJ hh (t i (patternCut h I (s i) (ketL2 y))) x =
    ((ε i)⁻¹ : ℂ) • (t i (patternCut h I (s i) (ketL2 y))) x
  rw [invEnergy_apply, hP]
  by_cases hy : energyLabel h I (s i) y = 0
  · rw [ite_eq_left hy, one_smul]
    by_cases hxy : t i (ketL2 y) x = 0
    · rw [hxy, mul_zero, smul_zero]
    · rw [ht.energy i x y hy hxy, smul_eq_mul, Complex.ofReal_inv]
  · rw [ite_eq_right hy, zero_smul, map_zero]
    simp

/-- **The second order.** -/
theorem patternPart_commFamily_termFamily (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (X : Finset 𝔼) :
    patternPart h I X ((2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh (termFamily s t))
      (creatorPair h I (termFamily s t)) X) =
      -∑ i with s i = X, ((ε i)⁻¹ : ℂ) •
        (patternCut h I X * (t i * t i) * patternCut h I X) := by
  set P := patternCut h I X with hP
  set T := termFamily s t with hT
  set R := termFamily s (fun i ↦ ((ε i)⁻¹ : ℂ) • t i) with hR
  have hPs : star P = P := star_patternCut
  have hTs : ∀ Y, star (T Y) = T Y := fun Y ↦ (ht.isSelfAdjoint_termFamily Y).star_eq
  have hRs : ∀ Y, star (R Y) = R Y := fun Y ↦ by
    simp only [hR, termFamily, star_sum, star_smul, (ht.isSelfAdjoint _).star_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hRP : ∀ Y, patternCut h I Y * R Y * patternCut h I Y = 0 := fun Y ↦ by
    simp only [hR, termFamily, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← (Finset.mem_filter.1 hi).2, ht.pattern i, smul_zero]
  have hTP : ∀ Y, patternCut h I Y * T Y * patternCut h I Y = 0 := fun Y ↦
    ht.patternPart_termFamily Y
  have hsub : ∀ {Y}, Y ⊆ X → patternCut h I Y * P = P := fun hY ↦ patternCut_mul_patternCut hY
  have hsub' : ∀ {Y}, Y ⊆ X → P * patternCut h I Y = P := fun hY ↦ by
    have h1 := congrArg star (hsub hY)
    rw [star_mul, star_patternCut, star_patternCut] at h1
    exact h1
  -- the action of the generators and of the creators on both sides
  have hS : ∀ Y, fluxGenerator I hJ hh T Y = R Y * patternCut h I Y - patternCut h I Y * R Y :=
    fun Y ↦ by
      rw [fluxGenerator, ht.invEnergy_mul_creatorPart, star_mul, star_patternCut, hRs]
  have hK : ∀ Y, creatorPair h I T Y = T Y * patternCut h I Y + patternCut h I Y * T Y := fun Y ↦ by
    rw [creatorPair, ht.creatorPart_termFamily, star_mul, star_patternCut, hTs]
  have hSr : ∀ {Y}, Y ⊆ X → fluxGenerator I hJ hh T Y * P = R Y * P := fun {Y} hY ↦ by
    have h1 : patternCut h I Y * R Y * P = 0 := by
      rw [← hsub hY, ← mul_assoc, hRP, zero_mul]
    rw [hS, sub_mul, h1, mul_assoc, hsub hY, sub_zero]
  have hSl : ∀ {Y}, Y ⊆ X → P * fluxGenerator I hJ hh T Y = -(P * R Y) := fun {Y} hY ↦ by
    have h1 : P * (R Y * patternCut h I Y) = 0 := by
      rw [← hsub' hY, mul_assoc, ← mul_assoc (patternCut h I Y), hRP, mul_zero]
    rw [hS, mul_sub, h1, ← mul_assoc, hsub' hY, zero_sub]
  have hKr : ∀ {Y}, Y ⊆ X → creatorPair h I T Y * P = T Y * P := fun {Y} hY ↦ by
    have h1 : patternCut h I Y * T Y * P = 0 := by
      rw [← hsub hY, ← mul_assoc, hTP, zero_mul]
    rw [hK, add_mul, h1, mul_assoc, hsub hY, add_zero]
  have hKl : ∀ {Y}, Y ⊆ X → P * creatorPair h I T Y = P * T Y := fun {Y} hY ↦ by
    have h1 : P * (T Y * patternCut h I Y) = 0 := by
      rw [← hsub' hY, mul_assoc, ← mul_assoc (patternCut h I Y), hTP, mul_zero]
    rw [hK, mul_add, h1, ← mul_assoc, hsub' hY, zero_add]
  -- two different sets give nothing
  have hsum : ∀ Y Z, P * (R Y * T Z) * P = ∑ i with s i = Y, ∑ j with s j = Z,
      ((ε i)⁻¹ : ℂ) • (P * (t i * t j) * P) := fun Y Z ↦ by
    simp only [hR, hT, termFamily, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_comm
  have hsum' : ∀ Y Z, P * (T Z * R Y) * P = ∑ i with s i = Y, ∑ j with s j = Z,
      ((ε i)⁻¹ : ℂ) • (P * (t j * t i) * P) := fun Y Z ↦ by
    simp only [hR, hT, termFamily, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum]
  set W := ∑ i with s i = X, ((ε i)⁻¹ : ℂ) • (P * (t i * t i) * P) with hW
  have hdiag : ∀ (F : ι → ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (_ : ∀ i j, i ≠ j →
      s i ⊆ X → s j ⊆ X → F i j = 0) (_ : ∀ i, F i i = ((ε i)⁻¹ : ℂ) • (P * (t i * t i) * P))
      (Y Z : Finset 𝔼), Y ∪ Z = X →
      ∑ i with s i = Y, ∑ j with s j = Z, F i j = if Y = X ∧ Z = X then W else 0 := by
    intro F h1 h2 Y Z hYZ
    have hY : Y ⊆ X := hYZ ▸ Finset.subset_union_left
    have hZ : Z ⊆ X := hYZ ▸ Finset.subset_union_right
    split_ifs with hc
    · rw [hc.1, hc.2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i, h2]
      · exact fun j hj hji ↦ h1 i j (Ne.symm hji) (Finset.mem_filter.1 hi).2.le
          (Finset.mem_filter.1 hj).2.le
      · exact fun h3 ↦ absurd hi h3
    · refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ h1 i j ?_
        ((Finset.mem_filter.1 hi).2.le.trans hY) ((Finset.mem_filter.1 hj).2.le.trans hZ)
      rintro rfl
      have h3 := (Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2
      subst h3
      rw [Finset.union_self] at hYZ
      exact hc ⟨hYZ, hYZ⟩
  have hterm : ∀ Y Z, Y ∪ Z = X → P * (fluxGenerator I hJ hh T Y * creatorPair h I T Z -
      creatorPair h I T Z * fluxGenerator I hJ hh T Y) * P =
        if Y = X ∧ Z = X then (-2 : ℂ) • W else 0 := fun Y Z hYZ ↦ by
    have hY : Y ⊆ X := hYZ ▸ Finset.subset_union_left
    have hZ : Z ⊆ X := hYZ ▸ Finset.subset_union_right
    have h1 : P * (fluxGenerator I hJ hh T Y * creatorPair h I T Z) * P =
        -(P * (R Y * T Z) * P) := by
      rw [← mul_assoc, hSl hY, mul_assoc, hKr hZ, neg_mul]
      simp only [mul_assoc]
    have h2 : P * (creatorPair h I T Z * fluxGenerator I hJ hh T Y) * P =
        P * (T Z * R Y) * P := by
      rw [← mul_assoc, hKl hZ, mul_assoc, hSr hY]
      simp only [mul_assoc]
    rw [mul_sub, sub_mul, h1, h2, hsum, hsum',
      hdiag _ (fun i j hij hi hj ↦ by rw [ht.cross i j hij X hi hj, smul_zero]) (fun i ↦ rfl) Y Z
        hYZ,
      hdiag _ (fun i j hij hi hj ↦ by rw [ht.cross j i (Ne.symm hij) X hj hi, smul_zero])
        (fun i ↦ rfl) Y Z hYZ]
    split_ifs
    · module
    · rw [neg_zero, sub_zero]
  rw [patternPart, commFamily, mul_smul_comm, smul_mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  have h5 : ∀ Y Z, P * (if Y ∪ Z = X ∧ (Y ∩ Z).Nonempty then
      fluxGenerator I hJ hh T Y * creatorPair h I T Z -
        creatorPair h I T Z * fluxGenerator I hJ hh T Y else 0) * P =
      if Y = X then if Z = X then (-2 : ℂ) • W else 0 else 0 := fun Y Z ↦ by
    by_cases hc : Y ∪ Z = X ∧ (Y ∩ Z).Nonempty
    · rw [ite_eq_left hc, hterm Y Z hc.1]
      by_cases hY : Y = X <;> by_cases hZ : Z = X <;> simp [hY, hZ]
    · rw [ite_eq_right hc, mul_zero, zero_mul]
      split_ifs with hY hZ
      · subst hY
        subst hZ
        have h6 : ¬Z.Nonempty := fun h6 ↦ hc ⟨Finset.union_self _, by rwa [Finset.inter_self]⟩
        have h7 : W = 0 := Finset.sum_eq_zero fun i hi ↦
          absurd ((Finset.mem_filter.1 hi).2 ▸ ht.nonempty i) h6
        rw [h7, smul_zero]
      all_goals rfl
  rw [Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun Z _ ↦ h5 Y Z]
  rw [Finset.sum_eq_single X (fun Y _ hY ↦ Finset.sum_eq_zero fun Z _ ↦ ite_eq_right hY)
      fun h6 ↦ absurd (Finset.mem_univ X) h6,
    Finset.sum_eq_single X (fun Z _ hZ ↦ by rw [ite_eq_left rfl, ite_eq_right hZ])
      fun h6 ↦ absurd (Finset.mem_univ X) h6, ite_eq_left rfl, ite_eq_left rfl, smul_smul]
  norm_num

end IsCreatorFamily

end PatternGap

end LGT

end
