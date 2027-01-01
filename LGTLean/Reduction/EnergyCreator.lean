/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyColumn

/-!
# Operators that create energy from the patterns

A creator on `X` acts on the configurations without energy inside `X`, the patterns, only
(`LGT.PatternGap.IsCreator`). Its size is measured for every energy `h_b` separately: `t_b` bounds
`∑_{l'} h_b(l') ‖p_{l'} O‖`.

Let `V` be an operator on `Y` that vanishes on the patterns of `Y`, with the norm `v` relative to
the energy. Then `V O` on the patterns of `X ∪ Y` has the size `v ∑_b t_b`, where the sum is over
the energies with `I_b ⊆ X ∩ Y` only (`LGT.PatternGap.IsCreator.hasColumn_mul`): **`V` acts only
where `O` has created energy, and pays with that energy.**

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X Y Z : Finset 𝔼} {V O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v T : ℝ} {t : B → ℝ}

/-- The projection onto the patterns on `X`. -/
def patternCut (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  labelCut (energyLabel h I X) 0

/-- **A creator on `X`** with the sizes `t_b`. -/
structure IsCreator (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : B → ℝ) : Prop where
  /-- It does not change the energies that are not inside `X`. -/
  admissible : IsAdmissible h I X O
  /-- It acts on the patterns only. -/
  mul_pattern : O * patternCut h I X = O
  /-- The sizes. -/
  column : ∀ b, HasColumn (energyLabel h I X) (fun l ↦ |l b|) O fun _ ↦ t b

theorem IsCreator.nonneg (hO : IsCreator h I X O t) (b : B) : 0 ≤ t b := (hO.column b).nonneg 0

omit [DecidableEq 𝔼] in
theorem labelCut_mul_of_ne {L : Type*} {ℓ : (𝔼 → κ) → L} {k l : L} (hkl : k ≠ l) :
    labelCut ℓ k * labelCut ℓ l = 0 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut ℓ k (labelCut ℓ l ψ) x = 0
  simp only [labelCut_apply]
  by_cases h1 : ℓ x = k
  · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ hkl (h1.symm.trans h2)]
  · rw [ite_eq_right h1]

variable [Fintype B]

/-- **The sizes for the single energies** from a bound for the total energy. -/
theorem exists_sizes (hO : IsAdmissible h I X O) (hP : O * patternCut h I X = O)
    (hT : HasColumn (energyLabel h I X) labelEnergy O fun _ ↦ T) :
    ∃ t : B → ℝ, IsCreator h I X O t ∧ ∑ b, t b ≤ T := by
  classical
  let f : B → (B → ℝ) → ℝ := fun b k ↦
    |k b| * ‖labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) 0‖
  have hf0 : ∀ b k, 0 ≤ f b k := fun b k ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hF : ∀ F : Finset (B → ℝ), ∑ b, ∑ k ∈ F, f b k ≤ T := fun F ↦ by
    refine le_trans (le_of_eq ?_) (hT 0 F)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum : ∀ b, Summable (f b) := fun b ↦ summable_of_sum_le (hf0 b) fun F ↦
    (Finset.single_le_sum (f := fun b ↦ ∑ k ∈ F, f b k)
      (fun b _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 b k) (Finset.mem_univ b)).trans (hF F)
  refine ⟨fun b ↦ ∑' k, f b k, ⟨hO, hP, fun b l F ↦ ?_⟩, ?_⟩
  · by_cases hl : l = 0
    · subst hl
      exact (hsum b).sum_le_tsum F fun k _ ↦ hf0 b k
    · have h1 : ∀ k, labelCut (energyLabel h I X) k * O * labelCut (energyLabel h I X) l = 0 :=
        fun k ↦ by
        rw [← hP, mul_assoc, mul_assoc, patternCut, labelCut_mul_of_ne (Ne.symm hl), mul_zero,
          mul_zero]
      simp only [h1, norm_zero, mul_zero, Finset.sum_const_zero]
      exact tsum_nonneg (hf0 b)
  · have h1 := tendsto_finsetSum Finset.univ fun b _ ↦ (hsum b).hasSum
    exact le_of_tendsto' h1 hF

omit [DecidableEq 𝔼] [Fintype B] in
/-- **The composition of columns, without a lower bound of the weight**, if the first operator
vanishes on the final labels of weight zero. -/
theorem _root_.LGT.HasColumn.mul_of_zero {L : Type*} {ℓ : (𝔼 → κ) → L} {g w w' : L → ℝ}
    {V W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hV : HasColumn ℓ g V w) (hW : HasColumn ℓ w W w')
    (hg : ∀ l, 0 ≤ g l) (hw : ∀ l, w l = 0 → V * labelCut ℓ l = 0) :
    HasColumn ℓ g (V * W) w' := by
  classical
  intro l F
  -- it is enough to consider one function for every final label
  have key : ∀ ψ : L → ConfigL2 𝔼 κ, (∀ l', ‖ψ l'‖ ≤ 1) →
      ∑ l' ∈ F, g l' * ‖(labelCut ℓ l' * V * W * labelCut ℓ l) (ψ l')‖ ≤ w' l := by
    intro ψ hψ
    have h1 : ∀ S : Finset (𝔼 → κ), ∑ l' ∈ F, g l' *
        ‖(labelCut ℓ l' * V) (cut (S : Set (𝔼 → κ)) ((W * labelCut ℓ l) (ψ l')))‖ ≤ w' l := by
      intro S
      -- the finite set has finitely many labels
      have h2 : ∀ φ, cut (S : Set (𝔼 → κ)) φ =
          ∑ k ∈ S.image ℓ, labelCut ℓ k (cut (S : Set (𝔼 → κ)) (labelCut ℓ k φ)) := fun φ ↦ by
        refine lp.ext (funext fun x ↦ ?_)
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [labelCut_apply]
        by_cases hx : x ∈ (S : Set (𝔼 → κ))
        · rw [cut_apply_of_mem hx, Finset.sum_eq_single (ℓ x)]
          · rw [ite_eq_left rfl, cut_apply_of_mem hx, labelCut_apply, ite_eq_left rfl]
          · exact fun k _ hk ↦ ite_eq_right (Ne.symm hk)
          · exact fun h3 ↦ absurd (Finset.mem_image_of_mem _ hx) h3
        · rw [cut_apply_of_notMem hx]
          refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
          rw [cut_apply_of_notMem hx, ite_self]
      have h3 : ∀ l' ∈ F, g l' *
          ‖(labelCut ℓ l' * V) (cut (S : Set (𝔼 → κ)) ((W * labelCut ℓ l) (ψ l')))‖ ≤
          ∑ k ∈ S.image ℓ, g l' * ‖labelCut ℓ l' * V * labelCut ℓ k‖ *
            ‖labelCut ℓ k * W * labelCut ℓ l‖ := by
        intro l' _
        rw [h2, map_sum]
        simp only [mul_assoc (g l')]
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hg l')
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        change ‖(labelCut ℓ l' * V * labelCut ℓ k) (cut (S : Set (𝔼 → κ))
          ((labelCut ℓ k * W * labelCut ℓ l) (ψ l')))‖ ≤ _
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine ((cut _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          (norm_cut_le_one _)).trans ?_)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hψ l'))
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (hW l (S.image ℓ))
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hV k F) (norm_nonneg _)
    have h4 : Filter.Tendsto (fun S : Finset (𝔼 → κ) ↦ ∑ l' ∈ F, g l' *
        ‖(labelCut ℓ l' * V) (cut (S : Set (𝔼 → κ)) ((W * labelCut ℓ l) (ψ l')))‖) Filter.atTop
        (nhds (∑ l' ∈ F, g l' * ‖(labelCut ℓ l' * V) ((W * labelCut ℓ l) (ψ l'))‖)) :=
      tendsto_finsetSum _ fun l' _ ↦ ((((labelCut ℓ l' * V).continuous.tendsto _).comp
        (tendsto_cut _)).norm.const_mul _)
    exact le_of_tendsto' h4 h1
  -- the supremum over the functions
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set G : ℝ := ∑ l' ∈ F, g l' with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun l' _ ↦ hg l'
  have h5 : ∀ l', ∃ ψ : ConfigL2 𝔼 κ, ‖ψ‖ ≤ 1 ∧ ‖labelCut ℓ l' * V * W * labelCut ℓ l‖ -
      ε / (G + 1) ≤ ‖(labelCut ℓ l' * V * W * labelCut ℓ l) ψ‖ := fun l' ↦ by
    by_contra hcon
    push Not at hcon
    have hε' : 0 < ε / (G + 1) := by positivity
    by_cases hneg : ‖labelCut ℓ l' * V * W * labelCut ℓ l‖ - ε / (G + 1) ≤ 0
    · exact absurd (hcon 0 (by simp)) (not_lt.2 (hneg.trans (norm_nonneg _)))
    · push Not at hneg
      have h6 := ContinuousLinearMap.opNorm_le_of_unit_norm (𝕜 := ℂ)
        (f := labelCut ℓ l' * V * W * labelCut ℓ l) hneg.le fun ψ hψ ↦ (hcon ψ hψ.le).le
      linarith
  choose ψ hψ1 hψ2 using h5
  calc ∑ l' ∈ F, g l' * ‖labelCut ℓ l' * (V * W) * labelCut ℓ l‖
      ≤ ∑ l' ∈ F, (g l' * ‖(labelCut ℓ l' * V * W * labelCut ℓ l) (ψ l')‖ +
          g l' * (ε / (G + 1))) := by
        refine Finset.sum_le_sum fun l' _ ↦ ?_
        rw [← mul_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hψ2 l']) (hg l')
    _ = ∑ l' ∈ F, g l' * ‖(labelCut ℓ l' * V * W * labelCut ℓ l) (ψ l')‖ + G * (ε / (G + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ w' l + ε := by
        refine add_le_add (key ψ hψ1) ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **An operator that vanishes on the patterns acts where a creator has created energy.** The
size of `V O` on the patterns of `X ∪ Y` is `v ∑_b t_b` over the energies inside `X ∩ Y`. -/
theorem IsCreator.hasColumn_mul (hO : IsCreator h I X O t) (hV : IsAdmissible h I Y V)
    (hv : HasEnergyColumn h I J Y V v) (hv0 : 0 ≤ v) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hVP : V * patternCut h I Y = 0) :
    HasColumn (energyLabel h I (X ∪ Y)) 1 (V * O * patternCut h I (X ∪ Y))
      fun _ ↦ v * ∑ b with I b ⊆ X ∩ Y, t b := by
  classical
  have ht := hO.nonneg
  set Z := X ∪ Y with hZ
  have hXZ : X ⊆ Z := Finset.subset_union_left
  have hYZ : Y ⊆ Z := Finset.subset_union_right
  have hR : 0 ≤ v * ∑ b with I b ⊆ X ∩ Y, t b :=
    mul_nonneg hv0 (Finset.sum_nonneg fun b _ ↦ ht b)
  -- the weight of `V`: the energy inside `Y`
  let w : (B → ℝ) → ℝ := fun l ↦ v * labelEnergy (restrictLabel I Y l)
  have h1 : HasColumn (energyLabel h I Z) 1 V w := by
    have h2 := hasColumn_enlarge hV hYZ (fun _ ↦ zero_le_one) hv
    intro l F
    by_cases hz : ∀ k, labelCut (energyLabel h I Z) k * V * labelCut (energyLabel h I Z) l = 0
    · simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hv0 (labelEnergy_nonneg _)
    · push Not at hz
      obtain ⟨k, hk⟩ := hz
      obtain ⟨x, y, -, hy, hxy⟩ := exists_of_labelCut_ne_zero hk
      refine (h2 l F).trans (mul_le_mul_of_nonneg_left (max_le le_rfl ?_) hv0)
      -- a pattern on `Y` is impossible
      have h3 : energyLabel h I Y y ≠ 0 := fun h0 ↦ by
        have h4 : patternCut h I Y (ketL2 y) = ketL2 y := by
          refine lp.ext (funext fun z ↦ ?_)
          rw [patternCut, labelCut_apply, ketL2_apply]
          by_cases hz : z = y
          · subst hz; rw [ite_eq_left h0]
          · rw [ite_eq_right hz, ite_self]
        refine hxy ?_
        have h5 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) hVP
        change V (patternCut h I Y (ketL2 y)) x = 0 at h5
        rwa [h4] at h5
      obtain ⟨b, hb⟩ := Function.ne_iff.1 h3
      have hbY : I b ⊆ Y := by
        by_contra h0
        exact hb (ite_eq_right h0)
      have h6 : restrictLabel I Y l b = h b y := by
        rw [← hy]
        change restrictLabel I Y (energyLabel h I Z y) b = _
        rw [restrictLabel, ite_eq_left hbY, energyLabel, ite_eq_left (hbY.trans hYZ)]
      have h7 : h b y ≠ 0 := fun h0 ↦ hb (by rw [energyLabel, ite_eq_left hbY, h0]; rfl)
      calc J ≤ h b y := (hh b y).resolve_left h7
        _ ≤ |restrictLabel I Y l b| := by rw [h6]; exact le_abs_self _
        _ ≤ _ := Finset.single_le_sum (f := fun b ↦ |restrictLabel I Y l b|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
  -- the weight of the final labels of the creator
  have h2 : HasColumn (energyLabel h I Z) w (O * patternCut h I Z)
      fun _ ↦ v * ∑ b with I b ⊆ X ∩ Y, t b := by
    intro l F
    by_cases hl : l = 0
    swap
    · have h3 : ∀ k, labelCut (energyLabel h I Z) k * (O * patternCut h I Z) *
          labelCut (energyLabel h I Z) l = 0 := fun k ↦ by
        rw [mul_assoc, mul_assoc, patternCut, labelCut_mul_of_ne (Ne.symm hl), mul_zero, mul_zero]
      simp only [h3, norm_zero, mul_zero, Finset.sum_const_zero]
      exact hR
    subst hl
    have h3 : ∀ k, labelCut (energyLabel h I Z) k * (O * patternCut h I Z) *
        labelCut (energyLabel h I Z) 0 = labelCut (energyLabel h I Z) k * O *
          labelCut (energyLabel h I Z) 0 := fun k ↦ by
      rw [patternCut, ← mul_assoc, mul_assoc _ (labelCut _ 0), labelCut_mul_self]
    simp only [h3]
    have h4 : ∀ k, w k * ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) 0‖ =
        ∑ b with I b ⊆ X ∩ Y, v * (|restrictLabel I X k b| *
          ‖labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) 0‖) := fun k ↦ by
      by_cases hk : labelCut (energyLabel h I Z) k * O * labelCut (energyLabel h I Z) 0 = 0
      · simp [hk]
      · rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        suffices h5 : labelEnergy (restrictLabel I Y k) =
            ∑ b with I b ⊆ X ∩ Y, |restrictLabel I X k b| by rw [← h5]
        rw [labelEnergy, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hbY : I b ⊆ Y
        · by_cases hbX : I b ⊆ X
          · rw [ite_eq_left (Finset.subset_inter hbX hbY), restrictLabel, restrictLabel,
              ite_eq_left hbY, ite_eq_left hbX]
          · rw [ite_eq_right fun h0 ↦ hbX (h0.trans Finset.inter_subset_left), restrictLabel,
              ite_eq_left hbY, hO.admissible.label_eq hXZ hk hbX]
            exact abs_zero
        · rw [ite_eq_right fun h0 ↦ hbY (h0.trans Finset.inter_subset_right), restrictLabel,
            ite_eq_right hbY, abs_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ h4 k, Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (g := fun b ↦ v * t b) fun b _ ↦ ?_)
      (Finset.mul_sum _ _ _).ge
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hasColumn_enlarge hO.admissible hXZ (fun _ ↦ abs_nonneg _) (hO.column b) 0 F) hv0
  rw [mul_assoc]
  refine h1.mul_of_zero h2 (fun _ ↦ zero_le_one) fun l hl ↦ ?_
  -- a label of weight zero
  refine ext_ketL2_apply fun x y ↦ ?_
  by_contra hne
  have h5 : labelCut (energyLabel h I Z) (energyLabel h I Z x) * V *
      labelCut (energyLabel h I Z) l ≠ 0 := fun h0 ↦ hne (by
    have h6 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) h0
    change labelCut (energyLabel h I Z) (energyLabel h I Z x)
      ((V * labelCut (energyLabel h I Z) l) (ketL2 y)) x = 0 at h6
    rwa [labelCut_apply, ite_eq_left rfl] at h6)
  have h7 := h1 l {energyLabel h I Z x}
  rw [Finset.sum_singleton, hl, Pi.one_apply, one_mul] at h7
  exact h5 (norm_le_zero_iff.1 h7)

end PatternGap

end LGT

end
