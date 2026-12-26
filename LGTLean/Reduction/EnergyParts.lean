/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyConjugation
import LGTLean.Reduction.EnergyFamily

/-!
# The parts of a local operator above patterns, and the bound of the quadratic form

* A self-adjoint operator `T` on `X` is the sum of its restriction to the patterns, of a creator
  and its adjoint, and of a part that vanishes on the patterns
  (`LGT.PatternGap.patternPart`, `LGT.PatternGap.creatorPart`, `LGT.PatternGap.excitedPart`).
* A self-adjoint operator that vanishes on the patterns and has the norm `v` relative to the energy
  is bounded by `v E_X` as a quadratic form (`LGT.PatternGap.abs_inner_le`).
* The commutator with the energy, from the matrix elements
  (`LGT.hasEnergyCommutator_of_apply`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Matrix elements -/

section Elements

variable {X : Type*}

/-- The value of an operator as a sum over the matrix elements. -/
theorem hasSum_apply_ketL2 (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (x : X) :
    HasSum (fun y ↦ ψ y * A (ketL2 y) x) (A ψ x) := by
  classical
  have h2 := lp.hasSum_single (p := 2) (by norm_num) ψ
  have h3 := (h2.mapL A).mapL (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x)
  refine h3.congr_fun fun z ↦ ?_
  have h4 : lp.single 2 z (ψ z) = ψ z • ketL2 z := by
    refine lp.ext (funext fun u ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply, lp.single_apply]
    by_cases hu : u = z
    · subst hu; simp
    · simp [hu]
  change _ = A (lp.single 2 z (ψ z)) x
  rw [h4, map_smul]
  rfl

/-- **The commutator with the energy from the matrix elements.** -/
theorem hasEnergyCommutator_of_apply {d : X → ℝ} {S G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ∀ x y, d x * S (ketL2 y) x = S (ketL2 y) x * d y - G (ketL2 y) x) :
    HasEnergyCommutator d S G := fun ψ φ hφ x ↦ by
  have h1 := (hasSum_apply_ketL2 S φ x).sub (hasSum_apply_ketL2 G ψ x)
  have h2 := (hasSum_apply_ketL2 S ψ x).mul_left (d x : ℂ)
  refine h1.unique (h2.congr_fun fun y ↦ ?_)
  rw [hφ y]
  linear_combination -(ψ y) * h x y

end Elements

namespace PatternGap

/-! ### The parts -/

section Parts

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J τ : ℝ}

/-- The restriction to the patterns. -/
def patternPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼)
    (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  patternCut h I X * T * patternCut h I X

/-- The part that leads from the patterns to configurations with energy. -/
def creatorPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼)
    (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T * patternCut h I X - patternCut h I X * T * patternCut h I X

/-- The part between configurations with energy. -/
def excitedPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (X : Finset 𝔼)
    (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T - T * patternCut h I X - patternCut h I X * T + patternCut h I X * T * patternCut h I X

theorem patternCut_mul_self : patternCut h I X * patternCut h I X = patternCut h I X :=
  labelCut_mul_self _

theorem star_patternCut : star (patternCut h I X) = patternCut h I X :=
  (isSelfAdjoint_cut _).star_eq

/-- The creator and its adjoint, the restriction and the excited part are the whole operator. -/
theorem parts_add (hT : IsSelfAdjoint T) :
    patternPart h I X T + (creatorPart h I X T + star (creatorPart h I X T)) +
      excitedPart h I X T = T := by
  have h1 : star (creatorPart h I X T) =
      patternCut h I X * T - patternCut h I X * T * patternCut h I X := by
    rw [creatorPart, star_sub, star_mul, star_mul, star_mul, star_patternCut, hT.star_eq, mul_assoc]
  rw [h1, patternPart, creatorPart, excitedPart]
  abel

theorem creatorPart_mul_patternCut :
    creatorPart h I X T * patternCut h I X = creatorPart h I X T := by
  rw [creatorPart, sub_mul, mul_assoc, patternCut_mul_self, mul_assoc _ _ (patternCut h I X),
    patternCut_mul_self]

theorem patternCut_mul_creatorPart : patternCut h I X * creatorPart h I X T = 0 := by
  rw [creatorPart, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, patternCut_mul_self, sub_self]

theorem excitedPart_mul_patternCut : excitedPart h I X T * patternCut h I X = 0 := by
  simp only [excitedPart, add_mul, sub_mul, mul_assoc, patternCut_mul_self]
  abel

theorem isSelfAdjoint_excitedPart (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (excitedPart h I X T) := by
  rw [IsSelfAdjoint, excitedPart, star_add, star_sub, star_sub, star_mul, star_mul, star_mul,
    star_mul, star_patternCut, hT.star_eq, mul_assoc]
  abel

variable [Fintype B]

theorem labelEnergy_zero : labelEnergy (0 : B → ℝ) = 0 := by simp [labelEnergy]

/-- The columns of the parts: a restriction of the labels. -/
theorem hasColumn_creatorPart (hJ : 0 ≤ J) (hT : HasEnergyColumn h I J X T τ) :
    HasColumn (energyLabel h I X) 1 (creatorPart h I X T) fun _ ↦ τ * J := by
  classical
  have hτ : 0 ≤ τ * J := by
    have := HasColumn.nonneg hT 0
    rwa [labelEnergy_zero, max_eq_right hJ] at this
  intro l F
  by_cases hl : l = 0
  · subst hl
    have h1 := hT 0 F
    simp only [labelEnergy_zero, max_eq_right hJ] at h1
    refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_one) h1
    have h2 : labelCut (energyLabel h I X) k * creatorPart h I X T *
        labelCut (energyLabel h I X) 0 = if k = 0 then 0 else
          labelCut (energyLabel h I X) k * T * labelCut (energyLabel h I X) 0 := by
      change _ * creatorPart h I X T * patternCut h I X = _
      rw [mul_assoc, creatorPart_mul_patternCut]
      split_ifs with hk
      · subst hk
        exact patternCut_mul_creatorPart
      · rw [creatorPart, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        change _ - labelCut _ k * labelCut _ 0 * T * _ = _
        rw [labelCut_mul_of_ne hk, zero_mul, zero_mul, sub_zero]
        rfl
    rw [h2]
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  · have h2 : ∀ k, labelCut (energyLabel h I X) k * creatorPart h I X T *
        labelCut (energyLabel h I X) l = 0 := fun k ↦ by
      rw [← creatorPart_mul_patternCut, mul_assoc, mul_assoc]
      change _ * (_ * (labelCut _ 0 * labelCut _ l)) = 0
      rw [labelCut_mul_of_ne (Ne.symm hl), mul_zero, mul_zero]
    simp only [h2, norm_zero, mul_zero, Finset.sum_const_zero]
    exact hτ

theorem hasEnergyColumn_excitedPart (hJ : 0 ≤ J) (hτ : 0 ≤ τ)
    (hT : HasEnergyColumn h I J X T τ) : HasEnergyColumn h I J X (excitedPart h I X T) τ := by
  classical
  intro l F
  refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_one) (hT l F)
  have h1 : labelCut (energyLabel h I X) k * excitedPart h I X T * labelCut (energyLabel h I X) l =
      if k = 0 ∨ l = 0 then 0 else
        labelCut (energyLabel h I X) k * T * labelCut (energyLabel h I X) l := by
    by_cases hl : l = 0
    · subst hl
      rw [ite_eq_left (.inr rfl), mul_assoc]
      change _ * (_ * patternCut h I X) = 0
      rw [excitedPart_mul_patternCut, mul_zero]
    · have h2 : patternCut h I X * labelCut (energyLabel h I X) l = 0 :=
        labelCut_mul_of_ne (Ne.symm hl)
      have h3 : excitedPart h I X T * labelCut (energyLabel h I X) l =
          T * labelCut (energyLabel h I X) l -
            patternCut h I X * (T * labelCut (energyLabel h I X) l) := by
        rw [excitedPart, add_mul, sub_mul, sub_mul, mul_assoc T, h2, mul_assoc _ _ (labelCut _ l),
          mul_assoc _ (patternCut h I X) (labelCut _ l), h2, mul_zero, mul_zero]
        abel
      rw [mul_assoc, h3, mul_sub, ← mul_assoc, ← mul_assoc]
      by_cases hk : k = 0
      · subst hk
        rw [ite_eq_left (.inl rfl)]
        change _ - patternCut h I X * patternCut h I X * _ = 0
        rw [patternCut_mul_self, mul_assoc]
        exact sub_self _
      · rw [ite_eq_right (by tauto)]
        change _ - labelCut _ k * labelCut _ 0 * _ = _
        rw [labelCut_mul_of_ne hk, zero_mul, sub_zero]
  rw [h1]
  split_ifs
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

theorem norm_patternPart_le (hJ : 0 ≤ J) (hT : HasEnergyColumn h I J X T τ) :
    ‖patternPart h I X T‖ ≤ τ * J := by
  have h1 := hT 0 {0}
  simp only [Finset.sum_singleton, labelEnergy_zero, max_eq_right hJ, Pi.one_apply,
    one_mul] at h1
  exact h1

/-- The identity relative to the energy. -/
theorem hasEnergyColumn_one (hJ : 0 < J) : HasEnergyColumn h I J X
    (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) J⁻¹ := by
  classical
  intro l F
  have h1 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k *
      (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l‖ ≤
        if k = l then 1 else 0 := fun k ↦ by
    rw [Pi.one_apply, one_mul, mul_one]
    split_ifs with hk
    · subst hk
      rw [labelCut_mul_self]
      exact norm_labelCut_le _
    · rw [labelCut_mul_of_ne hk, norm_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
  have h2 : (1 : ℝ) ≤ J⁻¹ * max (labelEnergy l) J := by
    rw [inv_mul_eq_div, one_le_div₀ hJ]
    exact le_max_right _ _
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact h2
  · exact zero_le_one.trans h2

end Parts

/-! ### The quadratic form -/

section Form

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X : Finset 𝔼} {V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J v : ℝ}

/-- **The quadratic form of a self-adjoint operator is bounded by its columns.** -/
theorem abs_inner_le_of_column {X₀ L : Type*} {ℓ : X₀ → L} {V : ℓ²(X₀, ℂ) →L[ℂ] ℓ²(X₀, ℂ)}
    {w : L → ℝ} (hV : IsSelfAdjoint V)
    (hv : ∀ (x : X₀) (F : Finset L), ∑ k ∈ F, ‖labelCut ℓ k * V * labelCut ℓ (ℓ x)‖ ≤ w (ℓ x))
    {ψ : ℓ²(X₀, ℂ)} (hψ : Summable fun x ↦ w (ℓ x) * ‖ψ x‖ ^ 2) :
    |(⟪ψ, V ψ⟫_ℂ).re| ≤ ∑' x, w (ℓ x) * ‖ψ x‖ ^ 2 := by
  classical
  have hE : ∀ x, 0 ≤ w (ℓ x) * ‖ψ x‖ ^ 2 := fun x ↦
    mul_nonneg (by simpa using hv x ∅) (sq_nonneg _)
  -- finite sets of configurations
  have key : ∀ S : Finset X₀, |(⟪cut (S : Set X₀) ψ, V (cut (S : Set _) ψ)⟫_ℂ).re| ≤
      ∑' x, w (ℓ x) * ‖ψ x‖ ^ 2 := by
    intro S
    set χ := cut (S : Set X₀) ψ with hχ
    let F := S.image ℓ
    let n : L → ℝ := fun k ↦ ‖labelCut ℓ k χ‖
    let m : L → L → ℝ := fun k l ↦ ‖labelCut ℓ k * V * labelCut ℓ l‖
    have hsplit : χ = ∑ k ∈ F, labelCut ℓ k χ := by
      refine lp.ext (funext fun x ↦ ?_)
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [labelCut_apply]
      rw [Finset.sum_ite_eq]
      by_cases hx : x ∈ (S : Set X₀)
      · rw [ite_eq_left (Finset.mem_image_of_mem _ hx)]
      · rw [hχ, cut_apply_of_notMem hx, ite_self]
    have hstar : ∀ k, star (labelCut ℓ k) = labelCut ℓ k := fun k ↦ (isSelfAdjoint_cut _).star_eq
    have hself : ∀ k (a b : ℓ²(X₀, ℂ)), ⟪labelCut ℓ k a, b⟫_ℂ = ⟪a, labelCut ℓ k b⟫_ℂ :=
      fun k a b ↦ (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (hstar k : IsSelfAdjoint (labelCut ℓ k))) a b
    have hidem : ∀ k (a : ℓ²(X₀, ℂ)), labelCut ℓ k (labelCut ℓ k a) = labelCut ℓ k a :=
      fun k a ↦ DFunLike.congr_fun (labelCut_mul_self k) a
    have hmsymm : ∀ k l, m k l = m l k := fun k l ↦ by
      have h1 : star (labelCut ℓ k * V * labelCut ℓ l) = labelCut ℓ l * V * labelCut ℓ k := by
        rw [star_mul, star_mul, hstar, hstar, hV.star_eq, mul_assoc]
      change ‖_‖ = ‖_‖
      rw [← h1, norm_star]
    have hcol : ∀ l, ∑ k ∈ F, m k l * n l ^ 2 ≤ w l * n l ^ 2 := fun l ↦ by
      rw [← Finset.sum_mul]
      by_cases hn : n l = 0
      · rw [hn]; simp
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        -- the label occurs
        have h2 : ∃ x, ℓ x = l := by
          by_contra hcon
          push Not at hcon
          refine hn ?_
          have h3 : labelCut ℓ l χ = 0 := lp.ext (funext fun x ↦ by
            rw [labelCut_apply, ite_eq_right (hcon x)]; rfl)
          change ‖_‖ = 0
          rw [h3, norm_zero]
        obtain ⟨x, rfl⟩ := h2
        exact hv x F
    have h1 : ⟪χ, V χ⟫_ℂ = ∑ k ∈ F, ∑ l ∈ F,
        ⟪labelCut ℓ k χ, (labelCut ℓ k * V * labelCut ℓ l) (labelCut ℓ l χ)⟫_ℂ := by
      conv_lhs => rw [hsplit, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change _ = ⟪labelCut ℓ k χ, labelCut ℓ k (V (labelCut ℓ l (labelCut ℓ l χ)))⟫_ℂ
      rw [hidem, ← hself, hidem]
    have h2 : ‖⟪χ, V χ⟫_ℂ‖ ≤ ∑ k ∈ F, ∑ l ∈ F, m k l * (n k * n l) := by
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun l _ ↦ (norm_inner_le_norm _ _).trans ?_))
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans (le_of_eq ?_)
      change n k * (m k l * n l) = _
      ring
    have h3 : ∑ k ∈ F, ∑ l ∈ F, m k l * (n k * n l) ≤ ∑ l ∈ F, w l * n l ^ 2 := by
      have h4 : ∑ k ∈ F, ∑ l ∈ F, m k l * (n k * n l) ≤
          ∑ k ∈ F, ∑ l ∈ F, (m k l * n l ^ 2 / 2 + m l k * n k ^ 2 / 2) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ by
          rw [hmsymm l k]
          have h5 : 0 ≤ m k l := norm_nonneg _
          nlinarith [mul_nonneg h5 (sq_nonneg (n k - n l))]
      refine h4.trans ?_
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun k l ↦ m k l * n l ^ 2 / 2)]
      have h6 : ∑ l ∈ F, ∑ k ∈ F, m k l * n l ^ 2 / 2 ≤
          ∑ l ∈ F, w l * n l ^ 2 / 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hcol l) zero_le_two
      refine (add_le_add h6 h6).trans (le_of_eq ?_)
      rw [← Finset.sum_div]
      ring
    have h4 : ∑ l ∈ F, w l * n l ^ 2 =
        ∑ x ∈ S, w (ℓ x) * ‖ψ x‖ ^ 2 := by
      have h5 : ∀ l, n l ^ 2 = ∑ x ∈ S with ℓ x = l, ‖ψ x‖ ^ 2 := fun l ↦ by
        change ‖labelCut ℓ l χ‖ ^ 2 = _
        rw [← tsum_norm_sq, tsum_eq_sum (s := S.filter fun x ↦ ℓ x = l)]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
          rw [labelCut_apply, ite_eq_left hx2, hχ, cut_apply_of_mem (Finset.mem_coe.2 hx1)]
        · intro x hx
          rw [labelCut_apply]
          split_ifs with hx2
          · rw [hχ, cut_apply_of_notMem fun hx1 ↦ hx (Finset.mem_filter.2
              ⟨Finset.mem_coe.1 hx1, hx2⟩), norm_zero, zero_pow two_ne_zero]
          · rw [norm_zero, zero_pow two_ne_zero]
      rw [← Finset.sum_fiberwise_of_maps_to (t := F)
        (fun x hx ↦ Finset.mem_image_of_mem ℓ hx)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [h5, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.1 hx).2]
    refine (Complex.abs_re_le_norm _).trans (h2.trans (h3.trans (h4.le.trans ?_)))
    exact hψ.sum_le_tsum S fun x _ ↦ hE x
  -- the limit
  have h1 := tendsto_cut ψ
  have h2 : Tendsto (fun S : Finset X₀ ↦
      |(⟪cut (S : Set X₀) ψ, V (cut (S : Set _) ψ)⟫_ℂ).re|) atTop
        (𝓝 |(⟪ψ, V ψ⟫_ℂ).re|) :=
    ((Complex.continuous_re.tendsto _).comp (h1.inner ((V.continuous.tendsto _).comp h1))).abs
  exact le_of_tendsto' h2 key

/-- **The quadratic form of an operator that vanishes on the patterns is bounded by the energy.** -/
theorem abs_inner_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hV : IsSelfAdjoint V)
    (hv : HasEnergyColumn h I J X V v) (hv0 : 0 ≤ v) (hVP : V * patternCut h I X = 0)
    {ψ : ConfigL2 𝔼 κ} (hψ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2) :
    |(⟪ψ, V ψ⟫_ℂ).re| ≤ v * ∑' x, labelEnergy (energyLabel h I X x) * ‖ψ x‖ ^ 2 := by
  have h1 := abs_inner_le_of_column (ℓ := energyLabel h I X) (w := fun l ↦ v * labelEnergy l) hV
    (fun x F ↦ ?_) (ψ := ψ) (by simpa only [mul_assoc] using hψ.mul_left v)
  · simpa only [mul_assoc, tsum_mul_left] using h1
  · rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h0 | h0
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_))
        (mul_nonneg hv0 (labelEnergy_nonneg _))
      rw [h0, mul_assoc]
      change ‖labelCut _ k * (V * patternCut h I X)‖ = 0
      rw [hVP, mul_zero, norm_zero]
    · have h2 := hv (energyLabel h I X x) F
      simp only [Pi.one_apply, one_mul] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (max_le le_rfl h0) hv0)

end Form

end PatternGap

end LGT

end
