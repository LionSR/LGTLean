/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyParts

/-!
# One step of the block-diagonalization above patterns

Let `H = H₀ + ∑_X (V_X + K_X + K_X^*)`, where the `V_X` vanish on the patterns and the `K_X` create
energy from the patterns. There is a unitary operator that transforms `H` to an operator of the
same form, up to a constant and a small remainder, in which the `V_X` have changed by an amount
linear in the size `u` of the `K_X`, and the new `K_X` have a size of order `u²`
(`LGT.PatternGap.IsStage.exists_next`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X Y Z : Finset 𝔼} {T O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J τ o : ℝ}

/-! ### The spaces -/

/-- Local spaces that contain the products with the functions of the energies, and for which
operators on fewer than `n₀` sites neither distinguish nor connect the patterns. -/
structure IsPatternSpace [Fintype 𝔼] [Fintype B] (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ) : Prop
    extends IsLocalSpace h I 𝒞 where
  /-- The products with the functions of the energies. -/
  diagonal_mul : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
    (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X
  /-- An operator on few sites is a constant on the patterns. -/
  scalar : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, IsSelfAdjoint A → ∃ c : ℝ,
    patternPart h I X A = (c : ℂ) • patternCut h I X ∧ A - (c : ℂ) • 1 ∈ 𝒞 X

theorem patternCut_apply_eq (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) : patternCut h I X ψ x =
    (Set.indicator {0} 1 (energyLabel h I X x) : ℂ) * ψ x := by
  classical
  rw [patternCut, labelCut_apply]
  by_cases hx : energyLabel h I X x = 0 <;> simp [hx]

section Space

variable [Fintype 𝔼] [Fintype B]
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {n₀ : ℕ}

theorem IsPatternSpace.cut_mul (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    patternCut h I X * T ∈ 𝒞 X :=
  h𝒞.diagonal_mul X T hT _ (Set.indicator {0} 1)
    fun ψ x ↦ patternCut_apply_eq ψ x

theorem IsPatternSpace.mul_cut (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    T * patternCut h I X ∈ 𝒞 X := by
  have h1 := h𝒞.star_mem X _ (h𝒞.cut_mul (h𝒞.star_mem X T hT))
  rwa [star_mul, star_star, star_patternCut] at h1

theorem IsPatternSpace.creatorPart_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    creatorPart h I X T ∈ 𝒞 X :=
  Submodule.sub_mem _ (h𝒞.mul_cut hT) (h𝒞.mul_cut (h𝒞.cut_mul hT))

theorem IsPatternSpace.excitedPart_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    excitedPart h I X T ∈ 𝒞 X :=
  Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hT (h𝒞.mul_cut hT))
    (h𝒞.cut_mul hT)) (h𝒞.mul_cut (h𝒞.cut_mul hT))

/-- **The parts of a local operator**, with the constant subtracted. -/
theorem IsPatternSpace.exists_parts (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hT : T ∈ 𝒞 X)
    (hTs : IsSelfAdjoint T) (hτ : 0 ≤ τ) (hTτ : HasEnergyColumn h I J X T τ) :
    ∃ (c : ℝ) (R V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      T = (c : ℂ) • 1 + R + (creatorPart h I X T + star (creatorPart h I X T)) + V ∧
      (X.card < n₀ → R = 0) ∧ ‖R‖ ≤ τ * J ∧ V ∈ 𝒞 X ∧ IsSelfAdjoint V ∧
      V * patternCut h I X = 0 ∧ HasEnergyColumn h I J X V (2 * τ) := by
  by_cases hX : X.card < n₀
  · obtain ⟨c, hc, hcmem, hcτ⟩ : ∃ c : ℝ, patternPart h I X T = (c : ℂ) • patternCut h I X ∧
        T - (c : ℂ) • 1 ∈ 𝒞 X ∧ |c| ≤ τ * J := by
      obtain ⟨c, hc, hcmem⟩ := h𝒞.scalar X hX T hT hTs
      by_cases hP : patternCut h I X = 0
      · exact ⟨0, by rw [patternPart, hP]; simp, by simpa using hT, by
          rw [abs_zero]; positivity⟩
      · refine ⟨c, hc, hcmem, ?_⟩
        have h1 := norm_patternPart_le hJ.le hTτ
        rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 : (1 : ℝ) ≤ ‖patternCut h I X‖ := by
          have h3 : ‖patternCut h I X‖ ≤ ‖patternCut h I X‖ * ‖patternCut h I X‖ := by
            conv_lhs => rw [← patternCut_mul_self]
            exact norm_mul_le _ _
          exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hP)
        exact (le_mul_of_one_le_right (abs_nonneg c) h2).trans h1
    have hs : IsSelfAdjoint (T - (c : ℂ) • 1) :=
      hTs.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _))
    have hcol : HasEnergyColumn h I J X (T - (c : ℂ) • 1) (2 * τ) := by
      have h1 := HasColumn.add hTτ (HasColumn.smul (hasEnergyColumn_one hJ (h := h) (I := I)
        (X := X)) (-(c : ℂ))) fun _ ↦ zero_le_one
      rw [neg_smul, ← sub_eq_add_neg] at h1
      refine h1.mono fun l ↦ ?_
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hJ.le.trans (le_max_right _ _))
      have h2 : |c| * J⁻¹ ≤ τ := by rwa [← div_eq_mul_inv, div_le_iff₀ hJ]
      linarith
    have hK : creatorPart h I X (T - (c : ℂ) • 1) = creatorPart h I X T := by
      simp only [creatorPart, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        patternCut_mul_self]
      abel
    refine ⟨c, 0, excitedPart h I X (T - (c : ℂ) • 1), ?_, fun _ ↦ rfl, by
      rw [norm_zero]; positivity, h𝒞.excitedPart_mem hcmem, isSelfAdjoint_excitedPart hs,
      excitedPart_mul_patternCut, hasEnergyColumn_excitedPart hJ.le (by positivity) hcol⟩
    have h1 := parts_add (h := h) (I := I) (X := X) hs
    have h2 : patternPart h I X (T - (c : ℂ) • 1) = 0 := by
      have h3 : patternPart h I X (T - (c : ℂ) • 1) =
          patternPart h I X T - (c : ℂ) • patternCut h I X := by
        simp only [patternPart, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
          patternCut_mul_self]
      rw [h3, hc, sub_self]
    rw [h2, hK, zero_add] at h1
    rw [add_zero, add_assoc, h1]
    abel
  · refine ⟨0, patternPart h I X T, excitedPart h I X T, ?_, fun h0 ↦ absurd h0 hX,
      norm_patternPart_le hJ.le hTτ, h𝒞.excitedPart_mem hT, isSelfAdjoint_excitedPart hTs,
      excitedPart_mul_patternCut, hasEnergyColumn_excitedPart hJ.le (by positivity)
        (hTτ.mono fun l ↦ mul_le_mul_of_nonneg_right (by linarith)
          (hJ.le.trans (le_max_right _ _)))⟩
    rw [Complex.ofReal_zero, zero_smul, zero_add, parts_add hTs]

end Space

/-! ### Adjoints of creators -/

section Adjoint

/-- The columns of the adjoint of an operator that acts on the patterns only. -/
theorem hasColumn_star (hT : T * patternCut h I X = T) (ho : 0 ≤ o) {g : (B → ℝ) → ℝ}
    (hg0 : 0 ≤ g 0) (hcol : HasColumn (energyLabel h I X) 1 T fun _ ↦ o) :
    HasColumn (energyLabel h I X) g (star T) fun _ ↦ g 0 * o := by
  classical
  intro l F
  have h1 : ∀ k, labelCut (energyLabel h I X) k * star T * labelCut (energyLabel h I X) l =
      if k = 0 then star (labelCut (energyLabel h I X) l * T * labelCut (energyLabel h I X) 0)
        else 0 := fun k ↦ by
    have hstar : ∀ k, star (labelCut (energyLabel h I X) k) = labelCut (energyLabel h I X) k :=
      fun k ↦ (isSelfAdjoint_cut _).star_eq
    split_ifs with hk
    · subst hk
      rw [star_mul, star_mul, hstar, hstar, mul_assoc]
    · rw [← hT, star_mul, star_patternCut, ← mul_assoc]
      change labelCut _ k * labelCut _ 0 * _ * _ = 0
      rw [labelCut_mul_of_ne hk, zero_mul, zero_mul]
  have h2 : ∀ k, g k * ‖labelCut (energyLabel h I X) k * star T *
      labelCut (energyLabel h I X) l‖ ≤ if k = 0 then g 0 * o else 0 := fun k ↦ by
    rw [h1]
    split_ifs with hk
    · subst hk
      rw [norm_star]
      refine mul_le_mul_of_nonneg_left ?_ hg0
      simpa using hcol 0 {l}
    · rw [norm_zero, mul_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, mul_nonneg hg0 ho]

variable [Fintype B]

/-- A creator minus its adjoint raises the energy by a bounded amount. -/
theorem IsCreator.hasRaise {t : B → ℝ} (hO : IsCreator h I X O t)
    (hP : patternCut h I X * O = 0) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    HasRaise h I J X (O - star O) (2 * ((∑ b, t b) / J)) := by
  have ht : 0 ≤ (∑ b, t b) / J := div_nonneg (Finset.sum_nonneg fun b _ ↦ hO.nonneg b) hJ.le
  have h1 := hO.one_column hP hJ hh
  have h2 := hasColumn_star hO.mul_pattern ht (g := 1) zero_le_one h1
  have h3 := hasColumn_star hO.mul_pattern ht (g := labelEnergy) labelEnergy_zero.ge h1
  have h4 : HasColumn (energyLabel h I X) labelEnergy O fun _ ↦ ∑ b, t b := fun l F ↦ by
    calc _ = ∑ b, ∑ k ∈ F, |k b| * ‖labelCut (energyLabel h I X) k * O *
          labelCut (energyLabel h I X) l‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun b _ ↦ hO.column b l F
  have key : ∀ {g : (B → ℝ) → ℝ} {w w' : (B → ℝ) → ℝ}, (∀ l, 0 ≤ g l) →
      HasColumn (energyLabel h I X) g O w → HasColumn (energyLabel h I X) g (star O) w' →
        HasColumn (energyLabel h I X) g (O - star O) fun l ↦ w l + w' l := fun hg hw hw' ↦ by
    have h5 := HasColumn.add hw (hw'.smul (-1)) hg
    rw [neg_one_smul, ← sub_eq_add_neg] at h5
    exact h5.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one, one_mul])
  refine ⟨(key (fun _ ↦ zero_le_one) h1 h2).mono fun l ↦ le_of_eq ?_,
    (key labelEnergy_nonneg h4 h3).mono fun l ↦ ?_⟩
  · rw [Pi.one_apply]; ring
  · rw [labelEnergy_zero, zero_mul, add_zero]
    have h5 : ∑ b, t b = (∑ b, t b) / J * J := by field_simp
    calc ∑ b, t b = (∑ b, t b) / J * J := h5
      _ ≤ (∑ b, t b) / J * max (labelEnergy l) J :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ht
      _ ≤ _ := by nlinarith [mul_nonneg ht (hJ.le.trans (le_max_right (labelEnergy l) J))]

/-- The commutator of a creator minus its adjoint with the energy. -/
theorem hasEnergyCommutator_creator {M : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : IsAdmissible h I X O) (hOP : O * patternCut h I X = O)
    (hpos : ∀ b x, 0 ≤ h b x)
    (hM : ∀ x y, M (ketL2 y) x = labelEnergy (energyLabel h I X x) * O (ketL2 y) x) :
    HasEnergyCommutator (fun x ↦ ∑ b, h b x) (O - star O) (-(M + star M)) := by
  classical
  have hd : ∀ x y, O (ketL2 y) x ≠ 0 → (∑ b, h b x : ℝ) =
      labelEnergy (energyLabel h I X x) + ∑ b, h b y := fun x y hxy ↦ by
    have hy : energyLabel h I X y = 0 := by
      by_contra h0
      refine hxy ?_
      rw [← hOP]
      change O (patternCut h I X (ketL2 y)) x = 0
      have h1 : patternCut h I X (ketL2 y) = 0 := lp.ext (funext fun z ↦ by
        rw [patternCut, labelCut_apply, ketL2_apply]
        by_cases hz : z = y
        · subst hz; rw [ite_eq_right h0]; rfl
        · rw [ite_eq_right hz, ite_self]; rfl)
      rw [h1, map_zero]; rfl
    rw [labelEnergy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : I b ⊆ X
    · have h2 : h b y = 0 := by
        have := congrFun hy b
        rwa [energyLabel, ite_eq_left hb] at this
      rw [energyLabel, ite_eq_left hb, abs_of_nonneg (hpos b x), h2, add_zero]
    · rw [energyLabel, ite_eq_right hb, abs_zero, zero_add, hO b hb x y hxy]
  have h1 : ∀ x y, ((∑ b, h b x : ℝ) : ℂ) * O (ketL2 y) x =
      O (ketL2 y) x * ((∑ b, h b y : ℝ) : ℂ) + M (ketL2 y) x := fun x y ↦ by
    by_cases hxy : O (ketL2 y) x = 0
    · rw [hM, hxy]; ring
    · rw [hM, hd x y hxy]; push_cast; ring
  refine hasEnergyCommutator_of_apply fun x y ↦ ?_
  have h2 := h1 x y
  have h3 := congrArg star (h1 y x)
  rw [star_mul', star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal] at h3
  change _ * (O (ketL2 y) x - star O (ketL2 y) x) = (O (ketL2 y) x - star O (ketL2 y) x) * _ -
    -(M (ketL2 y) x + star M (ketL2 y) x)
  rw [star_ketL2_apply, star_ketL2_apply, Complex.star_def]
  linear_combination h2 + h3

end Adjoint

/-! ### Self-adjoint families -/

section SelfAdjoint

variable [Fintype 𝔼] {S V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

theorem isSelfAdjoint_commFamily (hS : ∀ X, star (S X) = -S X) (hV : ∀ X, IsSelfAdjoint (V X))
    (Z : Finset 𝔼) : IsSelfAdjoint (commFamily S V Z) := by
  rw [IsSelfAdjoint, commFamily, star_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [star_sub, star_mul, star_mul, hS, (hV Y).star_eq]
    noncomm_ring
  · exact star_zero _

theorem isSelfAdjoint_iterate (hS : ∀ X, star (S X) = -S X) (hV : ∀ X, IsSelfAdjoint (V X)) (n : ℕ)
    (Z : Finset 𝔼) : IsSelfAdjoint ((commFamily S)^[n] V Z) := by
  induction n generalizing Z with
  | zero => exact hV Z
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isSelfAdjoint_commFamily hS ih Z

theorem isSelfAdjoint_of_hasSum {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {z : ℕ → ℝ}
    (hS : ∀ X, star (S X) = -S X) (hV : ∀ X, IsSelfAdjoint (V X)) (Z : Finset 𝔼)
    (hW : HasSum (fun n ↦ (z (n + 1) : ℂ) • (commFamily S)^[n + 1] V Z) W) : IsSelfAdjoint W := by
  refine hW.star.unique (hW.congr_fun fun n ↦ ?_)
  rw [star_smul, (isSelfAdjoint_iterate hS hV (n + 1) Z).star_eq, Complex.star_def,
    Complex.conj_ofReal]

end SelfAdjoint

/-! ### The algebra of one step -/

section Algebra

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

theorem summable_adMap (S G : 𝒜) :
    Summable fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) G := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖adMap S‖).mul_right ‖G‖)
    fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have h1 : ‖((adMap S) ^ n) G‖ ≤ ‖adMap S‖ ^ n * ‖G‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact ((adMap S).le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have h2 : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

/-- The series of the commutators of the conjugation with `exp S`. -/
theorem hasSum_conj_sub (S A : 𝒜) :
    HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1)) A)
      (exp S * A * exp (-S) - A) := by
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) (adMap S)).mapL
    (ContinuousLinearMap.apply ℂ 𝒜 A)
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  rw [Finset.sum_range_one] at h2
  have h3 : (ContinuousLinearMap.apply ℂ 𝒜 A) (((0 : ℕ).factorial : ℂ)⁻¹ • adMap S ^ 0) = A := by
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]; rfl
  rw [h3] at h2
  change HasSum _ (exp (adMap S) A - A) at h2
  rw [exp_adMap_apply] at h2
  exact h2

/-- **The transformed interaction**: with `Q = [S, V] + G + K` the terms of first order in `S` and
`K` are in `Q`, and the others are two series of commutators. -/
theorem step_identity {S G V K F T₁ T₂ : 𝒜}
    (hF : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) G) F)
    (hT₁ : HasSum (fun n : ℕ ↦ ((n + 2).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1))
      (adMap S V + G)) T₁)
    (hT₂ : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ (n + 1)) K) T₂) :
    F + exp S * (V + K) * exp (-S) = V + (adMap S V + G + K) + T₁ + T₂ := by
  have hexp := hasSum_conj_sub (𝒜 := 𝒜) S
  have h1 := (hexp K).unique hT₂
  have h2 : F + (exp S * V * exp (-S) - V) = adMap S V + G + T₁ := by
    have h3 := hF.add (hexp V)
    have h4 := (hasSum_nat_add_iff' 1).2 h3
    rw [Finset.sum_range_one] at h4
    have h5 := h4.unique (hT₁.congr_fun fun n ↦ ?_)
    · have h6 : ((0 + 1 : ℕ).factorial : ℂ)⁻¹ • ((adMap S) ^ 0) G +
          ((0 + 1 : ℕ).factorial : ℂ)⁻¹ • ((adMap S) ^ (0 + 1)) V = G + adMap S V := by
        rw [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul, pow_zero,
          pow_one]
        rfl
      rw [h6, sub_eq_iff_eq_add] at h5
      rw [h5]; abel
    · rw [← smul_add, map_add, pow_succ (adMap S) (n + 1), add_comm (((adMap S) ^ (n + 1)) _)]
      rfl
  rw [mul_add, add_mul]
  have h7 : exp S * K * exp (-S) = T₂ + K := by rw [← h1]; abel
  have h8 : F + exp S * V * exp (-S) = adMap S V + G + T₁ + V := by rw [← h2]; abel
  rw [← add_assoc, h8, h7]
  abel

end Algebra

end PatternGap

end LGT

end
