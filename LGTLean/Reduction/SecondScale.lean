/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxConversion
import LGTLean.Reduction.FluxTwoSteps
import LGTLean.Reduction.FluxWalls
import LGTLean.Reduction.StageEnlarge

/-!
# A second scale of energies

Let `T` be a stage relative to energies `h_b` of the scale `J₁`, as in
`LGTLean/Reduction/FluxSteps.lean`, whose terms between the states without energy are
`P_X F_X P_X + L_X` with a small `L_X`. Suppose that on the states of interest the operators `F_X`
act as diagonal operators `D_X`, if there is no energy in a neighbourhood `N X`, although this fails
on other states. If the sum of the `D_X` is a sum of new energies `w_{b'}` of a much smaller scale
`J₂`, the operators

`V_Y = ∑_{N X = Y} (T_X - P_X F_X P_X P_Y - D_X (1 - P_Y))`

have the same sum as `T - D` on the states of interest, and they are small relative to the energies
`h_b` and `w_{b'}` together with the unit `J₂`
(`LGT.PatternGap.IsFluxStage.exists_second_scale`). The first correction removes the terms that are
large compared to `J₂` between the states without energy, the second one acts on states with an
energy of at least `J₁` only.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B B' : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [Fintype B']
  {h : B → (𝔼 → κ) → ℝ} {w : B' → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {I' : B' → Finset 𝔼}
  {J J₂ : ℝ} {N : Finset 𝔼 → Finset 𝔼} {M m : ℕ}
  {𝒞 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T F L O G : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k f ℓ ε g : Finset 𝔼 → ℝ}
  {c c' a u f₁ l₁ ε₁ g₁ : ℝ}

/-- **Terms that create no energy** change the size of a stage, but not that of its creators. -/
theorem IsFluxStage.add_quiet (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (hG : IsBoundedFamily h I J 𝒞 G g) (hGs : ∀ X, IsSelfAdjoint (G X))
    (hG0 : ∀ X, creatorPart h I X (G X) = 0) (hg : HasWeight c g g₁) :
    IsFluxStage h I J 𝒞 c (a + g₁) u (fun X ↦ T X + G X) (fun X ↦ τ X + g X) k where
  bounded := ⟨fun X ↦ Submodule.add_mem _ (hs.bounded.mem X) (hG.mem X),
    fun X ↦ add_nonneg (hs.bounded.nonneg X) (hG.nonneg X), fun X ↦
      (HasColumn.add (hs.bounded.column X) (hG.column X) fun _ ↦ zero_le_one).mono fun l ↦
        le_of_eq (add_mul _ _ _).symm⟩
  isSelfAdjoint X := (hs.isSelfAdjoint X).add (hGs X)
  creator_nonneg := hs.creator_nonneg
  creator_column X := by
    have h1 : creatorPart h I X (T X + G X) = creatorPart h I X (T X) := by
      have h2 : creatorPart h I X (T X + G X) =
          creatorPart h I X (T X) + creatorPart h I X (G X) := by
        simp only [creatorPart, add_mul, mul_add]; abel
      rw [h2, hG0, add_zero]
    rw [h1]
    exact hs.creator_column X
  weight := hs.weight.add hg
  creator_weight := hs.creator_weight

variable (h I N) in
/-- The terms that remain at the second scale, before the change of the supports. -/
def secondTerm (T F O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T X - (patternPart h I X (F X) * patternCut h I (N X) + O X * (1 - patternCut h I (N X)))

omit [Fintype 𝔼] [Fintype B] in
/-- **The sum of the terms** on the states where `F_X` acts as the diagonal operator `O_X`. -/
theorem secondTerm_apply {ψ : ConfigL2 𝔼 κ} {X : Finset 𝔼}
    (hψ : patternPart h I X (F X) (patternCut h I (N X) ψ) = O X (patternCut h I (N X) ψ)) :
    secondTerm h I N T F O X ψ = T X ψ - O X ψ := by
  change T X ψ - (patternPart h I X (F X) (patternCut h I (N X) ψ) +
    O X (ψ - patternCut h I (N X) ψ)) = _
  rw [hψ, map_sub, add_sub_cancel]

/-- **The second scale.** See the module docstring. The hypotheses are: a stage `T` with the sizes
`a` and `u` (creators); `P_X T_X P_X = P_X F_X P_X + L_X` with `‖P_X F_X P_X‖ ≤ f_X J`,
`‖L_X‖ ≤ ℓ_X J`, and diagonal operators with `‖O_X‖ ≤ ε_X J`; a map `X ↦ N X ⊇ X` with the
constants of `LGT.PatternGap.HasWeight.enlarge`; spaces `𝒞'` with `𝒞_X ≤ 𝒞'_{N X}` for the energies
`h` and `w` together; and a refinement with the constant `M`. -/
theorem IsFluxStage.exists_second_scale (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (hadm : ∀ X, ∀ A ∈ 𝒞 X, IsAdmissible h I X A) (hJ : 0 < J) (hJ₂ : 0 < J₂)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) {n₀ : ℕ}
    (h𝒞' : IsPatternSpace (Sum.elim h w) (Sum.elim I I') 𝒞' n₀)
    (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, A ∈ 𝒞' (N X))
    (hr : IsWallRefinement (withZero h B') (Sum.elim h w) (Sum.elim I I') M) (hM : 0 < M)
    (hF : ∀ X, F X ∈ 𝒞 X) (hFs : ∀ X, IsSelfAdjoint (F X))
    (hL : ∀ X, patternPart h I X (T X) = patternPart h I X (F X) + L X)
    (hf0 : ∀ X, 0 ≤ f X) (hf : ∀ X, ‖patternPart h I X (F X)‖ ≤ f X * J) (hfw : HasWeight c f f₁)
    (hℓ0 : ∀ X, 0 ≤ ℓ X) (hℓ : ∀ X, ‖L X‖ ≤ ℓ X * J) (hℓw : HasWeight c ℓ l₁)
    (hO : ∀ X, O X ∈ 𝒞' (N X)) (hOs : ∀ X, IsSelfAdjoint (O X)) {e : Finset 𝔼 → (𝔼 → κ) → ℂ}
    (hOe : ∀ X ψ x, O X ψ x = e X x * ψ x) (hε0 : ∀ X, 0 ≤ ε X) (hε : ∀ X, ‖O X‖ ≤ ε X * J)
    (hεw : HasWeight c ε ε₁)
    (hN : ∀ X, X ⊆ N X) (hNc : ∀ X, c' * (N X).card ≤ c * X.card)
    (hm : ∀ e, ∃ S : Finset 𝔼, S.card ≤ m ∧ ∀ X, e ∈ N X → ∃ e' ∈ S, e' ∈ X)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hf₁ : 0 ≤ f₁) (hε₁ : 0 ≤ ε₁) (hl₁ : 0 ≤ l₁) :
    ∃ v : Finset 𝔼 → ℝ,
      IsBoundedFamily (Sum.elim h w) (Sum.elim I I') J₂ 𝒞'
        (PatternGap.enlarge N (secondTerm h I N T F O)) v ∧
      (∀ Y, IsSelfAdjoint (PatternGap.enlarge N (secondTerm h I N T F O) Y)) ∧
      HasWeight (c' - 2 * Real.log M) v
        (m * (a + f₁ + ε₁) + 2 * (m * u) * J / J₂ + m * l₁ * J / J₂) := by
  classical
  -- the projections are in the spaces
  have hcut : ∀ Y, ∀ A ∈ 𝒞' Y, patternCut h I Y * A ∈ 𝒞' Y := fun Y A hA ↦
    h𝒞'.diagonal_mul Y A hA _ (fun l ↦ if (fun b ↦ l (.inl b)) = 0 then 1 else 0) fun ψ x ↦ by
      rw [patternCut, labelCut_apply]
      have h1 : (fun b ↦ energyLabel (Sum.elim h w) (Sum.elim I I') Y x (.inl b)) =
          energyLabel h I Y x := rfl
      simp only [h1, ite_mul, one_mul, zero_mul]
  have hcut' : ∀ Y, ∀ A ∈ 𝒞' Y, A * patternCut h I Y ∈ 𝒞' Y := fun Y A hA ↦ by
    have h1 := h𝒞'.star_mem Y _ (hcut Y _ (h𝒞'.star_mem Y A hA))
    rwa [star_mul, star_star, star_patternCut] at h1
  -- the second part of the terms
  set g' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦
    -(patternPart h I X (F X) * patternCut h I (N X) + O X * (1 - patternCut h I (N X))) with hg'
  have hPF : ∀ X, patternPart h I X (F X) * patternCut h I (N X) = patternPart h I (N X) (F X) :=
    fun X ↦ (patternPart_of_subset (hN X) (hadm X _ (hF X))).symm
  have hPP : ∀ Y, patternCut h I Y * patternCut h I Y = patternCut h I Y := fun Y ↦
    patternCut_mul_self
  have hOP : ∀ X Y, Commute (O X) (patternCut h I Y) := fun X Y ↦
    commute_patternCut_of_diagonal (hOe X)
  have hg'mem : ∀ X, g' X ∈ 𝒞' (N X) := fun X ↦ by
    refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
    · rw [hPF]
      exact hcut' _ _ (hcut _ _ (h𝒞 X _ (hF X)))
    · rw [mul_sub, mul_one]
      exact Submodule.sub_mem _ (hO X) (hcut' _ _ (hO X))
  have hg's : ∀ X, IsSelfAdjoint (g' X) := fun X ↦ by
    refine IsSelfAdjoint.neg (IsSelfAdjoint.add ?_ ?_)
    · rw [hPF, IsSelfAdjoint, patternPart, star_mul, star_mul, star_patternCut, (hFs X).star_eq,
        mul_assoc]
    · rw [IsSelfAdjoint, star_mul, star_sub, star_one, star_patternCut, (hOs X).star_eq, sub_mul,
        mul_sub, one_mul, mul_one, (hOP X (N X)).eq]
  have hg'P : ∀ X, g' X * patternCut h I (N X) = -patternPart h I (N X) (F X) := fun X ↦ by
    rw [hg']
    dsimp only
    rw [neg_mul, add_mul, hPF, mul_assoc (O X), sub_mul, one_mul, hPP, sub_self, mul_zero, add_zero,
      patternPart, mul_assoc _ _ (patternCut h I (N X)), hPP]
  have hg'pat : ∀ X, patternPart h I (N X) (g' X) = -patternPart h I (N X) (F X) := fun X ↦ by
    rw [patternPart, mul_assoc, hg'P, mul_neg, patternPart, ← mul_assoc, ← mul_assoc, hPP]
  have hg'c : ∀ X, creatorPart h I (N X) (g' X) = 0 := fun X ↦ by
    have h1 := hg'pat X
    rw [patternPart] at h1
    rw [creatorPart, h1, hg'P, sub_self]
  -- its columns
  have hconst : ∀ {Y : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r : ℝ}, 0 ≤ r →
      HasColumn (energyLabel h I Y) 1 A (fun _ ↦ r * J) → HasEnergyColumn h I J Y A r :=
    fun hr0 hA ↦ hA.mono fun l ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) hr0
  have hg'col : ∀ X, HasEnergyColumn h I J (N X) (g' X) (f X + ε X) := fun X ↦ by
    have hle1 : ‖(1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - patternCut h I (N X)‖ ≤ 1 :=
      IsStarProjection.norm_le _ (IsStarProjection.one_sub ⟨hPP _, star_patternCut⟩)
    have h1 : HasColumn (energyLabel h I (N X)) 1
        (patternPart h I X (F X) * patternCut h I (N X)) fun _ ↦ f X * J := by
      refine hasColumn_of_pattern ?_ ?_
      · rw [hPF]
        simp only [patternPart, mul_assoc, hPP]
        rw [← mul_assoc (patternCut h I (N X)) (patternCut h I (N X)), hPP]
      · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (norm_labelCut_le _)).trans (hf X))
    have h2 : HasColumn (energyLabel h I (N X)) 1
        (O X * (1 - patternCut h I (N X))) fun _ ↦ ε X * J := by
      refine hasColumn_of_diagonal (g := fun x ↦ e X x *
        (1 - if energyLabel h I (N X) x = 0 then 1 else 0)) (fun ψ x ↦ ?_)
          ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hle1).trans (hε X)))
      change O X (ψ - patternCut h I (N X) ψ) x = _
      rw [hOe, lp.coeFn_sub, Pi.sub_apply, patternCut, labelCut_apply]
      split_ifs <;> ring
    have h3 := HasColumn.add (hconst (hf0 X) h1) (hconst (hε0 X) h2) fun _ ↦ zero_le_one
    have h4 : HasEnergyColumn h I J (N X)
        (patternPart h I X (F X) * patternCut h I (N X) + O X * (1 - patternCut h I (N X)))
          (f X + ε X) := h3.mono fun l ↦ le_of_eq (add_mul _ _ _).symm
    intro l S
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) (h4 l S)
    rw [hg']
    dsimp only
    rw [mul_neg, neg_mul, norm_neg]
  -- the stage with larger supports
  have hs₁ := hs.enlarge (𝒞' := 𝒞') hN (fun X ↦ hadm X _ (hs.bounded.mem X))
    (fun X ↦ h𝒞 X _ (hs.bounded.mem X)) hNc hm ha hu
  have hG : IsBoundedFamily h I J 𝒞' (PatternGap.enlarge N g')
      (PatternGap.enlarge N fun X ↦ f X + ε X) :=
    ⟨fun Y ↦ Submodule.sum_mem _ fun X hX ↦ (Finset.mem_filter.1 hX).2 ▸ hg'mem X,
      fun Y ↦ Finset.sum_nonneg fun X _ ↦ add_nonneg (hf0 X) (hε0 X), fun Y ↦ by
        have h1 := hasColumn_sum (Finset.univ.filter fun X ↦ N X = Y) (h := h) (I := I) (X := Y)
          (A := g') (w := fun X l ↦ (f X + ε X) * max (labelEnergy l) J) fun X hX ↦
            (Finset.mem_filter.1 hX).2 ▸ hg'col X
        exact h1.mono fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm⟩
  have hs₂ := hs₁.add_quiet hG (fun Y ↦ isSelfAdjoint_sum _ fun X _ ↦ hg's X) (fun Y ↦ by
    have h1 : creatorPart h I Y (PatternGap.enlarge N g' Y) =
        ∑ X with N X = Y, creatorPart h I Y (g' X) := by
      simp only [PatternGap.enlarge, creatorPart, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_sub_distrib]
    rw [h1]
    exact Finset.sum_eq_zero fun X hX ↦ (Finset.mem_filter.1 hX).2 ▸ hg'c X)
      ((hfw.add hεw).enlarge (fun X ↦ add_nonneg (hf0 X) (hε0 X)) hNc hm (add_nonneg hf₁ hε₁))
  have hsum : (fun Y ↦ PatternGap.enlarge N T Y + PatternGap.enlarge N g' Y) =
      PatternGap.enlarge N (secondTerm h I N T F O) := funext fun Y ↦ by
    rw [PatternGap.enlarge, PatternGap.enlarge, PatternGap.enlarge, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ (sub_eq_add_neg _ _).symm
  rw [hsum] at hs₂
  -- the terms between the states without energy
  have hlow : ∀ Y, patternPart h I Y (PatternGap.enlarge N (secondTerm h I N T F O) Y) =
      ∑ X with N X = Y, L X * patternCut h I Y := fun Y ↦ by
    have h1 : patternPart h I Y (PatternGap.enlarge N (secondTerm h I N T F O) Y) =
        ∑ X with N X = Y, patternPart h I Y (secondTerm h I N T F O X) := by
      simp only [PatternGap.enlarge, patternPart, Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    obtain rfl := (Finset.mem_filter.1 hX).2
    have h2 : secondTerm h I N T F O X = T X + g' X := sub_eq_add_neg _ _
    have h3 : patternPart h I (N X) (T X + g' X) =
        patternPart h I (N X) (T X) + patternPart h I (N X) (g' X) := by
      simp only [patternPart, mul_add, add_mul]
    rw [h2, h3, hg'pat, patternPart_of_subset (hN X) (hadm X _ (hs.bounded.mem X)), hL, add_mul,
      hPF, add_neg_cancel_comm]
  -- the conversion
  have hℓ' : ∀ Y, 0 ≤ PatternGap.enlarge N ℓ Y := fun Y ↦ Finset.sum_nonneg fun X _ ↦ hℓ0 X
  have hconv := (hs₂.elim (B' := B') (I' := I')).convert (D := 0) (d := 0)
    (L := fun Y ↦ ∑ X with N X = Y, L X * patternCut h I Y) (ℓ := PatternGap.enlarge N ℓ) hr hJ hJ₂
    (fun b x ↦ by
      rcases b with b | b
      exacts [hh b x, .inl rfl]) (fun X ↦ zero_mem _) (fun X ↦ Commute.zero_left _)
    (fun X ↦ le_rfl) (fun X l S ↦ by simp)
    (fun Y ↦ by rw [patternPart_withZero, hlow]; simp) hℓ' fun Y ↦ by
      refine (norm_sum_le _ _).trans ?_
      rw [PatternGap.enlarge, Finset.sum_mul]
      exact Finset.sum_le_sum fun X _ ↦ (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_labelCut_le _)).trans (hℓ X))
  have hw0 : HasWeight c' (0 : Finset 𝔼 → ℝ) 0 := fun e ↦ by simp
  have hwt := hasWeight_convertedSize hM hJ hJ₂ hs₂.weight hs₂.creator_weight
    (hℓw.enlarge hℓ0 hNc hm hl₁) hw0
  refine ⟨_, by simpa using hconv, fun Y ↦ hs₂.isSelfAdjoint Y, ?_⟩
  refine hwt.mono hconv.nonneg le_rfl (le_of_eq ?_)
  ring

omit [Fintype B'] in
/-- The effective terms are self-adjoint. -/
theorem isSelfAdjoint_effectiveTerms (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (X : Finset 𝔼) :
    IsSelfAdjoint (effectiveTerms I hJ hh T X) := by
  have hK : ∀ {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (X : Finset 𝔼),
      IsSelfAdjoint (creatorPair h I T X) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hR : ∀ X, IsSelfAdjoint (diagonalPair h I T X) := fun X ↦ (hTs X).sub (hK X)
  have hS : ∀ {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (X : Finset 𝔼),
      star (fluxGenerator I hJ hh T X) = -fluxGenerator I hJ hh T X := fun X ↦
    star_fluxGenerator hJ hh X
  have hsm : ∀ {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {z : ℂ}, star z = z → IsSelfAdjoint A →
      IsSelfAdjoint (z • A) := fun hz hA ↦ IsSelfAdjoint.smul hz hA
  refine IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add ?_ (IsSelfAdjoint.add ?_ ?_))
    (IsSelfAdjoint.add ?_ ?_)) ?_
  · exact hsm (by simp) (isSelfAdjoint_commFamily hS hK X)
  · exact hsm (by simp) (isSelfAdjoint_iterate hS hR 2 X)
  · exact hsm (by simp) (isSelfAdjoint_iterate hS hK 2 X)
  · exact hsm (by simp) (isSelfAdjoint_iterate hS hR 3 X)
  · exact hsm (by simp) (isSelfAdjoint_iterate hS hK 3 X)
  · exact hsm (by simp) (isSelfAdjoint_commFamily hS hK X)

end PatternGap

end LGT

end
