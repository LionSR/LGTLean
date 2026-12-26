/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ReferenceState
import LGTLean.Reduction.TwoPatterns
import LGTLean.Reduction.VacuumExchangeSpace

/-!
# A reference state in a sector

The conditions of `LGT.PatternGap.IsReference` for local operators that preserve a closed subspace,
the *sector*, such as the states with given static charges. Let `Q` be the orthogonal projection on
the sector. It commutes with the local operators and preserves the energies, but it is not local.
The local operators are replaced by the closures of the spaces `{A Q}`
(`LGT.PatternGap.sectorSpace`).

`LGT.PatternGap.isReference_sectorSpace`: the conditions on the constants and on the changes of the
energy have to be proved for the local operators `A` themselves, and for states in the sector only.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {q : 𝔼 → κ} {X Z : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J : ℝ}
  {Sm : Finset 𝔼 → Prop} {ω : B → ℝ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Ω : ConfigL2 𝔼 κ}

/-- **The local operators on the sector**: the closure of the operators `A Q` with `A ∈ 𝒞_X`. -/
def sectorSpace (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  ((𝒞 X).map (LinearMap.mulRight ℂ Q)).topologicalClosure

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem mul_mem_sectorSpace (hT : T ∈ 𝒞 X) : T * Q ∈ sectorSpace 𝒞 Q X :=
  Submodule.le_topologicalClosure _ ⟨T, hT, rfl⟩

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- A closed condition holds on the sector space if it holds for the operators `A Q`. -/
theorem sectorSpace_induction {S : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (hS : IsClosed S)
    (h : ∀ A ∈ 𝒞 X, A * Q ∈ S) (hT : T ∈ sectorSpace 𝒞 Q X) : T ∈ S := by
  refine closure_minimal ?_ hS hT
  rintro _ ⟨A, hA, rfl⟩
  exact h A hA

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem continuous_matrixElement (x y : 𝔼 → κ) :
    Continuous fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x := by
  simp only [← inner_ketL2 x]
  fun_prop

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- A nonzero matrix element of a product goes through an intermediate configuration. -/
theorem exists_ne_zero_of_apply_ne_zero {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {φ : ConfigL2 𝔼 κ}
    {x : 𝔼 → κ} (h : A φ x ≠ 0) : ∃ y, A (ketL2 y) x ≠ 0 ∧ φ y ≠ 0 := by
  by_contra! h0
  refine h ?_
  rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum]
  refine (tsum_congr fun y ↦ ?_).trans tsum_zero
  by_cases h1 : A (ketL2 y) x = 0
  · rw [star_ketL2_apply, h1, star_zero, inner_zero_left]
  · rw [h0 y h1, inner_zero_right]

omit [Fintype 𝔼] [Fintype B] in
/-- An operator that preserves the energies commutes with the projections on their values. -/
theorem commute_labelCut (hQ : ∀ b x y, Q (ketL2 y) x ≠ 0 → h b x = h b y) (X : Finset 𝔼)
    (l : B → ℝ) : Commute Q (labelCut (energyLabel h I X) l) := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  change Q (labelCut _ l (ketL2 y)) x = labelCut _ l (Q (ketL2 y)) x
  rw [labelCut_ketL2, labelCut_apply]
  by_cases h0 : Q (ketL2 y) x = 0
  · rw [h0, ite_self]
    split_ifs
    exacts [h0, by rw [map_zero]; rfl]
  · have h1 : energyLabel h I X x = energyLabel h I X y := funext fun b ↦ by
      rw [energyLabel, energyLabel, hQ b x y h0]
    rw [h1]
    split_ifs
    exacts [rfl, by rw [map_zero]; rfl]

/-- The projection on a subspace commutes with the operators that preserve it together with their
adjoints. -/
theorem commute_starProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Submodule ℂ H) [F.HasOrthogonalProjection] {A : H →L[ℂ] H}
    (hA : ∀ ψ ∈ F, A ψ ∈ F) (hA' : ∀ ψ ∈ F, star A ψ ∈ F) : Commute F.starProjection A := by
  have h0 : IsSelfAdjoint F.starProjection := isSelfAdjoint_starProjection F
  have h1 : ∀ A : H →L[ℂ] H, (∀ ψ ∈ F, A ψ ∈ F) →
      F.starProjection * (A * F.starProjection) = A * F.starProjection := fun A hA ↦
    ContinuousLinearMap.ext fun ψ ↦ Submodule.starProjection_eq_self_iff.2
      (hA _ (Submodule.starProjection_apply_mem F ψ))
  have h2 := congrArg star (h1 (star A) hA')
  rw [star_mul, star_mul, star_star, h0.star_eq] at h2
  exact h2.symm.trans ((mul_assoc _ _ _).trans (h1 A hA))

omit [Fintype 𝔼] [Fintype B] in
/-- The column bound of an operator on the sector. -/
theorem hasColumn_mul_sector (hQn : ‖Q‖ ≤ 1) (hQh : ∀ b x y, Q (ketL2 y) x ≠ 0 → h b x = h b y)
    {w : (B → ℝ) → ℝ} (hT : HasColumn (energyLabel h I X) 1 T w) :
    HasColumn (energyLabel h I X) 1 (T * Q) w := fun l F ↦ by
  refine (Finset.sum_le_sum fun l' _ ↦ ?_).trans (hT l F)
  refine mul_le_mul_of_nonneg_left ?_ zero_le_one
  have h1 : labelCut (energyLabel h I X) l' * (T * Q) * labelCut (energyLabel h I X) l =
      labelCut (energyLabel h I X) l' * T * labelCut (energyLabel h I X) l * Q := by
    rw [mul_assoc, mul_assoc, (commute_labelCut hQh X l).eq]
    simp only [mul_assoc]
  rw [h1]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQn)

/-- **The reference state in a sector.** -/
theorem isReference_sectorSpace (h𝒞 : IsLocalSpace h I 𝒞) (hQs : IsSelfAdjoint Q)
    (hQQ : Q * Q = Q) (hQn : ‖Q‖ ≤ 1) (hQh : ∀ b x y, Q (ketL2 y) x ≠ 0 → h b x = h b y)
    (hQA : ∀ X, ∀ A ∈ 𝒞 X, Commute Q A) (hω : ∀ b, 1 ≤ ω b) (hh : ∀ b x, 0 ≤ h b x)
    (hSm : ∀ X Z, X ⊆ Z → Sm Z → Sm X)
    (hgap : ∀ X x, Sm X → energyLabel h I X x ≠ energyLabel h I X q →
      J ≤ excess ω h I q X (energyLabel h I X x))
    (hcap : ∀ X, Sm X → labelEnergy (energyLabel h I X q) ≤ J)
    (hdiag : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
      (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X)
    (hone : ∀ X, (∀ A ∈ 𝒞 X, A = 0) ∨ 1 ∈ 𝒞 X)
    (hconst : ∀ X, Sm X → ∀ A ∈ 𝒞 X, ∃ c : ℂ, ∀ ψ, Q ψ = ψ →
      vacCut h I q X (A (vacCut h I q X ψ)) = c • vacCut h I q X ψ)
    (hchange : ∀ X, Sm X → ∀ A ∈ 𝒞 X, ∀ ψ, Q ψ = ψ → vacCut h I q X ψ = ψ → ∀ x, A ψ x ≠ 0 →
      energyLabel h I X x ≠ energyLabel h I X q → excess ω h I q X (energyLabel h I X x) ≤
        2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X q)))
    (hΩ : ‖Ω‖ = 1) (hQΩ : Q Ω = Ω) (hΩh : ∀ x, Ω x ≠ 0 → ∀ b, h b x = h b q) :
    IsReference ω h I J q Sm (sectorSpace 𝒞 Q) Q Ω := by
  classical
  have hPQ : ∀ X, Commute Q (vacCut h I q X) := fun X ↦ commute_labelCut hQh X _
  have hPΩ : ∀ X, vacCut h I q X Ω = Ω := fun X ↦ lp.ext (funext fun x ↦ by
    rw [vacCut, labelCut_apply]
    split_ifs with hx
    · rfl
    · by_contra h0
      exact hx (funext fun b ↦ by rw [energyLabel, energyLabel, hΩh x (Ne.symm h0) b]))
  have hmulQ : ∀ X, ∀ T ∈ sectorSpace 𝒞 Q X, T * Q = T := fun X T hT ↦
    sectorSpace_induction (S := {T | T * Q = T}) (isClosed_eq (by fun_prop) continuous_id)
      (fun A _ ↦ by change A * Q * Q = A * Q; rw [mul_assoc, hQQ]) hT
  have hQmul : ∀ X, ∀ T ∈ sectorSpace 𝒞 Q X, Q * T = T := fun X T hT ↦
    sectorSpace_induction (S := {T | Q * T = T}) (isClosed_eq (by fun_prop) continuous_id)
      (fun A hA ↦ by
        change Q * (A * Q) = A * Q
        rw [← mul_assoc, (hQA X A hA).eq, mul_assoc, hQQ]) hT
  -- the constants
  have hc : ∀ X, Sm X → ∀ T ∈ sectorSpace 𝒞 Q X,
      vacCut h I q X * T * vacCut h I q X = ⟪Ω, T Ω⟫_ℂ • (vacCut h I q X * Q) := fun X hX T hT ↦ by
    refine sectorSpace_induction (S := {T | vacCut h I q X * T * vacCut h I q X =
      ⟪Ω, T Ω⟫_ℂ • (vacCut h I q X * Q)}) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun A hA ↦ ?_) hT
    obtain ⟨c, hc⟩ := hconst X hX A hA
    have h1 : ⟪Ω, (A * Q) Ω⟫_ℂ = c := by
      change ⟪Ω, A (Q Ω)⟫_ℂ = c
      have h2 := hc Ω hQΩ
      rw [hPΩ] at h2
      have h3 : ⟪Ω, vacCut h I q X (A Ω)⟫_ℂ = ⟪Ω, A Ω⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_vacCut, hPΩ]
      rw [hQΩ, ← h3, h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    change _ = _ • _
    rw [h1]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    change vacCut h I q X (A (Q (vacCut h I q X ψ))) = c • vacCut h I q X (Q ψ)
    have h4 : Q (vacCut h I q X ψ) = vacCut h I q X (Q ψ) := DFunLike.congr_fun (hPQ X).eq ψ
    rw [h4]
    exact hc (Q ψ) (DFunLike.congr_fun hQQ ψ)
  refine
    { isClosed := fun X ↦ Submodule.isClosed_topologicalClosure _
      admissible := fun X T hT ↦ ?_
      star_mem := fun X T hT ↦ ?_
      mul_mem := fun X Y hXY A hA A' hA' ↦ ?_
      commute := fun X Y hXY A hA A' hA' ↦ ?_
      one_le := hω
      nonneg := hh
      small_mono := hSm
      gap := hgap
      cap := hcap
      unit_mul := hQmul
      mul_unit := hmulQ
      isSelfAdjoint_unit := hQs
      unit_column := fun X l F ↦ ?_
      diagonal_mul := fun X T hT D g hD ↦ ?_
      const := fun X hX T hT hTs ↦ ⟨(⟪Ω, T Ω⟫_ℂ).re, ?_⟩
      change := fun X hX T hT hTP ψ x hx hxl ↦ ?_
      norm_state := hΩ
      unit_state := hQΩ
      state := hΩh }
  · intro b hb x y hxy
    by_contra hne
    refine hxy (sectorSpace_induction (S := {T | T (ketL2 y) x = 0})
      (isClosed_eq (continuous_matrixElement x y) continuous_const) (fun A hA ↦ ?_) hT)
    by_contra h0
    obtain ⟨z, hz, hz'⟩ := exists_ne_zero_of_apply_ne_zero (A := A) (φ := Q (ketL2 y)) h0
    exact hne ((h𝒞.admissible X A hA b hb x z hz).trans (hQh b z y hz'))
  · refine sectorSpace_induction (S := {T | star T ∈ sectorSpace 𝒞 Q X})
      ((Submodule.isClosed_topologicalClosure _).preimage continuous_star) (fun A hA ↦ ?_) hT
    have h1 := h𝒞.star_mem X A hA
    change star (A * Q) ∈ sectorSpace 𝒞 Q X
    rw [star_mul, hQs.star_eq, (hQA X _ h1).eq]
    exact mul_mem_sectorSpace h1
  · refine sectorSpace_induction (S := {T | T * A' ∈ sectorSpace 𝒞 Q (X ∪ Y)})
      ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun A hA ↦ ?_) hA
    refine sectorSpace_induction (S := {T | A * Q * T ∈ sectorSpace 𝒞 Q (X ∪ Y)})
      ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun A' hA' ↦ ?_) hA'
    change A * Q * (A' * Q) ∈ sectorSpace 𝒞 Q (X ∪ Y)
    rw [show A * Q * (A' * Q) = A * (Q * A') * Q by simp only [mul_assoc], (hQA Y A' hA').eq,
      show A * (A' * Q) * Q = A * A' * (Q * Q) by simp only [mul_assoc], hQQ]
    exact mul_mem_sectorSpace (h𝒞.mul_mem X Y hXY A hA A' hA')
  · refine sectorSpace_induction (S := {T | T * A' = A' * T}) (isClosed_eq (by fun_prop)
      (by fun_prop)) (fun A hA ↦ ?_) hA
    refine sectorSpace_induction (S := {T | A * Q * T = T * (A * Q)}) (isClosed_eq (by fun_prop)
      (by fun_prop)) (fun A' hA' ↦ ?_) hA'
    have h1 : Commute (A * Q) (A' * Q) := by
      refine .mul_left ?_ ?_
      · exact (h𝒞.commute X Y hXY A hA A' hA').mul_right (hQA X A hA).symm
      · exact (hQA Y A' hA').mul_right (Commute.refl Q)
    exact h1.eq
  · simp only [Pi.one_apply, one_mul]
    have h1 : ∀ l', labelCut (energyLabel h I X) l' * Q * labelCut (energyLabel h I X) l =
        if l' = l then Q * labelCut (energyLabel h I X) l else 0 := fun l' ↦ by
      rw [← (commute_labelCut hQh X l').eq, mul_assoc]
      split_ifs with h2
      · rw [h2, labelCut_mul_self]
      · rw [labelCut_mul_of_ne h2, mul_zero]
    have h2 : ‖Q * labelCut (energyLabel h I X) l‖ ≤ 1 :=
      (norm_mul_le _ _).trans (mul_le_one₀ hQn (norm_nonneg _) (norm_labelCut_le l))
    refine (Finset.sum_le_sum (g := fun l' ↦ if l' = l then 1 else 0) fun l' _ ↦ ?_).trans ?_
    · rw [h1]
      split_ifs
      exacts [h2, norm_zero.le]
    · rw [Finset.sum_ite_eq']
      split_ifs
      exacts [le_rfl, zero_le_one]
  · refine sectorSpace_induction (S := {T | D * T ∈ sectorSpace 𝒞 Q X})
      ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop)) (fun A hA ↦ ?_) hT
    change D * (A * Q) ∈ sectorSpace 𝒞 Q X
    rw [← mul_assoc]
    exact mul_mem_sectorSpace (hdiag X A hA D g hD)
  · have h1 : (((⟪Ω, T Ω⟫_ℂ).re : ℝ) : ℂ) = ⟪Ω, T Ω⟫_ℂ := by
      refine Complex.conj_eq_iff_re.1 ?_
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hTs.star_eq]
    rw [h1]
    refine ⟨hc X hX T hT, ?_⟩
    rcases hone X with h2 | h2
    · have h3 : T = 0 := sectorSpace_induction (S := {T | T = 0}) isClosed_singleton
        (fun A hA ↦ by change A * Q = 0; rw [h2 A hA, zero_mul]) hT
      rw [h3]
      simp
    · have h3 := mul_mem_sectorSpace (Q := Q) h2
      rw [one_mul] at h3
      exact Submodule.smul_mem _ _ h3
  · by_contra hne
    refine hx ?_
    have h1 : T ψ x = T (vacCut h I q X ψ) x := by
      conv_lhs => rw [← hTP]
      rfl
    rw [h1]
    refine sectorSpace_induction (S := {T | T (vacCut h I q X ψ) x = 0})
      (isClosed_eq ?_ continuous_const) (fun A hA ↦ ?_) hT
    · simp only [← inner_ketL2 x]
      fun_prop
    by_contra h0
    refine hne (hchange X hX A hA (Q (vacCut h I q X ψ)) (DFunLike.congr_fun hQQ _) ?_ x h0 hxl)
    have h2 : vacCut h I q X (Q (vacCut h I q X ψ)) = Q (vacCut h I q X (vacCut h I q X ψ)) :=
      (DFunLike.congr_fun (hPQ X).eq _).symm
    rw [h2]
    exact congrArg Q (DFunLike.congr_fun vacCut_mul_self ψ)

end PatternGap

end LGT

end
