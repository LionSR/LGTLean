/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ConjugationStep
import LGTLean.Reduction.EnergyStep

/-!
# The transformation of local observables

Let `U` be the unitary operator of a block-diagonalization above local patterns. A local observable
`A` on `X₀` becomes `U A U* = A + ∑_X A'_X`, where the sum is over sets `X ⊇ X₀` and the bounds of
the `A'_X` relative to the energy decay exponentially in `|X|`
(`LGT.PatternGap.IsQuasiLocal`). This holds for the exponential of a sum of local operators
(`LGT.PatternGap.isQuasiLocal_exp`) and for products of such operators
(`LGT.PatternGap.IsQuasiLocal.mul`).

For a bounded observable `A` on `X₀` there is also the bound `‖U A - A U‖ ≤ s |X₀| ‖A‖`
(`LGT.PatternGap.IsNearlyLocal`). It needs neither a bound relative to the energy nor that `A` is
in one of the given spaces.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}

/-- **A quasi-local transformation.** If the self-adjoint operators `W_X` vanish unless `X ⊇ X₀` and
have the weight `α` at the rate `c`, then `U (∑ W_X) U* = ∑ W_X + ∑ W'_X`, where the `W'_X` have the
same properties with the weight `r α` at the rate `c'`. -/
def IsQuasiLocal (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c c' r : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ (X₀ : Finset 𝔼) (W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w : Finset 𝔼 → ℝ) (α : ℝ),
    0 ≤ α → IsBoundedFamily h I J 𝒞 W w → (∀ X, IsSelfAdjoint (W X)) →
    (∀ X, ¬X₀ ⊆ X → W X = 0) → HasWeight c w α →
    ∃ (W' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w' : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 W' w' ∧ (∀ X, IsSelfAdjoint (W' X)) ∧
      (∀ X, ¬X₀ ⊆ X → W' X = 0) ∧ HasWeight c' w' (r * α) ∧
      U * (∑ X, W X) * star U = ∑ X, W X + ∑ X, W' X

theorem isBoundedFamily_zero (hJ : 0 < J) : IsBoundedFamily h I J 𝒞 0 0 where
  mem _ := Submodule.zero_mem _
  nonneg _ := le_rfl
  column _ := HasColumn.zero fun l ↦ by simp

theorem IsBoundedFamily.add {W W' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {w w' : Finset 𝔼 → ℝ} (hW : IsBoundedFamily h I J 𝒞 W w)
    (hW' : IsBoundedFamily h I J 𝒞 W' w') : IsBoundedFamily h I J 𝒞 (W + W') (w + w') where
  mem X := Submodule.add_mem _ (hW.mem X) (hW'.mem X)
  nonneg X := add_nonneg (hW.nonneg X) (hW'.nonneg X)
  column X := (HasColumn.add (hW.column X) (hW'.column X) fun _ ↦ zero_le_one).mono
    fun l ↦ le_of_eq (add_mul _ _ _).symm

theorem isQuasiLocal_one (hJ : 0 < J) {c c' r : ℝ} (hr : 0 ≤ r) :
    IsQuasiLocal h I J 𝒞 c c' r 1 := fun X₀ W w α hα _ _ _ _ ↦
  ⟨0, 0, isBoundedFamily_zero hJ, fun _ ↦ .zero _, fun _ _ ↦ rfl,
    fun e ↦ by simpa using mul_nonneg hr hα, by simp⟩

theorem IsQuasiLocal.mono {c c₁ c₂ r r' : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : IsQuasiLocal h I J 𝒞 c c₁ r U) (hc : c₂ ≤ c₁) (hr : r ≤ r') :
    IsQuasiLocal h I J 𝒞 c c₂ r' U := fun X₀ W w α hα hW hWs hWX hw ↦ by
  obtain ⟨W', w', h1, h2, h3, h4, h5⟩ := hU X₀ W w α hα hW hWs hWX hw
  exact ⟨W', w', h1, h2, h3, h4.mono h1.nonneg hc (mul_le_mul_of_nonneg_right hr hα), h5⟩

theorem IsQuasiLocal.mono_left {c c₀ c₁ r : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : IsQuasiLocal h I J 𝒞 c c₁ r U) (hc : c ≤ c₀) : IsQuasiLocal h I J 𝒞 c₀ c₁ r U :=
  fun X₀ W w α hα hW hWs hWX hw ↦ hU X₀ W w α hα hW hWs hWX (hw.mono hW.nonneg hc le_rfl)

/-- **The product of two quasi-local transformations.** -/
theorem IsQuasiLocal.mul {c c₁ c₂ r r' : ℝ} {U U' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU' : IsQuasiLocal h I J 𝒞 c₁ c₂ r' U') (hU : IsQuasiLocal h I J 𝒞 c c₁ r U) (hc : c₁ ≤ c)
    (hc₂ : c₂ ≤ c₁) (hr : 0 ≤ r) : IsQuasiLocal h I J 𝒞 c c₂ (r + r' * (1 + r)) (U' * U) :=
    fun X₀ W w α hα hW hWs hWX hw ↦ by
  obtain ⟨W₁, w₁, h1, h2, h3, h4, h5⟩ := hU X₀ W w α hα hW hWs hWX hw
  obtain ⟨W₂, w₂, k1, k2, k3, k4, k5⟩ := hU' X₀ (W + W₁) (w + w₁) (α + r * α) (by positivity)
    (hW.add h1) (fun X ↦ (hWs X).add (h2 X))
    (fun X hX ↦ by rw [Pi.add_apply, hWX X hX, h3 X hX, add_zero])
    ((hw.mono hW.nonneg hc le_rfl).add h4)
  refine ⟨W₁ + W₂, w₁ + w₂, h1.add k1, fun X ↦ (h2 X).add (k2 X),
    fun X hX ↦ by rw [Pi.add_apply, h3 X hX, k3 X hX, add_zero], fun e ↦ ?_, ?_⟩
  · refine (((h4.mono h1.nonneg hc₂ le_rfl).add k4) e).trans (le_of_eq ?_)
    ring
  · simp only [Pi.add_apply, Finset.sum_add_distrib] at k5 ⊢
    calc U' * U * (∑ X, W X) * star (U' * U) = U' * (U * (∑ X, W X) * star U) * star U' := by
          rw [star_mul]; simp only [mul_assoc]
      _ = _ := by rw [h5, k5, add_assoc]

/-- The commutators with an operator that contains `X₀` in its support contain it too. -/
theorem iterate_commFamily_eq_zero {S W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {X₀ : Finset 𝔼} (hW : ∀ X, ¬X₀ ⊆ X → W X = 0) (n : ℕ) :
    ∀ X, ¬X₀ ⊆ X → (commFamily S)^[n] W X = 0 := by
  induction n with
  | zero => exact hW
  | succ n ih =>
    intro Z hZ
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
    split_ifs with hXY
    · rw [ih Y fun h0 ↦ hZ (h0.trans (hXY.1 ▸ Finset.subset_union_right)), mul_zero, zero_mul,
        sub_zero]
    · rfl

/-- **The exponential of a sum of local operators is quasi-local.** -/
theorem isQuasiLocal_exp (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J)
    {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : Finset 𝔼 → ℝ} (hS : ∀ X, S X ∈ 𝒞 X)
    (hSs : ∀ X, star (S X) = -S X) (ho : ∀ X, 0 ≤ o X) (hSo : ∀ X, HasRaise h I J X (S X) (o X))
    {c δ s : ℝ} (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (hs0 : 0 ≤ s)
    (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2) :
    IsQuasiLocal h I J 𝒞 c (c - δ) (24 * Real.exp 1 * s / δ) (exp (∑ X, S X)) :=
    fun X₀ W w α hα hW hWs hWX hw ↦ by
  obtain ⟨W', w', h1, h2, h3, h4⟩ := hW.exists_adjoint_series h𝒞 hJ hS ho hSo hc hδ hs hw hs0 hα hsδ
    (z := fun n ↦ (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨W', w', h1, fun X ↦ isSelfAdjoint_of_hasSum (z := fun n ↦ (n.factorial : ℝ)⁻¹) hSs hWs X
    (h2 X), fun X hX ↦ ?_, h4, ?_⟩
  · refine (h2 X).unique ?_
    simp only [iterate_commFamily_eq_zero hWX _ X hX, smul_zero]
    exact hasSum_zero
  · have h5 : star (∑ X, S X) = -∑ X, S X := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun X _ ↦ hSs X
    rw [star_exp, h5]
    have h6 := hasSum_conj_sub (∑ X, S X) (∑ X, W X)
    have h7 := h6.unique (h3.congr_fun fun n ↦ by push_cast; rfl)
    rw [← h7]; abel

/-- **One local observable.** -/
theorem IsQuasiLocal.single {c c' r : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hQ : IsQuasiLocal h I J 𝒞 c c' r U) (X₀ : Finset 𝔼) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {α : ℝ} (hα : 0 ≤ α) (hA : A ∈ 𝒞 X₀) (hAs : IsSelfAdjoint A)
    (hAα : HasEnergyColumn h I J X₀ A α) :
    ∃ (W' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w' : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 W' w' ∧ (∀ X, IsSelfAdjoint (W' X)) ∧
      (∀ X, ¬X₀ ⊆ X → W' X = 0) ∧ HasWeight c' w' (r * (Real.exp (c * X₀.card) * α)) ∧
      U * A * star U = A + ∑ X, W' X := by
  classical
  obtain ⟨W', w', hW', hWs', hWX', hWw', hUW⟩ := hQ X₀ (Pi.single X₀ A) (Pi.single X₀ α)
    (Real.exp (c * X₀.card) * α)
    (by positivity)
    { mem := fun X ↦ by
        rcases eq_or_ne X X₀ with rfl | hX
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hX]; exact Submodule.zero_mem _
      nonneg := fun X ↦ by
        rcases eq_or_ne X X₀ with rfl | hX
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hX]
      column := fun X ↦ by
        rcases eq_or_ne X X₀ with rfl | hX
        · rwa [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hX, Pi.single_eq_of_ne hX]
          exact HasColumn.zero fun l ↦ by simp }
    (fun X ↦ by
      rcases eq_or_ne X X₀ with rfl | hX
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hX]; exact .zero _)
    (fun X hX ↦ Pi.single_eq_of_ne (fun h0 ↦ hX h0.ge) _) (fun e' ↦ by
      have h1 : ∀ X, Real.exp (c * X.card) *
          (Pi.single X₀ α : Finset 𝔼 → ℝ) X ≤
            if X = X₀ then Real.exp (c * X₀.card) * α else 0 := fun X ↦ by
        split_ifs with hX
        · subst hX
          rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hX, mul_zero]
      refine (Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_
      rw [Finset.sum_ite_eq']
      split_ifs
      exacts [le_rfl, by positivity])
  rw [Finset.sum_pi_single', ite_eq_left (Finset.mem_univ X₀)] at hUW
  exact ⟨W', w', hW', hWs', hWX', hWw', hUW⟩

omit [Fintype 𝔼] in
/-- **The quadratic form of a self-adjoint operator** with a bound relative to the energy. -/
theorem abs_inner_le_energy_add (hJ : 0 < J) {X : Finset 𝔼}
    {V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : ℝ} (hV : IsSelfAdjoint V) (hv0 : 0 ≤ v)
    (hv : HasEnergyColumn h I J X V v) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2) :
    |(⟪χ, V χ⟫_ℂ).re| ≤
      v * (∑' x, labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 + J * ‖χ‖ ^ 2) := by
  have h5 : ∀ x, v * max (labelEnergy (energyLabel h I X x)) J * ‖χ x‖ ^ 2 ≤
      v * (labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 + J * ‖χ x‖ ^ 2) := fun x ↦ by
    rw [mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (max_le ?_ ?_)
      (sq_nonneg _)) hv0
    · linarith
    · linarith [labelEnergy_nonneg (energyLabel h I X x)]
  have h6 : Summable fun x ↦ v *
      (labelEnergy (energyLabel h I X x) * ‖χ x‖ ^ 2 + J * ‖χ x‖ ^ 2) :=
    (hχ.add ((summable_norm_sq χ).mul_left J)).mul_left _
  have h7 : Summable fun x ↦ v * max (labelEnergy (energyLabel h I X x)) J * ‖χ x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg hv0
      (hJ.le.trans (le_max_right _ _))) (sq_nonneg _)) h5 h6
  refine (abs_inner_le_of_column (ℓ := energyLabel h I X)
    (w := fun l ↦ v * max (labelEnergy l) J) hV
    (fun x F ↦ by simpa using hv (energyLabel h I X x) F) h7).trans ?_
  refine (h7.tsum_le_tsum h5 h6).trans ?_
  rw [tsum_mul_left, hχ.tsum_add ((summable_norm_sq χ).mul_left J), tsum_mul_left,
    tsum_norm_sq]

/-- **Quasi-local on every larger class of local operators.** The operators that a transformation is
made of may have a symmetry that the observables do not have. -/
def IsQuasiLocalAbove (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c c' r : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), IsLocalSpace h I 𝒞' →
    (∀ X, 𝒞 X ≤ 𝒞' X) → IsQuasiLocal h I J 𝒞' c c' r U

theorem IsQuasiLocalAbove.isQuasiLocal {c c' r : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : IsQuasiLocalAbove h I J 𝒞 c c' r U) (h𝒞 : IsLocalSpace h I 𝒞) :
    IsQuasiLocal h I J 𝒞 c c' r U := hU 𝒞 h𝒞 fun _ ↦ le_rfl

theorem IsQuasiLocalAbove.mono {c c₁ c₂ r r' : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : IsQuasiLocalAbove h I J 𝒞 c c₁ r U) (hc : c₂ ≤ c₁) (hr : r ≤ r') :
    IsQuasiLocalAbove h I J 𝒞 c c₂ r' U := fun 𝒞' h𝒞' hle ↦ (hU 𝒞' h𝒞' hle).mono hc hr

theorem IsQuasiLocalAbove.mul {c c₁ c₂ r r' : ℝ} {U U' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU' : IsQuasiLocalAbove h I J 𝒞 c₁ c₂ r' U') (hU : IsQuasiLocalAbove h I J 𝒞 c c₁ r U)
    (hc : c₁ ≤ c) (hc₂ : c₂ ≤ c₁) (hr : 0 ≤ r) :
    IsQuasiLocalAbove h I J 𝒞 c c₂ (r + r' * (1 + r)) (U' * U) := fun 𝒞' h𝒞' hle ↦
  (hU' 𝒞' h𝒞' hle).mul (hU 𝒞' h𝒞' hle) hc hc₂ hr

/-! ### Bounded observables -/

/-- The norm of a self-adjoint operator is bounded by its quadratic form. -/
theorem norm_le_of_abs_re_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {o : ℝ} (ho : 0 ≤ o)
    (h : ∀ ψ, |(⟪ψ, T ψ⟫_ℂ).re| ≤ o * ‖ψ‖ ^ 2) : ‖T‖ ≤ o := by
  refine T.opNorm_le_bound ho fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne (T y) 0 with hTy | hTy
  · rw [hTy, norm_zero]; positivity
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hTy0 : 0 < ‖T y‖ := norm_pos_iff.2 hTy
  set x : H := ((‖y‖ / ‖T y‖ : ℝ) : ℂ) • T y with hx
  have hxn : ‖x‖ = ‖y‖ := by
    rw [hx, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hxT : (⟪x, T y⟫_ℂ).re = ‖y‖ * ‖T y‖ := by
    rw [hx, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    field_simp
  have hsymm : (⟪y, T x⟫_ℂ).re = (⟪x, T y⟫_ℂ).re := by
    have h1 : ⟪T y, x⟫_ℂ = ⟪y, T x⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) y x
    rw [← h1, ← inner_conj_symm, Complex.conj_re]
  have h1 := (abs_le.1 (h (x + y))).2
  have h2 := (abs_le.1 (h (x - y))).1
  have h3 := parallelogram_law_with_norm ℂ x y
  rw [map_add, inner_add_left, inner_add_right, inner_add_right] at h1
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h2
  simp only [Complex.add_re, Complex.sub_re, hsymm, hxT] at h1 h2
  rw [hxn] at h3
  have h4 : ‖y‖ * ‖T y‖ ≤ ‖y‖ * (o * ‖y‖) := by nlinarith
  exact le_of_mul_le_mul_left h4 hy0

omit [Fintype 𝔼] in
/-- The norm of an anti-self-adjoint operator with bounded columns. -/
theorem norm_le_of_hasColumn {X : Finset 𝔼} {S : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hS : star S = -S) {o : ℝ} (ho : 0 ≤ o) (hSo : HasColumn (energyLabel h I X) 1 S fun _ ↦ o) :
    ‖S‖ ≤ o := by
  have h1 : IsSelfAdjoint (Complex.I • S) := by
    rw [IsSelfAdjoint, star_smul, hS, Complex.star_def, Complex.conj_I, neg_smul_neg]
  have h2 : ‖Complex.I • S‖ = ‖S‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  rw [← h2]
  refine norm_le_of_abs_re_inner_le h1 ho fun ψ ↦ ?_
  refine (abs_inner_le_of_column (ℓ := energyLabel h I X) (w := fun _ ↦ o) h1 (fun x F ↦ ?_)
    ((summable_norm_sq ψ).mul_left o)).trans (le_of_eq ?_)
  · have h3 := (hSo.smul Complex.I) (energyLabel h I X x) F
    simpa using h3
  · rw [tsum_mul_left, tsum_norm_sq]

/-- **`U` is nearly local**: `‖U A - A U‖ ≤ s |X₀| ‖A‖` for every bounded `A` that commutes with the
operators of the sets that do not meet `X₀`. -/
def IsNearlyLocal (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (s : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ (X₀ : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
    (∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ 𝒞 X, Commute T A) → ‖U * A - A * U‖ ≤ s * X₀.card * ‖A‖

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem IsNearlyLocal.mono [DecidableEq 𝔼] {s s' : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : IsNearlyLocal 𝒞 s U) (hs : s ≤ s') : IsNearlyLocal 𝒞 s' U := fun X₀ A hA ↦
  (hU X₀ A hA).trans (by gcongr)

omit [Fintype 𝔼] in
theorem IsNearlyLocal.mul {s s' : ℝ} {U U' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU' : IsNearlyLocal 𝒞 s' U') (hU : IsNearlyLocal 𝒞 s U) (h1 : ‖U‖ ≤ 1) (h1' : ‖U'‖ ≤ 1) :
    IsNearlyLocal 𝒞 (s + s') (U' * U) := fun X₀ A hA ↦ by
  have h2 : U' * U * A - A * (U' * U) = U' * (U * A - A * U) + (U' * A - A * U') * U := by
    noncomm_ring
  rw [h2]
  calc _ ≤ ‖U'‖ * ‖U * A - A * U‖ + ‖U' * A - A * U'‖ * ‖U‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 1 * (s * X₀.card * ‖A‖) + s' * X₀.card * ‖A‖ * 1 := by
        refine add_le_add (mul_le_mul h1' (hU X₀ A hA) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hU' X₀ A hA) h1 (norm_nonneg _) ((norm_nonneg _).trans (hU' X₀ A hA)))
    _ = _ := by ring

/-- **The exponential of a sum of local operators is nearly local.** -/
theorem isNearlyLocal_exp {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : Finset 𝔼 → ℝ}
    (hS : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (ho : ∀ X, 0 ≤ o X)
    (hSo : ∀ X, HasRaise h I J X (S X) (o X)) {c s : ℝ} (hc : 0 ≤ c) (hs : HasWeight c o s) :
    IsNearlyLocal 𝒞 (2 * s) (exp (∑ X, S X)) := fun X₀ A hA ↦ by
  set Stot := ∑ X, S X with hStotdef
  have hStot : star Stot = -Stot := by
    rw [hStotdef, star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ hSs X
  have hinv : exp (-Stot) * exp Stot = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, exp_zero]
  have hn : ‖exp Stot‖ ≤ 1 := by
    have h1 := CStarRing.norm_star_mul_self (x := exp Stot)
    rw [star_exp, hStot, hinv] at h1
    have h2 : ‖(1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (exp Stot)]
  have h1 : exp Stot * A - A * exp Stot = (exp Stot * A * exp (-Stot) - A) * exp Stot := by
    rw [sub_mul, mul_assoc, hinv, mul_one]
  have h2 : ‖⁅Stot, A⁆‖ ≤ 2 * s * X₀.card * ‖A‖ := by
    have h3 : ⁅Stot, A⁆ = ∑ X, (S X * A - A * S X) := by
      rw [Ring.lie_def, hStotdef, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    have h4 : ∀ X, ‖S X * A - A * S X‖ ≤ ∑ e ∈ X₀,
        if e ∈ X then 2 * ‖A‖ * (Real.exp (c * X.card) * o X) else 0 := fun X ↦ by
      have h0 : ∀ e ∈ X₀, 0 ≤ if e ∈ X then 2 * ‖A‖ * (Real.exp (c * X.card) * o X) else 0 :=
        fun e _ ↦ by
          split_ifs
          · have := ho X
            positivity
          · exact le_rfl
      by_cases hX : (X ∩ X₀).Nonempty
      · obtain ⟨e, he⟩ := hX
        rw [Finset.mem_inter] at he
        refine le_trans ?_ (Finset.single_le_sum h0 he.2)
        rw [ite_eq_left he.1]
        have h5 := norm_le_of_hasColumn (hSs X) (ho X) (hSo X).column
        have h6 : o X ≤ Real.exp (c * X.card) * o X :=
          le_mul_of_one_le_left (ho X) (Real.one_le_exp (by positivity))
        calc _ ≤ ‖S X‖ * ‖A‖ + ‖A‖ * ‖S X‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ = 2 * ‖A‖ * ‖S X‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
      · rw [(hA X hX _ (hS X)).eq, sub_self, norm_zero]
        exact Finset.sum_nonneg h0
    rw [h3]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h4 X).trans ?_)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (2 * ‖A‖ * s) fun e _ ↦ ?_).trans (le_of_eq ?_)
    · rw [← Finset.sum_filter, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs e) (by positivity)
    · rw [nsmul_eq_mul]; ring
  rw [h1]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans ?_)
  exact (norm_exp_conj_sub_le hStot A).trans h2

end PatternGap

end LGT

end
