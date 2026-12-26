/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStep

/-!
# The transformation of local observables

Let `U` be the unitary operator of a block-diagonalization above local patterns. A local observable
`A` on `X₀` becomes `U A U* = A + ∑_X A'_X`, where the sum is over sets `X ⊇ X₀` and the bounds of
the `A'_X` relative to the energy decay exponentially in `|X|`
(`LGT.PatternGap.IsQuasiLocal`). This holds for the exponential of a sum of local operators
(`LGT.PatternGap.isQuasiLocal_exp`) and for products of such operators
(`LGT.PatternGap.IsQuasiLocal.mul`).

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

end PatternGap

end LGT

end
