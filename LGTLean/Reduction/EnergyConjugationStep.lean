/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStage

/-!
# The conjugation with a generator that solves the equation of first order

Let `H = H₀ + ∑_X W_X + ∑_X (K_X + K_X^*)` and let `S = ∑_X S_X` be an anti-self-adjoint sum of
local operators with `[S, H₀] = -∑_X (K_X - L_X + (K_X - L_X)^*)`. Then

`e^S H e^{-S} = H₀ + ∑_X W_X + ∑_X Q_X + ∑_X T_X`, `Q_X = [S, W]_X + L_X + L_X^*`,

where `T_X` is the sum of two series of commutators and of second order in `S`
(`LGT.PatternGap.exists_conjugation`). The theorem does not contain any decomposition with respect
to ground states; it is the common part of all steps of a block-diagonalization. The series for
`T_X` are part of the statement, because properties of `T_X` like a symmetry have to be derived
from them.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {S W K L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o w k l : Finset 𝔼 → ℝ}
  {c δ s A : ℝ}

/-- The terms of first order. -/
def firstOrder (S W L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  commFamily S W Z + (L Z + star (L Z))

/-- The terms that begin the first series. -/
def firstOrderSub (S W K L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  firstOrder S W L Z - (K Z + star (K Z))

/-- **The conjugation with the generator**, with the terms of first and of second order. -/
theorem exists_conjugation (h𝒞 : IsLocalSpace h I 𝒞) (hJ : 0 < J)
    (hW : IsBoundedFamily h I J 𝒞 W w) (hWs : ∀ X, IsSelfAdjoint (W X))
    (hWw : HasWeight c w A) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hK : IsBoundedFamily h I J 𝒞 (fun X ↦ K X + star (K X)) fun X ↦ 2 * k X)
    (hk0 : ∀ X, 0 ≤ k X) (hkw : HasWeight c k s)
    (hL : IsBoundedFamily h I J 𝒞 (fun X ↦ L X + star (L X)) fun X ↦ 2 * l X)
    (hl0 : ∀ X, 0 ≤ l X) (hlw : HasWeight c l (2 * s))
    (hSm : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (ho0 : ∀ X, 0 ≤ o X)
    (hSo : ∀ X, HasRaise h I J X (S X) (o X)) (how : HasWeight c o s) (hs0 : 0 ≤ s)
    (hG : HasEnergyCommutator (fun x ↦ ∑ b, h b x) (∑ X, S X)
      (∑ X, -(K X - L X + star (K X - L X))))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 2 * δ ≤ c) (hs : 66 * s ≤ δ) :
    ∃ (T₁ T₂ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ q : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 (firstOrder S W L) q ∧ (∀ X, IsSelfAdjoint (firstOrder S W L X)) ∧
      HasWeight (c - δ) q (16 * s / δ) ∧
      IsBoundedFamily h I J 𝒞 (fun X ↦ T₁ X + T₂ X) τ ∧ (∀ X, IsSelfAdjoint (T₁ X + T₂ X)) ∧
      HasWeight (c - 2 * δ) τ (1400 * s ^ 2 / δ ^ 2) ∧
      (∀ X, HasSum (fun n : ℕ ↦ (((n + 1 + 1).factorial : ℝ)⁻¹ : ℂ) •
        (commFamily S)^[n + 1] (firstOrderSub S W K L) X) (T₁ X)) ∧
      (∀ X, HasSum (fun n : ℕ ↦ (((n + 1).factorial : ℝ)⁻¹ : ℂ) •
        (commFamily S)^[n + 1] (fun X ↦ K X + star (K X)) X) (T₂ X)) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) (exp (∑ X, S X)) (∑ X, W X + ∑ X, (K X + star (K X)))
        (∑ X, W X + ∑ X, firstOrder S W L X + ∑ X, (T₁ X + T₂ X)) ∧
      ∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, exp (∑ X, S X) ψ ∈ F := by
  classical
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hy0 : 0 ≤ s / δ := by positivity
  have hsy : s ≤ s / δ := by rw [le_div_iff₀ hδ]; nlinarith
  let Q := firstOrder S W L
  let q : Finset 𝔼 → ℝ := fun Z ↦ 6 * commSize o w Z + 2 * l Z
  have hcomm := hW.comm h𝒞 hJ hSm ho0 hSo
  have hQb : IsBoundedFamily h I J 𝒞 Q q := hcomm.add hL
  have hQs : ∀ Z, IsSelfAdjoint (Q Z) := fun Z ↦
    (isSelfAdjoint_commFamily hSs hWs Z).add (IsSelfAdjoint.add_star_self _)
  have hqw : HasWeight (c - δ) q (16 * s / δ) := fun e ↦ by
    have h1 := ((hasWeight_commSize (c := c) (by linarith) hδ ho0 hW.nonneg how hWw hs0
      hA0).const_mul (r := 6) (by norm_num)).add ((hlw.mono hl0 (by linarith : c - δ ≤ c)
        le_rfl).const_mul (r := 2) (by norm_num))
    refine (h1 e).trans ?_
    have h2 : 6 * (2 * s * A / δ) = 12 * A * (s / δ) := by ring
    have h3 : 16 * s / δ = 16 * (s / δ) := by ring
    rw [h2, h3]; nlinarith [mul_le_mul_of_nonneg_right hA1 hy0]
  -- the interaction in the first series
  let Y := firstOrderSub S W K L
  have hYb : IsBoundedFamily h I J 𝒞 Y fun Z ↦ q Z + 2 * k Z :=
    { mem := fun Z ↦ Submodule.sub_mem _ (hQb.mem Z) (hK.mem Z)
      nonneg := fun Z ↦ add_nonneg (hQb.nonneg Z) (hK.nonneg Z)
      column := fun Z ↦ by
        have h1 := HasColumn.add (hQb.column Z) (HasColumn.smul (hK.column Z) (-1))
          fun _ ↦ zero_le_one
        rw [neg_one_smul, ← sub_eq_add_neg] at h1
        exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring) }
  have hkw2 : HasWeight (c - δ) (fun Z ↦ 2 * k Z) (2 * s) :=
    (hkw.mono hk0 (by linarith) le_rfl).const_mul (by norm_num)
  have hYw : HasWeight (c - δ) (fun Z ↦ q Z + 2 * k Z) (18 * s / δ) := fun e ↦ by
    refine ((hqw.add hkw2) e).trans ?_
    have h3 : 16 * s / δ + 2 * s = 16 * (s / δ) + 2 * s := by ring
    have h4 : 18 * s / δ = 18 * (s / δ) := by ring
    rw [h3, h4]; linarith
  -- the two series
  have hsmall : 12 * Real.exp 1 * s / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right he hs0]
  have how' : HasWeight (c - δ) o s := how.mono ho0 (by linarith) le_rfl
  obtain ⟨T₁, τ₁, hT₁b, hT₁s, hT₁, hT₁w⟩ := hYb.exists_adjoint_series h𝒞 hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hYw (by positivity) (by positivity) hsmall
    (z := fun n ↦ (((n + 1).factorial : ℝ)⁻¹ : ℂ)) fun n ↦ by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  obtain ⟨T₂, τ₂, hT₂b, hT₂s, hT₂, hT₂w⟩ := hK.exists_adjoint_series h𝒞 hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hkw2 (by positivity) (by positivity) hsmall
    (z := fun n ↦ ((n.factorial : ℝ)⁻¹ : ℂ)) fun n ↦ by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hYs : ∀ Z, IsSelfAdjoint (Y Z) := fun Z ↦ (hQs Z).sub (IsSelfAdjoint.add_star_self _)
  have hT₁a : ∀ Z, IsSelfAdjoint (T₁ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := fun n ↦ ((n + 1).factorial : ℝ)⁻¹) hSs hYs Z
      ((hT₁s Z).congr_fun fun n ↦ by push_cast; rfl)
  have hT₂a : ∀ Z, IsSelfAdjoint (T₂ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := fun n ↦ (n.factorial : ℝ)⁻¹) hSs
      (fun Z ↦ IsSelfAdjoint.add_star_self _) Z ((hT₂s Z).congr_fun fun n ↦ by push_cast; rfl)
  have hτw : HasWeight (c - 2 * δ) (fun Z ↦ τ₁ Z + τ₂ Z) (1400 * s ^ 2 / δ ^ 2) := fun e ↦ by
    have h0 := (hT₁w.add hT₂w) e
    rw [show c - δ - δ = c - 2 * δ by ring] at h0
    refine h0.trans ?_
    have h1 : 24 * Real.exp 1 * s / δ * (18 * s / δ) = Real.exp 1 * (432 * (s / δ) ^ 2) := by ring
    have h2 : 24 * Real.exp 1 * s / δ * (2 * s) = Real.exp 1 * (48 * (s / δ * s)) := by ring
    have h3 : s / δ * s ≤ (s / δ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hsy hy0
    have h5 : 1400 * s ^ 2 / δ ^ 2 = 1400 * (s / δ) ^ 2 := by ring
    rw [h1, h2, h5]
    have h4 : 0 ≤ (s / δ) ^ 2 := sq_nonneg _
    calc _ ≤ Real.exp 1 * (432 * (s / δ) ^ 2) + Real.exp 1 * (48 * (s / δ) ^ 2) := by gcongr
      _ = Real.exp 1 * (480 * (s / δ) ^ 2) := by ring
      _ ≤ 2.72 * (480 * (s / δ) ^ 2) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by linarith
  -- the unitary operator
  let Stot := ∑ X, S X
  have hStot : star Stot = -Stot := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ hSs X
  have hinv1 : exp (-Stot) * exp Stot = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, exp_zero]
  have hinv2 : exp Stot * exp (-Stot) = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, exp_zero]
  have hU : exp Stot ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
    rw [Unitary.mem_iff, star_exp, hStot]
    exact ⟨hinv1, hinv2⟩
  -- the identity
  set Gt := ∑ X, -(K X - L X + star (K X - L X)) with hGt
  have hQsum : ∑ Z, Q Z = adMap Stot (∑ X, W X) + Gt + ∑ X, (K X + star (K X)) := by
    change ∑ Z, (commFamily S W Z + (L Z + star (L Z))) = _
    rw [Finset.sum_add_distrib, sum_commFamily h𝒞 hSm hW.mem, add_assoc, hGt,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [star_sub]; abel
  have hYsum : ∑ Z, Y Z = adMap Stot (∑ X, W X) + Gt := by
    change ∑ Z, (Q Z - (K Z + star (K Z))) = _
    rw [Finset.sum_sub_distrib, hQsum]
    abel
  have hF := (summable_adMap Stot Gt).hasSum
  have hid := step_identity (K := ∑ X, (K X + star (K X))) hF
    (T₁ := ∑ Z, T₁ Z) (T₂ := ∑ Z, T₂ Z)
    (by
      rw [hYsum] at hT₁
      refine hT₁.congr_fun fun n ↦ ?_
      push_cast
      rfl)
    (by
      refine hT₂.congr_fun fun n ↦ ?_
      push_cast
      rfl)
  have hback : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      ∃ φ' : ConfigL2 𝔼 κ, ∀ x, φ' x = (∑ b, h b x : ℝ) * (star (exp Stot) ψ) x := by
    intro ψ φ hφ
    have hG' : HasEnergyCommutator (fun x ↦ ∑ b, h b x) (-Stot) (-Gt) := fun ψ φ hφ x ↦ by
      have h1 := hG ψ φ hφ x
      change Stot φ x - Gt ψ x = _ * Stot ψ x at h1
      change -(Stot φ x) - -(Gt ψ x) = _ * -(Stot ψ x)
      linear_combination -h1
    have h2 := hG'.exp_apply (summable_adMap (-Stot) (-Gt)).hasSum hφ
    rw [star_exp, hStot]
    refine ⟨exp (-Stot) φ - (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ •
      ((adMap (-Stot)) ^ n) (-Gt)) (exp (-Stot) ψ), fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, h2 x]
    ring
  have hinvar : ∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, exp Stot ψ ∈ F := by
    intro F hFc hF' ψ hψ
    have h1 : ∀ χ ∈ F, Stot χ ∈ F := fun χ hχ ↦ by
      rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun X _ ↦ hF' X _ (hSm X) χ hχ
    have h2 : ∀ n : ℕ, (Stot ^ n) ψ ∈ F := fun n ↦ by
      induction n with
      | zero => exact hψ
      | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact h1 _ ih
    have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) Stot).mapL
      (ContinuousLinearMap.apply ℂ (ConfigL2 𝔼 κ) ψ)
    exact hFc.mem_of_tendsto h3 (Eventually.of_forall fun s ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (h2 n))
  refine ⟨T₁, T₂, fun Z ↦ τ₁ Z + τ₂ Z, q, hQb, hQs, hqw, hT₁b.add hT₂b,
    fun Z ↦ (hT₁a Z).add (hT₂a Z), hτw, hT₁s, hT₂s, ⟨hU, fun ψ φ hφ x ↦ ?_, hback⟩, hinvar⟩
  have h1 := hG.exp_apply hF hφ x
  set F := ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • ((adMap Stot) ^ n) Gt with hFdef
  set A₀ := ∑ X, W X + ∑ X, (K X + star (K X)) with hA₀
  have h2 : ∑ X, W X + ∑ X, firstOrder S W L X + ∑ X, (T₁ X + T₂ X) =
      F + exp Stot * A₀ * exp (-Stot) := by
    rw [hid, ← hQsum, Finset.sum_add_distrib]
    abel
  rw [h2]
  have h5 : (exp Stot * A₀ * exp (-Stot)) (exp Stot ψ) = exp Stot (A₀ ψ) := by
    have h6 : exp Stot * A₀ * exp (-Stot) * exp Stot = exp Stot * A₀ := by
      rw [mul_assoc, hinv1, mul_one]
    exact DFunLike.congr_fun h6 ψ
  change exp Stot φ x + exp Stot (A₀ ψ) x = _ * _ +
    (F (exp Stot ψ) x + (exp Stot * A₀ * exp (-Stot)) (exp Stot ψ) x)
  rw [h5, h1]
  ring

end PatternGap

end LGT

end
