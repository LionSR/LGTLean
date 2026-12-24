/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianU1BCSFunctions
import LGTLean.Examples.PEPS.GaussianU1ParentHamiltonian
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The three-parameter family of the source is not the most general one

The source parametrizes the rotation invariant states `|ψ(T)⟩` by five complex numbers
`t, x, y, z, w` (Statement `lemma:rot`) and reduces them to `t, y, z` by the condition
`τ_{ij} = -τ_{ji}`, which is to express the invariance under translations. All states of the
five-parameter family are invariant under translations
(`LGT.FermionicPEPS.StaggeredU1.translation_ungauged`). Here it is shown that they are not all
multiples of states of the three-parameter family.

The method is the BCS form of the state: two nonzero staggered states are proportional if and only
if the functions `[α(k) : β(k)]` agree at all momenta of the torus
(`LGT.FermionicPEPS.StaggeredU1.exists_projectedState_eq_smul_iff`). For `x = y = 0` the functions
are short (`LGT.FermionicPEPS.StaggeredU1.alpha_rotForm_zero`,
`LGT.FermionicPEPS.StaggeredU1.beta_rotForm_zero`). In the three-parameter family

* `β(π/2, π/2) = 0` if `α(π/2, π/2) = 0`
  (`LGT.FermionicPEPS.StaggeredU1.bcsBetaFun_eq_zero_of_bcsAlphaFun`);
* if `β(q, 0) = 0` for two momenta `q` with different cosines and `sin q ≠ 0`, then `β = 0`
  identically, or the state vanishes (`LGT.FermionicPEPS.StaggeredU1.betaFactor_eq_zero_or`).

A state of the five-parameter family violates the first relation on every torus of length divisible
by four (`LGT.FermionicPEPS.StaggeredU1.projectedState_ne_smul_of_four_dvd`), and another one the
second on every even torus of length at least six
(`LGT.FermionicPEPS.StaggeredU1.projectedState_ne_smul_of_six_le`). On the torus of length two all
staggered states are multiples of the vacuum
(`LGT.FermionicPEPS.StaggeredU1.exists_projectedState_eq_smul_two`), so length four is the smallest
one with a counterexample.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
498–532 and 612–663. The refuted statement is recorded in
`docs/paper-gaps/zbwc15_translation_condition.tex`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

variable {L : ℕ}

/-! ### When two staggered states are proportional -/

section Proportional

variable [NeZero L] {s : ZMod L × ZMod L → ℤˣ}
  (h₁ : ∀ x, s (x + (1, 0)) = -s x) (h₂ : ∀ x, s (x + (0, 1)) = -s x)

include h₁ h₂

/-- **The staggered state is zero if and only if `α` and `β` have a common zero.** -/
theorem projectedState_ne_zero_iff (T : Matrix (Fin 5) (Fin 4) ℂ) :
    (state s T).projectedState 1 ≠ 0 ↔
      ∀ χ : AddChar (ZMod L × ZMod L) ℂ, alpha T χ ≠ 0 ∨ beta T χ ≠ 0 := by
  classical
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_representatives (κ := AddChar (ZMod L × ZMod L) ℂ) (ν := (- ·)) neg_involutive
  rw [projectedState_eq_bcsState h₁ h₂ T hQ hQ']
  constructor
  · intro h χ
    by_contra! hχ
    refine h ?_
    by_cases h1 : -χ = χ
    · have h2 : alphaUnpaired T χ = 0 := by
        have h3 := alphaUnpaired_sq T h1
        rw [hχ.1] at h3
        exact pow_eq_zero_iff two_ne_zero |>.mp h3
      have h3 : ∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T χ = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, h1⟩) h2
      rw [h3, zero_smul, LinearMap.map_zero₂]
    · rcases hQ' χ h1 with h2 | h2
      · rw [bcsState_eq_zero h2 hχ.1 hχ.2, smul_zero, LinearMap.map_zero₂]
      · rw [bcsState_eq_zero h2 ((alpha_neg T χ).trans hχ.1)
          ((beta_neg T χ).trans (by rw [hχ.2, neg_zero])), smul_zero, LinearMap.map_zero₂]
  · intro h
    refine prodVec_ne_zero (smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun χ hχ h1 ↦ ?_)
      (bcsState_ne_zero (momentumModes_mul_conjTranspose _) neg_involutive hQ
        (fun k _ ↦ modeC_one _ k) (fun χ _ ↦ h χ) one_ne_zero)) one_ne_zero
    have h2 := (Finset.mem_filter.mp hχ).2
    rcases h χ with h3 | h3
    · exact h3 (by rw [← alphaUnpaired_sq T h2, h1, zero_pow two_ne_zero])
    · have h4 := beta_neg T χ
      rw [h2] at h4
      exact h3 (self_eq_neg.mp h4)

/-- **The function `[α(k) : β(k)]` determines the staggered state up to a factor, and is determined
by it**: two nonzero states are proportional if and only if `α β' = α' β` for all momenta. -/
theorem exists_projectedState_eq_smul_iff {T T' : Matrix (Fin 5) (Fin 4) ℂ}
    (h : (state s T).projectedState 1 ≠ 0) (h' : (state s T').projectedState 1 ≠ 0) :
    (∃ z : ℂ, (state s T).projectedState 1 = z • (state s T').projectedState 1) ↔
      ∀ χ : AddChar (ZMod L × ZMod L) ℂ, alpha T χ * beta T' χ = alpha T' χ * beta T χ := by
  classical
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_representatives (κ := AddChar (ZMod L × ZMod L) ℂ) (ν := (- ·)) neg_involutive
  have hU := momentumModes_mul_conjTranspose (matterModes L)
  have e := projectedState_eq_bcsState h₁ h₂ T hQ hQ'
  have e' := projectedState_eq_bcsState h₁ h₂ T' hQ hQ'
  set a := ∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T χ
  set a' := ∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T' χ
  set v := bcsState (momentumModes (matterModes L)) (- ·) (alpha T) (beta T) Q 1 with hv
  set v' := bcsState (momentumModes (matterModes L)) (- ·) (alpha T') (beta T') Q 1 with hv'
  have ha : a ≠ 0 := fun h1 ↦ h (by rw [e, h1, zero_smul, LinearMap.map_zero₂])
  have ha' : a' ≠ 0 := fun h1 ↦ h' (by rw [e', h1, zero_smul, LinearMap.map_zero₂])
  have hv0 : v ≠ 0 := fun h1 ↦ h (by rw [e, h1, smul_zero, LinearMap.map_zero₂])
  constructor
  · rintro ⟨z, hz⟩ χ
    have h1 : v = (a⁻¹ * (z * a')) • v' := by
      have h2 : a • v - (z * a') • v' = 0 := by
        by_contra h3
        rw [e, e', ← LinearMap.map_smul₂, smul_smul, ← sub_eq_zero, ← LinearMap.map_sub₂] at hz
        exact prodVec_ne_zero h3 one_ne_zero hz
      rw [mul_smul, ← sub_eq_zero.mp h2, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have h2 : ∀ χ ∈ Q, alpha T χ * beta T' χ = alpha T' χ * beta T χ := fun χ hχ ↦
      mul_eq_mul_of_bcsState_eq_smul hU neg_involutive hQ (fun k _ ↦ modeC_one _ k) h1 hv0 hχ
    by_cases h3 : -χ = χ
    · have h4 : ∀ T : Matrix (Fin 5) (Fin 4) ℂ, beta T χ = 0 := fun T ↦ by
        have h5 := beta_neg T χ
        rw [h3] at h5
        exact self_eq_neg.mp h5
      rw [h4, h4, mul_zero, mul_zero]
    · rcases hQ' χ h3 with h4 | h4
      · exact h2 χ h4
      · have h5 := h2 _ h4
        rw [alpha_neg, alpha_neg, beta_neg, beta_neg] at h5
        linear_combination -h5
  · intro h1
    obtain ⟨z, hz⟩ := exists_bcsState_eq_smul (U := momentumModes (matterModes L)) (ν := (- ·))
      (S := Q) (fun χ _ ↦ (projectedState_ne_zero_iff h₁ h₂ T').mp h' χ) (fun χ _ ↦ h1 χ) 1
    rw [← hv, ← hv'] at hz
    refine ⟨a * z * a'⁻¹, ?_⟩
    rw [e, e', ← LinearMap.map_smul₂, smul_smul, inv_mul_cancel_right₀ ha', mul_smul, hz]

end Proportional

/-! ### States of the five-parameter family with `x = y = 0` -/

section Family

variable {e f : ℂ} (he : e ≠ 0) (hf : f ≠ 0) (z w : ℂ)

include he hf

private theorem det_zw :
    (rotMomentum e e⁻¹ f f⁻¹ 0 0 z w).det =
      (1 + (z ^ 2 + w ^ 2) ^ 2 -
          2 * (z ^ 2 + w ^ 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2)) ^ 2 -
        4 * (z ^ 2 - w ^ 2) ^ 2 * ((e⁻¹ - e) / 2) ^ 2 * ((f⁻¹ - f) / 2) ^ 2 := by
  rw [det_four]
  simp only [rotMomentum, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  field_simp
  ring

local notation "μ" => minorFour (rotMomentum e e⁻¹ f f⁻¹ 0 0 z w)

private theorem minors_zw {M A B : ℂ}
    (hM : M = 1 + (z ^ 2 + w ^ 2) ^ 2 -
      2 * (z ^ 2 + w ^ 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2))
    (hA : A = (e⁻¹ - e) / 2) (hB : B = (f⁻¹ - f) / 2) :
    μ 0 0 - μ 1 1 = -4 * (z * w) * B * (M - 2 * (z ^ 2 - w ^ 2) * A * B) ∧
      μ 0 1 + μ 1 0 = (2 * A - 2 * (z ^ 2 - w ^ 2) * B) * (M - 2 * (z ^ 2 - w ^ 2) * A * B) ∧
      μ 2 2 - μ 3 3 = -4 * (z * w) * A * (M + 2 * (z ^ 2 - w ^ 2) * A * B) ∧
      μ 2 3 + μ 3 2 = (-2 * B - 2 * (z ^ 2 - w ^ 2) * A) * (M + 2 * (z ^ 2 - w ^ 2) * A * B) ∧
      μ 0 2 = 0 ∧ μ 2 0 = 0 ∧ μ 0 3 = 0 ∧ μ 3 0 = 0 ∧ μ 1 2 = 0 ∧ μ 2 1 = 0 ∧ μ 1 3 = 0 ∧
        μ 3 1 = 0 := by
  subst hM hA hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [rotMomentum, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  all_goals
    field_simp
    ring

private theorem quadraticForm_zw {ηp : ℂ} (hp : ηp ^ 2 = Complex.I) :
    (![1, ηp ^ 2, ηp, ηp ^ 3] : Fin 4 → ℂ) ⬝ᵥ
        (rotMomentum e e⁻¹ f f⁻¹ 0 0 z w).adjugate *ᵥ ![1, ηp ^ 2, ηp, ηp ^ 3] =
      -((2 + 4 * (z * w) - 2 * Complex.I * (z ^ 2 - w ^ 2)) *
          (1 + (z ^ 2 + w ^ 2) ^ 2 -
            2 * (z ^ 2 + w ^ 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2)) *
          (Complex.I * ((e⁻¹ - e) / 2) + (f⁻¹ - f) / 2) -
        2 * (z ^ 2 - w ^ 2) * (2 - 4 * (z * w) + 2 * Complex.I * (z ^ 2 - w ^ 2)) *
          ((e⁻¹ - e) / 2) * ((f⁻¹ - f) / 2) *
          (Complex.I * ((e⁻¹ - e) / 2) - (f⁻¹ - f) / 2)) := by
  have h3 : ηp ^ 3 = Complex.I * ηp := by rw [pow_succ, hp]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ :=
    minors_zw he hf z w rfl rfl rfl
  rw [dotProduct_adjugate_mulVec_four, h3, hp]
  simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, m5, m6, m7, m8, m9, m10, m11, m12]
  generalize rotMomentum e e⁻¹ f f⁻¹ 0 0 z w = N at *
  generalize 1 + (z ^ 2 + w ^ 2) ^ 2 -
    2 * (z ^ 2 + w ^ 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) = M at *
  generalize (e⁻¹ - e) / 2 = A at *
  generalize (f⁻¹ - f) / 2 = B at *
  linear_combination m1 - Complex.I * m2 + Complex.I * m3 + m4 +
    (minorFour N 2 2 - Complex.I * (minorFour N 2 3 + minorFour N 3 2) +
      Complex.I ^ 2 * minorFour N 3 3) * hp +
    (minorFour N 1 1 + Complex.I * minorFour N 3 3 - (minorFour N 2 3 + minorFour N 3 2) -
      2 * (z ^ 2 - w ^ 2) * A * M - 4 * (z ^ 2 - w ^ 2) ^ 2 * A ^ 2 * B) * Complex.I_sq

end Family

section Values

variable {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ}
  (hx : χ (1, 0) = Complex.exp (kx * Complex.I))
  (hy : χ (0, 1) = Complex.exp (ky * Complex.I))

include hx hy

/-- **The function `α` of the matrices with `x = y = 0`.** -/
theorem alpha_rotForm_zero (ηp t z w : ℂ) :
    alpha (U1.rotForm ηp 1 1 t 0 0 z w) χ =
      (1 + (z ^ 2 + w ^ 2) ^ 2 - 2 * (z ^ 2 + w ^ 2) * Complex.cos kx * Complex.cos ky) ^ 2 -
        4 * (z ^ 2 - w ^ 2) ^ 2 * Complex.sin kx ^ 2 * Complex.sin ky ^ 2 := by
  have hc : ∀ k : ℂ, (Complex.exp (k * Complex.I) + (Complex.exp (k * Complex.I))⁻¹) / 2 =
      Complex.cos k := fun k ↦ by rw [Complex.cos, ← Complex.exp_neg, neg_mul]
  have hs : ∀ k : ℂ, ((Complex.exp (k * Complex.I))⁻¹ - Complex.exp (k * Complex.I)) / 2 =
      -Complex.I * Complex.sin k := fun k ↦ by
    rw [Complex.sin, ← Complex.exp_neg, neg_mul k]
    linear_combination ((Complex.exp (-(k * Complex.I)) - Complex.exp (k * Complex.I)) / 2) *
      Complex.I_sq
  rw [alpha, virtualMomentum_rotForm, apply_neg_e₁, apply_neg_e₂, hx, hy,
    det_zw (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), hc, hc, hs, hs]
  linear_combination (-4 * (z ^ 2 - w ^ 2) ^ 2 * Complex.sin kx ^ 2 * Complex.sin ky ^ 2 *
    (Complex.I ^ 2 - 1)) * Complex.I_sq

/-- **The function `β` of the matrices with `x = y = 0`**, for `η_p² = i`. -/
theorem beta_rotForm_zero {ηp : ℂ} (hp : ηp ^ 2 = Complex.I) (t z w : ℂ) :
    beta (U1.rotForm ηp 1 1 t 0 0 z w) χ =
      t ^ 2 * ((2 + 4 * (z * w) - 2 * Complex.I * (z ^ 2 - w ^ 2)) *
          (1 + (z ^ 2 + w ^ 2) ^ 2 - 2 * (z ^ 2 + w ^ 2) * Complex.cos kx * Complex.cos ky) *
          (Complex.sin kx - Complex.I * Complex.sin ky) +
        2 * (z ^ 2 - w ^ 2) * (2 - 4 * (z * w) + 2 * Complex.I * (z ^ 2 - w ^ 2)) *
          Complex.sin kx * Complex.sin ky * (Complex.sin kx + Complex.I * Complex.sin ky)) := by
  have hc : ∀ k : ℂ, (Complex.exp (-k * Complex.I) + (Complex.exp (-k * Complex.I))⁻¹) / 2 =
      Complex.cos k := fun k ↦ by
    rw [Complex.cos, ← Complex.exp_neg, neg_mul, neg_neg, add_comm]
  have hs : ∀ k : ℂ, ((Complex.exp (-k * Complex.I))⁻¹ - Complex.exp (-k * Complex.I)) / 2 =
      Complex.I * Complex.sin k := fun k ↦ by
    rw [Complex.sin, ← Complex.exp_neg, neg_mul k, neg_neg]
    linear_combination ((Complex.exp (-(k * Complex.I)) - Complex.exp (k * Complex.I)) / 2) *
      -Complex.I_sq
  have hx' : (-χ) (1, 0) = Complex.exp (-kx * Complex.I) := by
    rw [AddChar.neg_apply, Prod.neg_mk, neg_zero, apply_neg_e₁, hx, ← Complex.exp_neg, neg_mul]
  have hy' : (-χ) (0, 1) = Complex.exp (-ky * Complex.I) := by
    rw [AddChar.neg_apply, Prod.neg_mk, neg_zero, apply_neg_e₂, hy, ← Complex.exp_neg, neg_mul]
  have h4 : ηp ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hp, Complex.I_sq]
  have h0 : ηp ≠ 0 := fun h ↦ by simp [h] at h4
  have h3 : U1.rotForm ηp 1 1 t 0 0 z w 0 = t • ![1, ηp ^ 2, ηp, ηp ^ 3] := by
    rw [U1.rotForm_one_one]
    have i1 : -(ηp ^ 2)⁻¹ = ηp ^ 2 := by
      field_simp
      linear_combination -h4
    have i2 : -(ηp ^ 3)⁻¹ = ηp := by
      field_simp
      linear_combination -h4
    have i3 : -ηp⁻¹ = ηp ^ 3 := by
      field_simp
      linear_combination -h4
    rw [i1, i2, i3]
    ext i
    fin_cases i <;> simp [mul_comm]
  rw [beta, h3, mulVec_smul, smul_dotProduct, dotProduct_smul, virtualMomentum_rotForm,
    apply_neg_e₁, apply_neg_e₂, hx', hy',
    quadraticForm_zw (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) _ _ hp, hc, hc, hs, hs,
    smul_eq_mul, smul_eq_mul]
  generalize Complex.sin kx = sx
  generalize Complex.sin ky = sy
  generalize 1 + (z ^ 2 + w ^ 2) ^ 2 - 2 * (z ^ 2 + w ^ 2) * Complex.cos kx * Complex.cos ky = M
  linear_combination (t ^ 2 * (-(2 + 4 * (z * w) - 2 * Complex.I * (z ^ 2 - w ^ 2)) * M * sx +
    2 * (z ^ 2 - w ^ 2) * (2 - 4 * (z * w) + 2 * Complex.I * (z ^ 2 - w ^ 2)) * sx * sy *
      (Complex.I ^ 2 * sx - Complex.I * sy - sx))) * Complex.I_sq

end Values

/-! ### Two relations between `α` and `β` in the three-parameter family -/

/-- **In the three-parameter family `β` vanishes at `(π/2, π/2)` if `α` does.** -/
theorem bcsBetaFun_eq_zero_of_bcsAlphaFun (t : ℂ) {y z kx ky : ℂ} (hx : Complex.cos kx = 0)
    (hy : Complex.cos ky = 0) (h : bcsAlphaFun y z kx ky = 0) : bcsBetaFun t y z kx ky = 0 := by
  have h1 : y ^ 4 - 2 * y ^ 2 * z ^ 2 + 2 * y ^ 2 + z ^ 4 + 1 = 0 := by
    rw [bcsAlphaFun_eq, hx, hy] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h)
  rw [bcsBetaFun_eq, hx, hy, betaFactor, coeffB₁]
  linear_combination (2 * t ^ 2 * (Complex.sin kx - Complex.I * Complex.sin ky) *
    (y ^ 2 - 2 * y * z + z ^ 2 + 1)) * h1

/-- **In the three-parameter family the zeros of `β` on the line `k_y = 0` are exceptional**: if the
factor `b(a, 1)` of `β` vanishes for two values of `a`, then `b = 0` identically, or `z = 0` and
`y² = 1`. -/
theorem betaFactor_eq_zero_or {y z a a' : ℂ} (haa : a ≠ a') (h : betaFactor y z a 1 = 0)
    (h' : betaFactor y z a' 1 = 0) :
    (∀ c d, betaFactor y z c d = 0) ∨ z = 0 ∧ y ^ 2 = 1 := by
  have hW : z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3) = 0 := by
    rw [betaFactor] at h h'
    exact (mul_eq_zero.mp (by linear_combination (h' - h) / 2 :
      (a - a') * (z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)) = 0)).resolve_left
        (sub_ne_zero.mpr haa)
  have hC : coeffB₁ y z + 2 * (y * (z - y) * (1 + y ^ 2 - z ^ 2)) = 0 := by
    rw [betaFactor] at h
    linear_combination h + 2 * a * hW
  by_cases hz : z = 0
  · subst hz
    have h1 : (1 + y ^ 2) * (1 - y ^ 2) ^ 2 = 0 := by
      rw [coeffB₁] at hC
      linear_combination hC
    rcases mul_eq_zero.mp h1 with h2 | h2
    · refine Or.inl fun c d ↦ ?_
      rw [betaFactor, coeffB₁]
      linear_combination (1 + y ^ 4 - 2 * y ^ 2 * (2 * d ^ 2 - 1)) * h2
    · exact Or.inr ⟨rfl, by linear_combination -(pow_eq_zero_iff two_ne_zero |>.mp h2)⟩
  · refine Or.inl ?_
    have h1 := (mul_eq_zero.mp hW).resolve_left hz
    rw [coeffB₁] at hC
    have g2 : 8 * y = z * (3 * z ^ 4 + 10 * z ^ 2 + 7) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hz) ?_
      linear_combination (-(3 * y ^ 5 * z ^ 3 + 4 * y ^ 5 * z - 12 * y ^ 4 * z ^ 4 -
        28 * y ^ 4 * z ^ 2 + 32 * y ^ 4 - 6 * y ^ 3 * z ^ 5 - 14 * y ^ 3 * z ^ 3 - 32 * y ^ 3 * z +
        24 * y ^ 2 * z ^ 6 + 56 * y ^ 2 * z ^ 4 - 52 * y ^ 2 * z ^ 2 + 3 * y * z ^ 7 +
        28 * y * z ^ 5 + 83 * y * z ^ 3 - 36 * y * z - 12 * z ^ 8 - 40 * z ^ 6 + 4 * z ^ 4 +
        72 * z ^ 2 - 32) / 16) * h1 +
        ((6 * y ^ 2 * z ^ 3 + 8 * y ^ 2 * z - 21 * y * z ^ 4 - 52 * y * z ^ 2 + 64 * y -
        12 * z ^ 5 - 40 * z ^ 3 - 32 * z) / 16) * hC
    have g1 : 8 * y ^ 2 - 8 * y * z - 7 * z ^ 6 - 18 * z ^ 4 - 19 * z ^ 2 - 8 = 0 := by
      linear_combination (-(7 * y ^ 5 * z ^ 2 + 4 * y ^ 5 - 28 * y ^ 4 * z ^ 3 - 44 * y ^ 4 * z -
        14 * y ^ 3 * z ^ 4 - 22 * y ^ 3 * z ^ 2 - 64 * y ^ 3 + 56 * y ^ 2 * z ^ 5 +
        88 * y ^ 2 * z ^ 3 + 28 * y ^ 2 * z + 7 * y * z ^ 6 + 60 * y * z ^ 4 + 151 * y * z ^ 2 -
        4 * y - 28 * z ^ 7 - 72 * z ^ 5 - 44 * z ^ 3 + 104 * z) / 16) * h1 +
        ((14 * y ^ 2 * z ^ 2 + 8 * y ^ 2 - 49 * y * z ^ 3 - 84 * y * z - 28 * z ^ 4 -
        72 * z ^ 2 - 128) / 16) * hC
    have hy : y = z * (3 * z ^ 4 + 10 * z ^ 2 + 7) / 8 := by linear_combination g2 / 8
    have r1 : (z ^ 2 + 1) ^ 3 * (27 * z ^ 8 + 189 * z ^ 6 + 333 * z ^ 4 - 53 * z ^ 2 - 192) =
        0 := by
      refine mul_left_cancel₀ hz ?_
      rw [hy] at h1
      linear_combination 256 * h1
    have r2 : (z ^ 2 + 1) ^ 3 * (9 * z ^ 4 + 33 * z ^ 2 - 64) = 0 := by
      rw [hy] at g1
      linear_combination 8 * g1
    have hv : z ^ 2 + 1 = 0 := by
      by_contra hv
      have e1 := (mul_eq_zero.mp r1).resolve_left (pow_ne_zero 3 hv)
      have e2 := (mul_eq_zero.mp r2).resolve_left (pow_ne_zero 3 hv)
      refine one_ne_zero (α := ℂ) ?_
      linear_combination (9 * (z ^ 2 + 13) / 131584) * e1 -
        ((27 * z ^ 6 + 441 * z ^ 4 + 1365 * z ^ 2 + 2407) / 131584) * e2
    have hy0 : y = 0 := by
      rw [hy]
      linear_combination (z * (3 * z ^ 2 + 7) / 8) * hv
    intro c d
    rw [betaFactor, coeffB₁, hy0]
    linear_combination (1 + z ^ 4 - 2 * z ^ 2 * c * d) * hv

/-! ### The three-parameter family is not the most general one -/

section MostGeneral

variable [NeZero L]

/-- The momenta `(2πa/L, 2πb/L)`. -/
theorem exists_addChar (a b : ℤ) :
    ∃ χ : AddChar (ZMod L × ZMod L) ℂ,
      χ (1, 0) = Complex.exp (((2 * Real.pi * a / L : ℝ) : ℂ) * Complex.I) ∧
        χ (0, 1) = Complex.exp (((2 * Real.pi * b / L : ℝ) : ℂ) * Complex.I) := by
  have h : ∀ j : ℤ, ZMod.stdAddChar (N := L) (j : ZMod L) =
      Complex.exp (((2 * Real.pi * j / L : ℝ) : ℂ) * Complex.I) := fun j ↦ by
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  refine ⟨((ZMod.stdAddChar.mulShift (a : ZMod L)).compAddMonoidHom (AddMonoidHom.fst _ _)) *
    ((ZMod.stdAddChar.mulShift (b : ZMod L)).compAddMonoidHom (AddMonoidHom.snd _ _)), ?_, ?_⟩
  · simp [AddChar.mulShift_apply, h]
  · simp [AddChar.mulShift_apply, h]

/-- The invariant behind the counterexamples: a nonzero state of the five-parameter family that is a
multiple of a state of the three-parameter family has the same function `[α : β]`, and the latter
has no common zero of `α` and `β`. -/
private theorem of_eq_smul (hL : 2 ∣ L) {T : Matrix (Fin 5) (Fin 4) ℂ} {t y z c : ℂ}
    (h0 : (state (stagger hL) T).projectedState 1 ≠ 0)
    (h : (state (stagger hL) T).projectedState 1 = c • (state (stagger hL)
      (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)).projectedState 1)
    {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ} (hx : χ (1, 0) = Complex.exp (kx * Complex.I))
    (hy : χ (0, 1) = Complex.exp (ky * Complex.I)) :
    (bcsAlphaFun y z kx ky ≠ 0 ∨ bcsBetaFun t y z kx ky ≠ 0) ∧
      alpha T χ * bcsBetaFun t y z kx ky = bcsAlphaFun y z kx ky * beta T χ := by
  have h' : (state (stagger hL) (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I))
      t y z)).projectedState 1 ≠ 0 := fun h1 ↦ h0 (by rw [h, h1, smul_zero])
  have h1 := (projectedState_ne_zero_iff (stagger_add_e₁ hL) (stagger_add_e₂ hL) _).mp h' χ
  have h2 := (exists_projectedState_eq_smul_iff (stagger_add_e₁ hL) (stagger_add_e₂ hL)
    h0 h').mp ⟨c, h⟩ χ
  rw [alpha_translationForm hx hy, beta_translationForm hx hy] at h1 h2
  exact ⟨h1, h2⟩

private theorem exp_quarter_sq' : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I := by
  rw [← Complex.exp_natCast_mul]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

private theorem ne_zero_of_real {T : Matrix (Fin 5) (Fin 4) ℂ} (hL : 2 ∣ L)
    (h : ∀ (χ : AddChar (ZMod L × ZMod L) ℂ) (kx ky : ℝ), χ (1, 0) = Complex.exp (kx * Complex.I) →
      χ (0, 1) = Complex.exp (ky * Complex.I) → alpha T χ = 0 → beta T χ ≠ 0) :
    (state (stagger hL) T).projectedState 1 ≠ 0 := by
  refine (projectedState_ne_zero_iff (stagger_add_e₁ hL) (stagger_add_e₂ hL) _).mpr fun χ ↦ ?_
  obtain ⟨kx, ky, hx, hy⟩ := exists_momentum χ
  exact or_iff_not_imp_left.mpr fun h1 ↦ h χ kx ky hx hy (not_not.mp h1)

/-- **A counterexample on tori whose length is divisible by four**: `t = 1`, `x = y = 0`, `z = 1/2`,
`w = i/2`. Here `α(k) = 1 - sin²k_x sin²k_y` vanishes at `(π/2, π/2)`, and `β(k)` does not, so the
state is no multiple of a state of the three-parameter family. -/
theorem projectedState_ne_smul_of_four_dvd (hL : 2 ∣ L) (h4 : 4 ∣ L) :
    (state (stagger hL) (U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1 1 0 0 (1 / 2)
          (Complex.I / 2))).projectedState 1 ≠ 0 ∧
      ∀ t y z c : ℂ, (state (stagger hL) (U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1
          1 0 0 (1 / 2) (Complex.I / 2))).projectedState 1 ≠
        c • (state (stagger hL)
          (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)).projectedState 1 := by
  set T := U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1 1 0 0 (1 / 2) (Complex.I / 2)
    with hT
  have hw : (Complex.I / 2) ^ 2 = -1 / 4 := by
    rw [div_pow, Complex.I_sq]
    norm_num
  have ha : ∀ {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ},
      χ (1, 0) = Complex.exp (kx * Complex.I) → χ (0, 1) = Complex.exp (ky * Complex.I) →
        alpha T χ = 1 - (Complex.sin kx * Complex.sin ky) ^ 2 := fun hx hy ↦ by
    rw [hT, alpha_rotForm_zero hx hy, hw]
    ring
  have hb : ∀ {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ},
      χ (1, 0) = Complex.exp (kx * Complex.I) → χ (0, 1) = Complex.exp (ky * Complex.I) →
        beta T χ = 2 * (1 + Complex.sin kx * Complex.sin ky) * Complex.sin kx -
          2 * (1 - Complex.sin kx * Complex.sin ky) * Complex.sin ky * Complex.I := fun hx hy ↦ by
    rw [hT, beta_rotForm_zero hx hy exp_quarter_sq', hw]
    ring
  have h0 : (state (stagger hL) T).projectedState 1 ≠ 0 := by
    refine ne_zero_of_real hL fun χ kx ky hx hy h1 h2 ↦ ?_
    rw [ha hx hy] at h1
    rw [hb hx hy] at h2
    have h3 : (Complex.sin kx * Complex.sin ky) ^ 2 = 1 := by linear_combination -h1
    have h5 : Complex.sin kx ≠ 0 := fun h ↦ by simp [h] at h3
    have h6 : Complex.sin ky ≠ 0 := fun h ↦ by simp [h] at h3
    rcases mul_self_eq_one_iff.mp ((sq _).symm.trans h3) with h7 | h7
    · rw [h7] at h2
      exact h5 (by linear_combination h2 / 4)
    · rw [h7] at h2
      exact mul_ne_zero h6 Complex.I_ne_zero (by linear_combination -h2 / 4)
  refine ⟨h0, fun t y z c h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h4
  obtain ⟨χ, hx, hy⟩ := exists_addChar (L := L) m m
  have hk : 2 * Real.pi * ((m : ℕ) : ℤ) / L = Real.pi / 2 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ NeZero.ne L (by rw [hm, h, mul_zero])
    rw [hm]
    push_cast
    field_simp
    norm_num
  rw [hk] at hx hy
  have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hc : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  obtain ⟨h1, h2⟩ := of_eq_smul hL h0 h hx hy
  rw [ha hx hy, hb hx hy, hs] at h2
  have h3 : bcsAlphaFun y z ((Real.pi / 2 : ℝ) : ℂ) ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    linear_combination -h2 / 4
  exact h1.elim (fun h ↦ h h3) fun h ↦ h (bcsBetaFun_eq_zero_of_bcsAlphaFun t hc hc h3)

/-- **A counterexample on all even tori of length at least six**: `t = 1`, `x = y = 0`,
`z = η_p³/2`, `w = η_p/2`. Here `α(k) = 1 + sin²k_x sin²k_y` and
`β(k) = -4i sin k_x sin k_y (sin k_x + i sin k_y)`, so `β` vanishes on the lines `sin k_x = 0` and
`sin k_y = 0` and nowhere else. In the three-parameter family this is not possible. -/
theorem projectedState_ne_smul_of_six_le (hL : 2 ∣ L) (h6 : 6 ≤ L) :
    (state (stagger hL) (U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1 1 0 0
          (Complex.exp (Real.pi / 4 * Complex.I) ^ 3 / 2)
          (Complex.exp (Real.pi / 4 * Complex.I) / 2))).projectedState 1 ≠ 0 ∧
      ∀ t y z c : ℂ, (state (stagger hL) (U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1
          1 0 0 (Complex.exp (Real.pi / 4 * Complex.I) ^ 3 / 2)
          (Complex.exp (Real.pi / 4 * Complex.I) / 2))).projectedState 1 ≠
        c • (state (stagger hL)
          (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)).projectedState 1 := by
  have hp := exp_quarter_sq'
  set ηp := Complex.exp (Real.pi / 4 * Complex.I)
  set T := U1.rotForm ηp 1 1 1 0 0 (ηp ^ 3 / 2) (ηp / 2) with hT
  have hw : (ηp / 2) ^ 2 = Complex.I / 4 := by
    rw [div_pow, hp]
    norm_num
  have hz : (ηp ^ 3 / 2) ^ 2 = -Complex.I / 4 := by
    linear_combination ((ηp ^ 4 + ηp ^ 2 * Complex.I + Complex.I ^ 2) / 4) * hp +
      Complex.I / 4 * Complex.I_sq
  have hzw : ηp ^ 3 / 2 * (ηp / 2) = -1 / 4 := by
    linear_combination ((ηp ^ 2 + Complex.I) / 4) * hp + 1 / 4 * Complex.I_sq
  have ha : ∀ {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ},
      χ (1, 0) = Complex.exp (kx * Complex.I) → χ (0, 1) = Complex.exp (ky * Complex.I) →
        alpha T χ = 1 + (Complex.sin kx * Complex.sin ky) ^ 2 := fun {χ kx ky} hx hy ↦ by
    rw [hT, alpha_rotForm_zero hx hy, hw, hz]
    linear_combination (-(Complex.sin kx * Complex.sin ky) ^ 2) * Complex.I_sq
  have hb : ∀ {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ},
      χ (1, 0) = Complex.exp (kx * Complex.I) → χ (0, 1) = Complex.exp (ky * Complex.I) →
        beta T χ = -4 * Complex.I * Complex.sin kx * Complex.sin ky *
          (Complex.sin kx + Complex.I * Complex.sin ky) := fun {χ kx ky} hx hy ↦ by
    rw [hT, beta_rotForm_zero hx hy hp, hw, hz, hzw]
    linear_combination ((Complex.sin kx - Complex.I * Complex.sin ky) +
      Complex.I * Complex.sin kx * Complex.sin ky *
        (Complex.sin kx + Complex.I * Complex.sin ky)) * Complex.I_sq
  have h0 : (state (stagger hL) T).projectedState 1 ≠ 0 := by
    refine ne_zero_of_real hL fun χ kx ky hx hy h1 ↦ absurd h1 ?_
    rw [ha hx hy, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
    have h2 : (1 + (Real.sin kx * Real.sin ky) ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast h2
  refine ⟨h0, fun t y z c h ↦ ?_⟩
  set q : ℝ := 2 * Real.pi / L with hq
  have hL0 : (6 : ℝ) ≤ L := by exact_mod_cast h6
  have hq0 : 0 < q := div_pos Real.two_pi_pos (by linarith)
  have hq1 : 3 * q ≤ Real.pi := by
    rw [hq, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hsin : ∀ {k : ℝ}, 0 < k → k < Real.pi → Complex.sin (k : ℂ) ≠ 0 := fun h1 h2 ↦ by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  have hs1 := hsin hq0 (by linarith)
  have hs2 := hsin (by linarith : 0 < 2 * q) (by linarith)
  have hcos : Complex.cos (q : ℂ) ≠ Complex.cos ((2 * q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos]
    exact fun h1 ↦ (Real.cos_lt_cos_of_nonneg_of_le_pi hq0.le (by linarith) (by linarith)).ne'
      (Complex.ofReal_injective h1)
  obtain ⟨χ₁, hx₁, hy₁⟩ := exists_addChar (L := L) 1 0
  obtain ⟨χ₂, hx₂, hy₂⟩ := exists_addChar (L := L) 2 0
  obtain ⟨χ₃, hx₃, hy₃⟩ := exists_addChar (L := L) 1 1
  have e0 : 2 * Real.pi * ((0 : ℤ) : ℝ) / L = 0 := by simp
  have e1 : 2 * Real.pi * ((1 : ℤ) : ℝ) / L = q := by rw [hq, Int.cast_one, mul_one]
  have e2 : 2 * Real.pi * ((2 : ℤ) : ℝ) / L = 2 * q := by
    rw [hq]
    push_cast
    ring
  rw [e1] at hx₁ hx₃ hy₃
  rw [e0] at hy₁ hy₂
  rw [e2] at hx₂
  obtain ⟨n1, m1⟩ := of_eq_smul hL h0 h hx₁ hy₁
  obtain ⟨-, m2⟩ := of_eq_smul hL h0 h hx₂ hy₂
  obtain ⟨n3, m3⟩ := of_eq_smul hL h0 h hx₃ hy₃
  rw [ha hx₁ hy₁, hb hx₁ hy₁, Complex.ofReal_zero, Complex.sin_zero] at m1
  rw [ha hx₂ hy₂, hb hx₂ hy₂, Complex.ofReal_zero, Complex.sin_zero] at m2
  rw [hb hx₃ hy₃] at m3
  have b1 : bcsBetaFun t y z q 0 = 0 := by linear_combination m1
  have b2 : bcsBetaFun t y z (2 * q : ℝ) 0 = 0 := by linear_combination m2
  rw [Complex.ofReal_zero, b1] at n1
  -- `β` of the counterexample does not vanish at `(q, q)`.
  have b3 : bcsBetaFun t y z q q ≠ 0 := fun h1 ↦ by
    have h2 : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    rw [h1, mul_zero, eq_comm, mul_eq_zero] at m3
    refine n3.elim (fun h ↦ h (m3.resolve_right ?_)) fun h ↦ h h1
    have h5 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      Complex.I_ne_zero) hs1) hs1) (mul_ne_zero hs1 h2)
    exact fun h ↦ h5 (by linear_combination -h)
  rw [bcsBetaFun_eq, Complex.cos_zero, Complex.sin_zero] at b1 b2
  by_cases ht : t = 0
  · exact b3 (by rw [bcsBetaFun_eq, ht]; ring)
  have ht2 : (2 : ℂ) * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht)
  have c1 : betaFactor y z (Complex.cos q) 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination b1 :
      2 * t ^ 2 * Complex.sin q * betaFactor y z (Complex.cos q) 1 = 0)).resolve_left
        (mul_ne_zero ht2 hs1)
  have c2 : betaFactor y z (Complex.cos (2 * q : ℝ)) 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination b2 :
      2 * t ^ 2 * Complex.sin (2 * q : ℝ) * betaFactor y z (Complex.cos (2 * q : ℝ)) 1 =
        0)).resolve_left (mul_ne_zero ht2 hs2)
  rcases betaFactor_eq_zero_or hcos c1 c2 with h1 | ⟨h1, h2⟩
  · exact b3 (by simp only [bcsBetaFun_eq, h1]; ring)
  · refine n1.elim (fun h ↦ h ?_) fun h ↦ h rfl
    rw [bcsAlphaFun_eq, h1, Complex.cos_zero]
    linear_combination ((y ^ 2 - 1) * (y ^ 2 + 1 - 2 * Complex.cos q * y) *
      (y ^ 2 + 1 + 2 * Complex.cos q * y)) * h2

/-- **The three-parameter family is not the most general one**: on every even torus of length at
least four there is a matrix `T` of the five-parameter family of Statement `lemma:rot` for which
`|ψ(T)⟩` is not zero, is invariant under the rotation and all translations, and is no multiple of a
state `|ψ(T(t, y, z))⟩`, for any complex `t, y, z`.

**Corrected (false-source, most general family):** this refutes the claim of Statement `th:Tmatrix`
that the three-parameter family is the most general one. See
`docs/paper-gaps/zbwc15_translation_condition.tex`. Source: arXiv:1507.08837, Statement
`th:Tmatrix`, lines 660–662. -/
theorem exists_rotForm_ne_smul_translationForm (hL : 2 ∣ L) (h4 : 4 ≤ L) :
    ∃ x y z w : ℂ, ∃ v, v = (state (stagger hL)
        (U1.rotForm (Complex.exp (Real.pi / 4 * Complex.I)) 1 1 1 x y z w)).projectedState 1 ∧
      v ≠ 0 ∧ secondQ (matterRotation L (Complex.exp (Real.pi / 4 * Complex.I))) v = v ∧
      (∀ a, secondQ (matterTranslation a) v = v) ∧
      ∀ t' y' z' c : ℂ, v ≠ c • (state (stagger hL)
        (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t' y'
          z')).projectedState 1 := by
  rcases h4.eq_or_lt with h | h
  · obtain ⟨h1, h2⟩ := projectedState_ne_smul_of_four_dvd hL (Dvd.intro 1 h)
    exact ⟨0, 0, _, _, _, rfl, h1, (rotation_ungauged hL exp_quarter_pow_four _ _ _ _ _).2,
      translation_ungauged hL _, h2⟩
  · obtain ⟨h1, h2⟩ := projectedState_ne_smul_of_six_le hL (by omega)
    exact ⟨0, 0, _, _, _, rfl, h1, (rotation_ungauged hL exp_quarter_pow_four _ _ _ _ _).2,
      translation_ungauged hL _, h2⟩

/-- **On the torus of length two every staggered state is a multiple of the vacuum**, and so of the
state with `t = y = z = 0` of the three-parameter family: every momentum is its own reverse. The
smallest torus with a counterexample is therefore the one of length four. -/
theorem exists_projectedState_eq_smul_two {s : ZMod 2 × ZMod 2 → ℤˣ}
    (h₁ : ∀ x, s (x + (1, 0)) = -s x) (h₂ : ∀ x, s (x + (0, 1)) = -s x) (ηp : ℂ)
    (T : Matrix (Fin 5) (Fin 4) ℂ) :
    ∃ c : ℂ, (state s T).projectedState 1 =
      c • (state s (U1.translationForm ηp 0 0 0)).projectedState 1 := by
  have h : ∀ χ : AddChar (ZMod 2 × ZMod 2) ℂ, -χ = χ := fun χ ↦ by
    ext x
    rw [AddChar.neg_apply]
    congr 1
    revert x
    decide
  have h3 := fun T ↦ projectedState_eq_bcsState h₁ h₂ T (Q := ∅) (by simp)
    fun χ hχ ↦ absurd (h χ) hχ
  have h4 : ∏ χ : AddChar (ZMod 2 × ZMod 2) ℂ with -χ = χ,
      alphaUnpaired (U1.translationForm ηp 0 0 0) χ = 1 :=
    Finset.prod_eq_one fun χ _ ↦ by
      rw [alphaUnpaired_translationForm _ _ _ _ (h χ)]
      split_ifs <;> norm_num
  refine ⟨∏ χ : AddChar (ZMod 2 × ZMod 2) ℂ with -χ = χ, alphaUnpaired T χ, ?_⟩
  rw [h3, h3, h4, one_smul, bcsState_empty, bcsState_empty, LinearMap.map_smul₂]

end MostGeneral

end StaggeredU1

end FermionicPEPS

end LGT
