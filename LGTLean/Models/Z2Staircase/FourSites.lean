/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FinalPlateau
import LGTLean.Models.Z2Staircase.FourSitesMomentumPi
import LGTLean.Models.Z2Staircase.FourSitesMomentumZero
import LGTLean.Net.Leakage.FirstOrderResonance

/-!
# Four sites: full violation at times of the order `1/λ`

Halimeh and Hauke, arXiv:2004.07254v2, find for the `ℤ₂` gauge theory with the gauge-breaking error
`λ H₁` that full gauge violation is reached only at times of the order `λ^{-L/2}`, and conclude so
for every initial state with `G_j = 0`. For `L = 4` this file gives such a state for which it is
reached at times of the order `λ^{-1}`, for all couplings `J_a, J_f ≠ 0`.

* **The law of the violation** (`LGT.Z2Staircase.exists_abs_violation_sub_le`): at the time `s / λ`
  the violation is `1 - cos(ω₀ s) cos(ω_π s) + O(λ (1 + s))`, with
  `ω₀² = 4 J_a² (c₃² - c₃ c₄ + c₄²) / (3 (J_a² + J_f²))` and
  `ω_π² = 4 ((c₁ + c₂) J_f - (c₃ - c₄) J_a)² / (3 (J_a² + J_f²))`.
* If `ω₀ ≠ ω_π`, the violation exceeds `1` by a constant at `t = π / ((ω₀ + ω_π) λ)`
  (`LGT.Z2Staircase.exists_one_add_le_violation`), and its mean over `[0, S / λ]` is `1` up to
  `B / S + C λ (1 + S)` (`LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le_four`).

The state has the energy zero, and is the sum of a state with the momentum `0` and one with the
momentum `π`. In both sectors the error exchanges it in first order with one state of energy zero in
which two Gauss laws are violated. This is
`ManyBody.exists_norm_exp_sub_oscillation_le` with the certificates of
`LGTLean/Models/Z2Staircase/FourSitesCertificates.lean`.

The initial states of the source are product states, and the state of this file is a superposition
of ten of them. The difference to the text of the source is recorded in
`docs/paper-gaps/hh20_staircase_initial_state.tex`.

## Main definitions

* `LGT.Z2Staircase.initialVec`, `LGT.Z2Staircase.freqZero`, `LGT.Z2Staircase.freqPi`.

## Main results

* `LGT.Z2Staircase.exists_abs_violation_sub_le`.
* `LGT.Z2Staircase.exists_one_add_le_violation`.
* `LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le_four`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

variable {Ja Jf f : ℝ}

/-! ### The resonance -/

/-- A certificate, divided by the polynomial `d`. -/
theorem IsCert.exists_errorVal_eq {σ : ℤ} {i : Fin 4} {d e : Fin 4 → ℤ}
    {v r u : Fin 3 → List (ℕ × ℤ)} (h : IsCert σ i d v e r u) (hJa : Ja ≠ 0)
    (hd : polyVal f d ≠ 0) (q : ℂ) (hq : polyVal f e = q * polyVal f d) :
    ∃ x, errorVal f σ i v = q • polyVec f σ r + hamiltonian 4 Ja (Ja * f) *ᵥ x := by
  have hJ : (Ja : ℂ) ≠ 0 := by exact_mod_cast hJa
  have h1 : (Ja : ℂ) * polyVal f d ≠ 0 := mul_ne_zero hJ hd
  have h2 := congrArg (fun x ↦ ((Ja : ℂ) * polyVal f d)⁻¹ • x) (h.eq (f := f) Ja)
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul] at h2
  refine ⟨((Ja : ℂ) * polyVal f d)⁻¹ • polyVec f σ u, ?_⟩
  rw [h2, mulVec_smul, hq]
  congr 2
  field_simp

/-- The resonant partner of the initial state with the momentum `0`. -/
def partnerZero (f c₃ c₄ : ℝ) : Config 4 → ℂ :=
  (2 / 3 * c₃ : ℂ) • polyVec f 1 plusZ3 + (2 / 3 * c₄ : ℂ) • polyVec f 1 plusZ4

/-- The resonant partner of the initial state with the momentum `π`. -/
def partnerPi (f c₁ c₂ c₃ c₄ : ℝ) : Config 4 → ℂ :=
  (2 / 3 * ((c₁ + c₂) * f - c₃ + c₄) : ℂ) • polyVec f (-1) minusZ

theorem one_add_sq_ne_zero (f : ℝ) : (1 + (f : ℂ) ^ 2) ≠ 0 := by
  have h : (1 + f ^ 2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast h

variable (c₁ c₂ c₃ c₄ : ℝ)

theorem exists_errorTerm_mulVec_plusY (hJa : Ja ≠ 0) (hf : f ≠ 0) :
    ∃ u, errorTerm 4 c₁ c₂ c₃ c₄ *ᵥ polyVec f 1 plusY = partnerZero f c₃ c₄ +
      hamiltonian 4 Ja (Ja * f) *ᵥ u := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  obtain ⟨x1, hx1⟩ := isCert_plusU1.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x2, hx2⟩ := isCert_plusU2.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x3, hx3⟩ := isCert_plusU3.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal, hf']) (2 / 3)
    (by simp [polyVal]; field_simp)
  obtain ⟨x4, hx4⟩ := isCert_plusU4.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal, hf']) (2 / 3)
    (by simp [polyVal]; field_simp)
  rw [errorTerm_mulVec_polyVec, hx1, hx2, hx3, hx4]
  refine ⟨(c₁ / 2 : ℂ) • x1 + (c₂ / 2 : ℂ) • x2 + (c₃ : ℂ) • x3 + (c₄ : ℂ) • x4, ?_⟩
  simp only [partnerZero, mulVec_add (hamiltonian 4 Ja (Ja * f)),
    mulVec_smul (hamiltonian 4 Ja (Ja * f))]
  module

theorem exists_errorTerm_mulVec_partnerZero (hJa : Ja ≠ 0) :
    ∃ w, errorTerm 4 c₁ c₂ c₃ c₄ *ᵥ partnerZero f c₃ c₄ =
      ((4 * (c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2) / (3 * (1 + f ^ 2)) : ℝ) : ℂ) • polyVec f 1 plusY +
        hamiltonian 4 Ja (Ja * f) *ᵥ w := by
  have hd := one_add_sq_ne_zero f
  have d2 : polyVal f ![2, 0, 2, 0] = 2 * (1 + (f : ℂ) ^ 2) := by
    simp [polyVal]
    ring
  obtain ⟨x31, hx31⟩ := isCert_plusW31.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x32, hx32⟩ := isCert_plusW32.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x33, hx33⟩ := isCert_plusW33.exists_errorVal_eq hJa (f := f)
    (by simpa [polyVal] using hd) (2 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  obtain ⟨x34, hx34⟩ := isCert_plusW34.exists_errorVal_eq hJa (f := f)
    (by rw [d2]; exact mul_ne_zero two_ne_zero hd) (-1 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  obtain ⟨x41, hx41⟩ := isCert_plusW41.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x42, hx42⟩ := isCert_plusW42.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (0)
    (by simp [polyVal])
  obtain ⟨x43, hx43⟩ := isCert_plusW43.exists_errorVal_eq hJa (f := f)
    (by rw [d2]; exact mul_ne_zero two_ne_zero hd) (-1 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  obtain ⟨x44, hx44⟩ := isCert_plusW44.exists_errorVal_eq hJa (f := f)
    (by simpa [polyVal] using hd) (2 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  rw [partnerZero, mulVec_add, mulVec_smul, mulVec_smul, errorTerm_mulVec_polyVec,
    errorTerm_mulVec_polyVec, hx31, hx32, hx33, hx34, hx41, hx42, hx43, hx44]
  refine ⟨(2 / 3 * c₃ : ℂ) • ((c₁ / 2 : ℂ) • x31 + (c₂ / 2 : ℂ) • x32 + (c₃ : ℂ) • x33 +
    (c₄ : ℂ) • x34) +
    (2 / 3 * c₄ : ℂ) • ((c₁ / 2 : ℂ) • x41 + (c₂ / 2 : ℂ) • x42 + (c₃ : ℂ) • x43 +
    (c₄ : ℂ) • x44), ?_⟩
  simp only [mulVec_add (hamiltonian 4 Ja (Ja * f)), mulVec_smul (hamiltonian 4 Ja (Ja * f))]
  push_cast
  match_scalars <;> field_simp
  ring

theorem exists_errorTerm_mulVec_minusY (hJa : Ja ≠ 0) (hf : f ≠ 0) :
    ∃ u, errorTerm 4 c₁ c₂ c₃ c₄ *ᵥ polyVec f (-1) minusY = partnerPi f c₁ c₂ c₃ c₄ +
      hamiltonian 4 Ja (Ja * f) *ᵥ u := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  obtain ⟨x1, hx1⟩ := isCert_minusU1.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (4 / 3 * f)
    (by simp [polyVal]; field_simp)
  obtain ⟨x2, hx2⟩ := isCert_minusU2.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal]) (4 / 3 * f)
    (by simp [polyVal]; field_simp)
  obtain ⟨x3, hx3⟩ := isCert_minusU3.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal, hf']) (-2 / 3)
    (by simp [polyVal]; field_simp)
  obtain ⟨x4, hx4⟩ := isCert_minusU4.exists_errorVal_eq hJa (f := f)
    (by simp [polyVal, hf']) (2 / 3)
    (by simp [polyVal]; field_simp)
  rw [errorTerm_mulVec_polyVec, hx1, hx2, hx3, hx4]
  refine ⟨(c₁ / 2 : ℂ) • x1 + (c₂ / 2 : ℂ) • x2 + (c₃ : ℂ) • x3 + (c₄ : ℂ) • x4, ?_⟩
  simp only [partnerPi, mulVec_add (hamiltonian 4 Ja (Ja * f)),
    mulVec_smul (hamiltonian 4 Ja (Ja * f))]
  module

theorem exists_errorTerm_mulVec_partnerPi (hJa : Ja ≠ 0) (hf : f ≠ 0) :
    ∃ w, errorTerm 4 c₁ c₂ c₃ c₄ *ᵥ partnerPi f c₁ c₂ c₃ c₄ =
      ((4 * ((c₁ + c₂) * f - c₃ + c₄) ^ 2 / (3 * (1 + f ^ 2)) : ℝ) : ℂ) • polyVec f (-1) minusY +
        hamiltonian 4 Ja (Ja * f) *ᵥ w := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  have hd := one_add_sq_ne_zero f
  have d2 : polyVal f ![0, 4, 0, 4] = 4 * f * (1 + (f : ℂ) ^ 2) := by
    simp [polyVal]
    ring
  obtain ⟨x1, hx1⟩ := isCert_minusW1.exists_errorVal_eq hJa (f := f)
    (by simpa [polyVal] using hd) (4 * f / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  obtain ⟨x2, hx2⟩ := isCert_minusW2.exists_errorVal_eq hJa (f := f)
    (by simpa [polyVal] using hd) (4 * f / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp)
  obtain ⟨x3, hx3⟩ := isCert_minusW3.exists_errorVal_eq hJa (f := f)
    (by rw [d2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hf') hd) (-2 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp; ring)
  obtain ⟨x4, hx4⟩ := isCert_minusW4.exists_errorVal_eq hJa (f := f)
    (by rw [d2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hf') hd) (2 / (1 + (f : ℂ) ^ 2))
    (by simp [polyVal]; field_simp; ring)
  rw [partnerPi, mulVec_smul, errorTerm_mulVec_polyVec, hx1, hx2, hx3, hx4]
  refine ⟨(2 / 3 * ((c₁ + c₂) * f - c₃ + c₄) : ℂ) •
    ((c₁ / 2 : ℂ) • x1 + (c₂ / 2 : ℂ) • x2 + (c₃ : ℂ) • x3 + (c₄ : ℂ) • x4), ?_⟩
  simp only [mulVec_add (hamiltonian 4 Ja (Ja * f)), mulVec_smul (hamiltonian 4 Ja (Ja * f))]
  push_cast
  match_scalars <;> field_simp
  ring

/-! ### The Gauss laws on the vectors -/

/-- The eigenvalue of `G_j`. -/
def gaussVal (j : Fin 4) (a : Config 4) : ℤ :=
  1 - (-1) ^ (j : ℕ) * (sgn (a.1 (j - 1)) * sgn (!a.2 j) * sgn (a.1 j))

theorem gaussOp_mulVec_toC (j : Fin 4) (g : Config 4 → ℤ) :
    gaussOp j *ᵥ toC g = toC fun a ↦ gaussVal j a * g a := by
  funext a
  rw [gaussOp_eq_diagonal, mulVec_diagonal, toC, toC, gaussVal]
  cases a.1 (j - 1) <;> cases a.1 j <;> cases a.2 j <;> simp [sgn]

/-- `Σ_j G_j`, minus its mean value `4`, on a wave function. -/
theorem oddCharge_mulVec_toC (g : Config 4 → ℤ) :
    oddCharge 4 *ᵥ toC g = toC fun a ↦ (∑ j, gaussVal j a - 4) * g a := by
  have h : ∀ j : Fin 4, (gaussOp j - 1) *ᵥ toC g = toC fun a ↦ (gaussVal j a - 1) * g a :=
    fun j ↦ by
      rw [sub_mulVec, one_mulVec, gaussOp_mulVec_toC]
      funext a
      simp only [toC, Pi.sub_apply]
      push_cast
      ring
  rw [oddCharge, sum_mulVec, sum_congr rfl fun j _ ↦ h j]
  funext a
  rw [Finset.sum_apply]
  simp only [toC, ← Int.cast_sum, ← sum_mul, sum_sub_distrib]
  simp

/-- The initial state, up to the normalization. -/
def initialVec (f : ℝ) : Config 4 → ℂ :=
  (1 / 2 : ℂ) • (polyVec f 1 plusY - polyVec f (-1) minusY)

/-- The translate of the initial state by one site. -/
def translatedVec (f : ℝ) : Config 4 → ℂ :=
  (1 / 2 : ℂ) • (polyVec f 1 plusY + polyVec f (-1) minusY)

theorem gaussVal_initial : ∀ (a : Config 4) (j : Fin 4) (k : Fin 3),
    gaussVal j a * (orbitSum 1 (plusY k) a - orbitSum (-1) (minusY k) a) = 0 := by
  decide +kernel

theorem gaussVal_translated : ∀ (a : Config 4) (k : Fin 3),
    (∑ j, gaussVal j a - 4) * (orbitSum 1 (plusY k) a + orbitSum (-1) (minusY k) a) =
      4 * (orbitSum 1 (plusY k) a + orbitSum (-1) (minusY k) a) := by
  decide +kernel

theorem gaussVal_partner : ∀ (a : Config 4) (k : Fin 3),
    (∑ j, gaussVal j a - 4) * orbitSum 1 (plusZ3 k) a = 0 ∧
    (∑ j, gaussVal j a - 4) * orbitSum 1 (plusZ4 k) a = 0 ∧
    (∑ j, gaussVal j a - 4) * orbitSum (-1) (minusZ k) a = 0 := by
  decide +kernel

theorem orbitSum_shift : ∀ (a : Config 4) (k : Fin 3),
    orbitSum 1 (plusY k) (shift.symm a) = orbitSum 1 (plusY k) a ∧
    orbitSum (-1) (minusY k) (shift.symm a) = -orbitSum (-1) (minusY k) a := by
  decide +kernel

theorem gaussOp_mulVec_initialVec (j : Fin 4) : gaussOp j *ᵥ initialVec f = 0 := by
  simp only [initialVec, polyVec, mulVec_add, mulVec_sub, mulVec_smul, gaussOp_mulVec_toC]
  funext a
  have h := fun k ↦ congrArg (Int.cast : ℤ → ℂ) (gaussVal_initial a j k)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, toC, smul_eq_mul, Pi.zero_apply]
  push_cast at h0 h1 h2 ⊢
  linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * f * h1 + (1 / 2 : ℂ) * f ^ 2 * h2

theorem oddCharge_mulVec_initialVec : oddCharge 4 *ᵥ initialVec f = (-4 : ℂ) • initialVec f := by
  rw [oddCharge, sum_mulVec]
  simp only [sub_mulVec, gaussOp_mulVec_initialVec, one_mulVec, zero_sub]
  rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  simp

theorem oddCharge_mulVec_translatedVec :
    oddCharge 4 *ᵥ translatedVec f = (4 : ℂ) • translatedVec f := by
  simp only [translatedVec, polyVec, mulVec_add, mulVec_smul, oddCharge_mulVec_toC]
  funext a
  have h := fun k ↦ congrArg (Int.cast : ℤ → ℂ) (gaussVal_translated a k)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Pi.add_apply, Pi.smul_apply, toC, smul_eq_mul]
  push_cast at h0 h1 h2 ⊢
  linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * f * h1 + (1 / 2 : ℂ) * f ^ 2 * h2

theorem oddCharge_mulVec_partnerZero : oddCharge 4 *ᵥ partnerZero f c₃ c₄ = 0 := by
  simp only [partnerZero, polyVec, mulVec_add, mulVec_smul, oddCharge_mulVec_toC]
  funext a
  have h := fun k ↦ congrArg (Int.cast : ℤ → ℂ) (gaussVal_partner a k).1
  have h' := fun k ↦ congrArg (Int.cast : ℤ → ℂ) (gaussVal_partner a k).2.1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have k0 := h' 0
  have k1 := h' 1
  have k2 := h' 2
  simp only [Pi.add_apply, Pi.smul_apply, toC, smul_eq_mul, Pi.zero_apply]
  push_cast at h0 h1 h2 k0 k1 k2 ⊢
  linear_combination (2 / 3 * c₃ : ℂ) * (h0 + f * h1 + f ^ 2 * h2) +
    (2 / 3 * c₄ : ℂ) * (k0 + f * k1 + f ^ 2 * k2)

theorem oddCharge_mulVec_partnerPi : oddCharge 4 *ᵥ partnerPi f c₁ c₂ c₃ c₄ = 0 := by
  simp only [partnerPi, polyVec, mulVec_add, mulVec_smul, oddCharge_mulVec_toC]
  funext a
  have h := fun k ↦ congrArg (Int.cast : ℤ → ℂ) (gaussVal_partner a k).2.2
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Pi.add_apply, Pi.smul_apply, toC, smul_eq_mul, Pi.zero_apply]
  push_cast at h0 h1 h2 ⊢
  linear_combination (2 / 3 * ((c₁ + c₂) * f - c₃ + c₄) : ℂ) * (h0 + f * h1 + f ^ 2 * h2)

theorem translation_mulVec_initialVec : translation 4 *ᵥ initialVec f = translatedVec f := by
  have h : ∀ g : Config 4 → ℤ, translation 4 *ᵥ toC g = toC fun a ↦ g (shift.symm a) := fun g ↦ by
    funext a
    rw [translation, moveMatrix_mulVec_toC (h := fun a ↦ some (shift.symm a)) fun a b ↦ by
      rw [Option.some_inj, Option.some_inj, Equiv.symm_apply_eq, eq_comm]]
    rfl
  simp only [initialVec, translatedVec, polyVec, mulVec_add, mulVec_sub, mulVec_smul, h,
    fun a k ↦ (orbitSum_shift a k).1, fun a k ↦ (orbitSum_shift a k).2]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, toC, smul_eq_mul]
  push_cast
  ring

theorem exists_orbitSum_ne_zero : ∃ a : Config 4,
    orbitSum 1 (plusY 0) a - orbitSum (-1) (minusY 0) a = 2 ∧
    orbitSum 1 (plusY 1) a - orbitSum (-1) (minusY 1) a = 0 ∧
    orbitSum 1 (plusY 2) a - orbitSum (-1) (minusY 2) a = 0 := by
  decide +kernel

theorem initialVec_ne_zero : initialVec f ≠ 0 := by
  intro h
  obtain ⟨a, h0, h1, h2⟩ := exists_orbitSum_ne_zero
  have h3 := congrFun h a
  have h0 := congrArg (Int.cast : ℤ → ℂ) h0
  have h1 := congrArg (Int.cast : ℤ → ℂ) h1
  have h2 := congrArg (Int.cast : ℤ → ℂ) h2
  simp only [initialVec, polyVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, toC, smul_eq_mul,
    Pi.zero_apply] at h3
  push_cast at h0 h1 h2
  exact one_ne_zero (α := ℂ) (by
    linear_combination h3 - (1 / 2 : ℂ) * (h0 + f * h1 + f ^ 2 * h2))

theorem numberProj_mulVec_initialVec : numberProj 4 2 *ᵥ initialVec f = initialVec f := by
  have h : ∀ (a : Config 4) (k : Fin 3), bosons a = 2 ∨
      orbitSum 1 (plusY k) a - orbitSum (-1) (minusY k) a = 0 := by decide +kernel
  funext a
  rw [numberProj, mulVec_diagonal]
  split_ifs with ha
  · rw [one_mul]
  · have h' := fun k ↦ congrArg (Int.cast : ℤ → ℂ) ((h a k).resolve_left ha)
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp only [initialVec, polyVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, toC, smul_eq_mul]
    push_cast at h0 h1 h2
    linear_combination -(1 / 2 : ℂ) * (h0 + f * h1 + f ^ 2 * h2)

/-! ### The law of the violation -/

/-- **The frequency `ω₀`** of the momentum `0`:
`ω₀² = 4 J_a² (c₃² - c₃ c₄ + c₄²) / (3 (J_a² + J_f²))`. -/
def freqZero (Ja Jf c₃ c₄ : ℝ) : ℝ :=
  √(4 * Ja ^ 2 * (c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2) / (3 * (Ja ^ 2 + Jf ^ 2)))

/-- **The frequency `ω_π`** of the momentum `π`:
`ω_π = 2 |(c₁ + c₂) J_f - (c₃ - c₄) J_a| / √(3 (J_a² + J_f²))`. -/
def freqPi (Ja Jf c₁ c₂ c₃ c₄ : ℝ) : ℝ :=
  √(4 * ((c₁ + c₂) * Jf - (c₃ - c₄) * Ja) ^ 2 / (3 * (Ja ^ 2 + Jf ^ 2)))

/-- Eigenvectors of a Hermitian matrix with different eigenvalues are orthogonal. -/
theorem star_dotProduct_eq_zero {O : Matrix (Config 4) (Config 4) ℂ} (hO : O.IsHermitian)
    {v w : Config 4 → ℂ} {p q : ℝ} (hv : O *ᵥ v = (p : ℂ) • v) (hw : O *ᵥ w = (q : ℂ) • w)
    (hpq : p ≠ q) : star v ⬝ᵥ w = 0 := by
  have h := star_dotProduct_mulVec_of_isHermitian hO v w
  rw [hv, hw, dotProduct_smul, star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, smul_eq_mul] at h
  have h1 : ((q - p : ℝ) : ℂ) * (star v ⬝ᵥ w) = 0 := by
    push_cast
    linear_combination h
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast sub_ne_zero.mpr hpq.symm)

/-- The inner product of a vector with itself. -/
theorem star_dotProduct_self_eq (v : Config 4 → ℂ) :
    star v ⬝ᵥ v = ((‖toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem partnerZero_eq_zero (f : ℝ) {c₃ c₄ : ℝ} (h : c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2 = 0) :
    partnerZero f c₃ c₄ = 0 := by
  have h2 : c₃ = 0 := by nlinarith [sq_nonneg (c₃ - 2 * c₄), sq_nonneg c₃]
  have h3 : c₄ = 0 := by nlinarith [sq_nonneg (c₄ - 2 * c₃), sq_nonneg c₄]
  rw [partnerZero, h2, h3]
  simp

theorem partnerPi_eq_zero {c₁ c₂ c₃ c₄ : ℝ} (h : (c₁ + c₂) * f - c₃ + c₄ = 0) :
    partnerPi f c₁ c₂ c₃ c₄ = 0 := by
  have h2 : ((c₁ + c₂) * f - c₃ + c₄ : ℂ) = 0 := by exact_mod_cast h
  rw [partnerPi, h2, mul_zero, zero_smul]

/-- The oscillating vectors are bounded in the time. -/
theorem norm_oscillation_le (ω s : ℝ) (v z : Config 4 → ℂ) :
    ‖toLp 2 ((Real.cos (ω * s) : ℂ) • v - (Complex.I * (Real.sin (ω * s) / ω : ℝ)) • z)‖ ≤
      ‖toLp 2 v‖ + |ω⁻¹| * ‖toLp 2 z‖ := by
  rw [toLp_sub, toLp_smul, toLp_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, div_eq_mul_inv, norm_mul]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

private theorem violation_normalized_eq (H : Matrix (Config 4) (Config 4) ℂ)
    (t N : ℝ) (x : Config 4 → ℂ) (hψ : ‖toLp 2 ((N⁻¹ : ℂ) • x)‖ = 1)
    (U : Matrix (Config 4) (Config 4) ℂ) (hU : U = exp ((-t) • (Complex.I • H)))
    (hUu : U ∈ unitary (Matrix (Config 4) (Config 4) ℂ)) :
    violation H ((N⁻¹ : ℂ) • x) t =
      1 + 1 / 4 * (N⁻¹ ^ 2 * (star (U *ᵥ x) ⬝ᵥ oddCharge 4 *ᵥ (U *ᵥ x)).re) := by
  let O := oddCharge 4
  have h6 : star ((N⁻¹ : ℂ) • x) ⬝ᵥ flow H t O *ᵥ ((N⁻¹ : ℂ) • x) =
      ((N⁻¹ ^ 2 : ℝ) : ℂ) * (star (U *ᵥ x) ⬝ᵥ O *ᵥ (U *ᵥ x)) := by
    have h7 : flow H t O = Uᴴ * O * U := by
      have h9 := exp_smul_mul_exp_neg_smul (Complex.I • H) t
      have h10 : exp (t • (Complex.I • H)) = Uᴴ := by
        rw [← mul_one (exp (t • (Complex.I • H))), ← (Unitary.mem_iff.mp hUu).2,
          ← mul_assoc, hU, h9, one_mul, star_eq_conjTranspose]
      rw [flow, h10, ← hU]
    rw [h7, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc]
    simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    push_cast
    ring
  rw [violation_eq hψ, h6, Complex.re_ofReal_mul]
  norm_num [O]

private theorem exists_abs_violation_sub_le_of_oscillations
    (f ωP ωM CP CM : ℝ) (H₀ H₁ : Matrix (Config 4) (Config 4) ℂ)
    (hh : ∀ lam : ℝ, (H₀ + (lam : ℂ) • H₁).IsHermitian)
    (hCP : 0 ≤ CP) (hCM : 0 ≤ CM)
    (bP : ∀ lam t : ℝ, ‖toLp 2 (exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) *ᵥ
      polyVec f 1 plusY - ((Real.cos (ωP * (lam * t)) : ℂ) • polyVec f 1 plusY -
        (Complex.I * (Real.sin (ωP * (lam * t)) / ωP : ℝ)) • partnerZero f c₃ c₄))‖ ≤
      CP * (|lam| * (1 + |lam * t|)))
    (bM : ∀ lam t : ℝ, ‖toLp 2 (exp ((-t) • (Complex.I • (H₀ + (lam : ℂ) • H₁))) *ᵥ
      polyVec f (-1) minusY - ((Real.cos (ωM * (lam * t)) : ℂ) • polyVec f (-1) minusY -
        (Complex.I * (Real.sin (ωM * (lam * t)) / ωM : ℝ)) • partnerPi f c₁ c₂ c₃ c₄))‖ ≤
      CM * (|lam| * (1 + |lam * t|))) :
    ∃ C, 0 ≤ C ∧ ∀ lam s : ℝ, lam ≠ 0 →
      |violation (H₀ + (lam : ℂ) • H₁)
        ((‖toLp 2 (initialVec f)‖⁻¹ : ℂ) • initialVec f) (s / lam) -
          (1 - Real.cos (ωP * s) * Real.cos (ωM * s))| ≤ C * (|lam| * (1 + |s|)) := by
  set x := initialVec f with hx
  set N := ‖toLp 2 x‖ with hN
  have hN0 : 0 < N := norm_pos_iff.mpr fun h ↦ initialVec_ne_zero (congrArg ofLp h)
  have hψ : ‖toLp 2 ((N⁻¹ : ℂ) • x)‖ = 1 := by
    rw [toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le,
      inv_mul_cancel₀ hN0.ne']
  set P := polyVec f 1 plusY
  set M := polyVec f (-1) minusY
  set zP := partnerZero f c₃ c₄ with hzP
  set zM := partnerPi f c₁ c₂ c₃ c₄ with hzM
  set O := oddCharge 4 with hO
  have hOh : O.IsHermitian := isHermitian_oddCharge
  let K : ℝ := ‖toLp 2 P‖ + |ωP⁻¹| * ‖toLp 2 zP‖ + (‖toLp 2 M‖ + |ωM⁻¹| * ‖toLp 2 zM‖)
  have hK : 0 ≤ K := by positivity
  refine ⟨1 / 4 * (N⁻¹ ^ 2 * (‖O‖ * (N + K) * (CP + CM))), by positivity, fun lam s hlam ↦ ?_⟩
  have hls : lam * (s / lam) = s := by field_simp
  have bP := bP lam (s / lam)
  have bM := bM lam (s / lam)
  rw [hls] at bP bM
  set H := H₀ + (lam : ℂ) • H₁ with hH
  set U := exp ((-(s / lam)) • (Complex.I • H)) with hU
  have hUu : U ∈ unitary (Matrix (Config 4) (Config 4) ℂ) :=
    exp_smul_I_smul_mem_unitary (hh lam) _
  set aP : ℂ := (Real.cos (ωP * s) : ℂ) with haP
  set aM : ℂ := (Real.cos (ωM * s) : ℂ) with haM
  set sP : ℂ := Complex.I * (Real.sin (ωP * s) / ωP : ℝ) with hsP
  set sM : ℂ := Complex.I * (Real.sin (ωM * s) / ωM : ℝ) with hsM
  set vP := aP • P - sP • zP with hvP
  set vM := aM • M - sM • zM with hvM
  let φ : Config 4 → ℂ := (1 / 2 : ℂ) • (vP - vM)
  let ε : ℝ := |lam| * (1 + |s|)
  have hε : 0 ≤ ε := by positivity
  -- the evolved state is close to `φ`
  have h1 : ‖toLp 2 (U *ᵥ x - φ)‖ ≤ (CP + CM) * ε := by
    have h : U *ᵥ x - φ = (1 / 2 : ℂ) • ((U *ᵥ P - vP) - (U *ᵥ M - vM)) := by
      rw [hx, initialVec, mulVec_smul, mulVec_sub]
      simp only [φ]
      module
    rw [h, toLp_smul, norm_smul, toLp_sub]
    have h2 := (norm_sub_le (toLp 2 (U *ᵥ P - vP)) (toLp 2 (U *ᵥ M - vM))).trans (add_le_add bP bM)
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h3]
    have h4 : 0 ≤ (CP + CM) * ε := by positivity
    simp only [ε] at h4 ⊢
    linarith
  have h2 : ‖toLp 2 φ‖ ≤ K := by
    simp only [φ]
    rw [toLp_smul, norm_smul, toLp_sub]
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    have h4 := (norm_sub_le (toLp 2 vP) (toLp 2 vM)).trans
      (add_le_add (norm_oscillation_le ωP s P zP) (norm_oscillation_le ωM s M zM))
    rw [h3]
    change _ ≤ K at h4
    linarith
  -- the expectation of the odd charge in `φ`
  have h3 : star φ ⬝ᵥ O *ᵥ φ =
      ((-4 * (Real.cos (ωP * s) * Real.cos (ωM * s)) * N ^ 2 : ℝ) : ℂ) := by
    set x' := translatedVec f with hx'
    have o1 : O *ᵥ x = ((-4 : ℝ) : ℂ) • x := by
      rw [hO, hx, oddCharge_mulVec_initialVec]
      simp
    have o2 : O *ᵥ x' = ((4 : ℝ) : ℂ) • x' := by
      rw [hO, hx', oddCharge_mulVec_translatedVec]
      simp
    have o3 : O *ᵥ zP = ((0 : ℝ) : ℂ) • zP := by
      rw [hO, hzP, oddCharge_mulVec_partnerZero]
      simp
    have o4 : O *ᵥ zM = ((0 : ℝ) : ℂ) • zM := by
      rw [hO, hzM, oddCharge_mulVec_partnerPi]
      simp
    have n1 : star x ⬝ᵥ x = ((N ^ 2 : ℝ) : ℂ) := star_dotProduct_self_eq x
    have n2 : star x' ⬝ᵥ x' = ((N ^ 2 : ℝ) : ℂ) := by
      rw [star_dotProduct_self_eq, hx', ← translation_mulVec_initialVec,
        norm_toLp_mulVec_of_mem_unitary translation_mem_unitary]
    have p1 := star_dotProduct_eq_zero hOh o1 o2 (by norm_num)
    have p2 := star_dotProduct_eq_zero hOh o2 o1 (by norm_num)
    have p3 := star_dotProduct_eq_zero hOh o3 o1 (by norm_num)
    have p4 := star_dotProduct_eq_zero hOh o3 o2 (by norm_num)
    have p5 := star_dotProduct_eq_zero hOh o4 o1 (by norm_num)
    have p6 := star_dotProduct_eq_zero hOh o4 o2 (by norm_num)
    have e : φ = ((aP + aM) / 2) • x + ((aP - aM) / 2) • x' + (-sP / 2) • zP + (sM / 2) • zM := by
      have hPx : P = x + x' := by
        rw [hx, hx', initialVec, translatedVec]
        module
      have hMx : M = x' - x := by
        rw [hx, hx', initialVec, translatedVec]
        module
      simp only [φ, hvP, hvM]
      rw [hPx, hMx]
      module
    have e' : O *ᵥ φ = (-4 * ((aP + aM) / 2)) • x + (4 * ((aP - aM) / 2)) • x' := by
      rw [e, mulVec_add, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul,
        mulVec_smul, o1, o2, o3, o4]
      push_cast
      module
    rw [e', e]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, p1, p2, p3, p4, p5, p6, n1, n2, smul_eq_mul, mul_zero, add_zero, zero_add]
    have a1 : star ((aP + aM) / 2) = (aP + aM) / 2 := by
      simp [haP, haM, -Complex.ofReal_cos, Complex.conj_ofReal]
    have a2 : star ((aP - aM) / 2) = (aP - aM) / 2 := by
      simp [haP, haM, -Complex.ofReal_cos, Complex.conj_ofReal]
    rw [a1, a2]
    push_cast
    simp only [haP, haM]
    push_cast
    ring
  have h4 := abs_re_star_dotProduct_mulVec_sub_le O (U *ᵥ x) φ
  rw [h3, Complex.ofReal_re, norm_toLp_mulVec_of_mem_unitary hUu, ← hN] at h4
  have h5 := violation_normalized_eq H (s / lam) N x hψ U hU hUu
  have h8 : violation H ((N⁻¹ : ℂ) • x) (s / lam) -
      (1 - Real.cos (ωP * s) * Real.cos (ωM * s)) =
        1 / 4 * (N⁻¹ ^ 2 * ((star (U *ᵥ x) ⬝ᵥ O *ᵥ (U *ᵥ x)).re -
          -4 * (Real.cos (ωP * s) * Real.cos (ωM * s)) * N ^ 2)) := by
    rw [h5, ← hO]
    field_simp
    ring
  rw [h8, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ N⁻¹ ^ 2)]
  have h9 : ‖O‖ * (N + ‖toLp 2 φ‖) * ‖toLp 2 (U *ᵥ x - φ)‖ ≤
      ‖O‖ * (N + K) * ((CP + CM) * ε) := by gcongr
  calc _ ≤ 1 / 4 * (N⁻¹ ^ 2 * (‖O‖ * (N + K) * ((CP + CM) * ε))) := by
        gcongr
        exact h4.trans h9
    _ = _ := by ring

/-- **The law of the violation on four sites.** Let `J_a ≠ 0` and `J_f ≠ 0`. There is a normalized
state `ψ` with two bosons, with `G_j ψ = 0` for all `j` and with `H₀ ψ = 0`, such that for every
gauge-breaking error `H₁` with real coefficients `c₁, …, c₄` the violation at the time `s / λ` is
`1 - cos(ω₀ s) cos(ω_π s)` up to `C |λ| (1 + |s|)`. -/
theorem exists_abs_violation_sub_le (hJa : Ja ≠ 0) (hJf : Jf ≠ 0) :
    ∃ ψ : Config 4 → ℂ, ‖toLp 2 ψ‖ = 1 ∧ (∀ j, gaussOp j *ᵥ ψ = 0) ∧
      hamiltonian 4 Ja Jf *ᵥ ψ = 0 ∧ numberProj 4 2 *ᵥ ψ = ψ ∧
      ∀ c₁ c₂ c₃ c₄ : ℝ, ∃ C, 0 ≤ C ∧ ∀ lam s : ℝ, lam ≠ 0 →
        |violation (faulty 4 Ja Jf c₁ c₂ c₃ c₄ lam) ψ (s / lam) -
          (1 - Real.cos (freqZero Ja Jf c₃ c₄ * s) * Real.cos (freqPi Ja Jf c₁ c₂ c₃ c₄ * s))| ≤
            C * (|lam| * (1 + |s|)) := by
  obtain ⟨f, rfl⟩ : ∃ f, Jf = Ja * f := ⟨Jf / Ja, by field_simp⟩
  have hf : f ≠ 0 := right_ne_zero_of_mul hJf
  set x := initialVec f with hx
  set N := ‖toLp 2 x‖ with hN
  have hN0 : 0 < N := norm_pos_iff.mpr fun h ↦ initialVec_ne_zero (congrArg ofLp h)
  have hP0 := isZeroMode_plusY.hamiltonian_mulVec_eq_zero (f := f) Ja
  have hM0 := isZeroMode_minusY.hamiltonian_mulVec_eq_zero (f := f) Ja
  set H₀ := hamiltonian 4 Ja (Ja * f) with hH₀
  have hψ : ‖toLp 2 ((N⁻¹ : ℂ) • x)‖ = 1 := by
    rw [toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le,
      inv_mul_cancel₀ hN0.ne']
  refine ⟨(N⁻¹ : ℂ) • x, hψ, fun j ↦ ?_, ?_, ?_, fun c₁ c₂ c₃ c₄ ↦ ?_⟩
  · rw [mulVec_smul, hx, gaussOp_mulVec_initialVec, smul_zero]
  · rw [mulVec_smul, hx, initialVec, mulVec_smul, mulVec_sub, hP0, hM0, sub_zero, smul_zero,
      smul_zero]
  · rw [mulVec_smul, hx, numberProj_mulVec_initialVec]
  set P := polyVec f 1 plusY
  set M := polyVec f (-1) minusY
  set zP := partnerZero f c₃ c₄ with hzP
  set zM := partnerPi f c₁ c₂ c₃ c₄ with hzM
  set H₁ := errorTerm 4 c₁ c₂ c₃ c₄ with hH₁
  set ωP := freqZero Ja (Ja * f) c₃ c₄ with hωP
  set ωM := freqPi Ja (Ja * f) c₁ c₂ c₃ c₄ with hωM
  have hh : ∀ lam : ℝ, (H₀ + (lam : ℂ) • H₁).IsHermitian := fun lam ↦ by
    simpa only [faulty] using isHermitian_faulty (L := 4) Ja (Ja * f) c₁ c₂ c₃ c₄ lam
  have hh₀ : H₀.IsHermitian := by simpa using hh 0
  have hh₁ : H₁.IsHermitian := by
    have h := (hh 1).sub hh₀
    simpa using h
  have hq : 0 ≤ c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2 := by nlinarith [sq_nonneg (c₃ - c₄), sq_nonneg (c₃ + c₄)]
  have eP : ωP ^ 2 = 4 * (c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2) / (3 * (1 + f ^ 2)) := by
    rw [hωP, freqZero, Real.sq_sqrt (by positivity)]
    field_simp
  have eM : ωM ^ 2 = 4 * ((c₁ + c₂) * f - c₃ + c₄) ^ 2 / (3 * (1 + f ^ 2)) := by
    rw [hωM, freqPi, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have wP : ωP = 0 → zP = 0 := fun h ↦ by
    have h1 : c₃ ^ 2 - c₃ * c₄ + c₄ ^ 2 = 0 := by
      rw [h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at eP
      rcases eP with h1 | h1
      · linarith
      · exact absurd h1 (by positivity)
    exact partnerZero_eq_zero f h1
  have wM : ωM = 0 → zM = 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at eM
    rcases eM with h1 | h1
    · exact partnerPi_eq_zero (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
    · exact absurd h1 (by positivity)
  have zP0 : H₀ *ᵥ zP = 0 := by
    rw [hzP, partnerZero, mulVec_add, mulVec_smul, mulVec_smul,
      isZeroMode_plusZ3.hamiltonian_mulVec_eq_zero, isZeroMode_plusZ4.hamiltonian_mulVec_eq_zero]
    simp
  have zM0 : H₀ *ᵥ zM = 0 := by
    rw [hzM, partnerPi, mulVec_smul, isZeroMode_minusZ.hamiltonian_mulVec_eq_zero, smul_zero]
  obtain ⟨uP, huP⟩ := exists_errorTerm_mulVec_plusY c₁ c₂ c₃ c₄ hJa hf
  obtain ⟨uM, huM⟩ := exists_errorTerm_mulVec_minusY c₁ c₂ c₃ c₄ hJa hf
  obtain ⟨wP', hwP⟩ := exists_errorTerm_mulVec_partnerZero (f := f) c₁ c₂ c₃ c₄ hJa
  obtain ⟨wM', hwM⟩ := exists_errorTerm_mulVec_partnerPi c₁ c₂ c₃ c₄ hJa hf
  rw [← eP] at hwP
  rw [← eM] at hwM
  obtain ⟨CP, hCP, bP⟩ := exists_norm_exp_sub_oscillation_le hh₀ hh₁ hP0 zP0 huP hwP wP
  obtain ⟨CM, hCM, bM⟩ := exists_norm_exp_sub_oscillation_le hh₀ hh₁ hM0 zM0 huM hwM wM
  unfold faulty
  exact exists_abs_violation_sub_le_of_oscillations c₁ c₂ c₃ c₄ f ωP ωM CP CM H₀ H₁ hh
    hCP hCM bP bM

/-- **Full violation is exceeded at a time of the order `1/λ`.** If `ω₀ ≠ ω_π`, then at the time
`t = π / ((ω₀ + ω_π) λ)` the violation of the state of `exists_abs_violation_sub_le` is larger than
`1` by a positive constant that does not depend on `λ`, for all small `λ`. So its maximal violation
is not delayed to times of the order `λ^{-L/2} = λ^{-2}`. -/
theorem exists_one_add_le_violation (hJa : Ja ≠ 0) (hJf : Jf ≠ 0) :
    ∃ ψ : Config 4 → ℂ, ‖toLp 2 ψ‖ = 1 ∧ (∀ j, gaussOp j *ᵥ ψ = 0) ∧
      ∀ c₁ c₂ c₃ c₄ : ℝ, freqZero Ja Jf c₃ c₄ ≠ freqPi Ja Jf c₁ c₂ c₃ c₄ →
        ∃ s δ lam₀ : ℝ, 0 < s ∧ 0 < δ ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
          1 + δ ≤ violation (faulty 4 Ja Jf c₁ c₂ c₃ c₄ lam) ψ (s / lam) := by
  obtain ⟨ψ, h1, h2, -, -, h⟩ := exists_abs_violation_sub_le hJa hJf
  refine ⟨ψ, h1, h2, fun c₁ c₂ c₃ c₄ hne ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h c₁ c₂ c₃ c₄
  set p := freqZero Ja Jf c₃ c₄
  set q := freqPi Ja Jf c₁ c₂ c₃ c₄
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hpq : 0 < p + q := by
    rcases hp.eq_or_lt with h0 | h0
    · rcases hq.eq_or_lt with h0' | h0'
      · exact absurd (h0.symm.trans h0') hne
      · positivity
    · positivity
  let s : ℝ := Real.pi / (p + q)
  have hs : 0 < s := div_pos Real.pi_pos hpq
  have hc : Real.cos (p * s) * Real.cos (q * s) = -((1 - Real.cos ((p - q) * s)) / 2) := by
    have e1 : (p + q) * s = Real.pi := by
      simp only [s]
      field_simp
    have e2 := Real.cos_add (p * s) (q * s)
    have e3 := Real.cos_sub (p * s) (q * s)
    rw [← add_mul, e1, Real.cos_pi] at e2
    rw [← sub_mul] at e3
    linarith
  have hlt : Real.cos ((p - q) * s) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h0 ↦ ?_
    have h3 : (p - q) * s = 0 := by
      refine (Real.cos_eq_one_iff_of_lt_of_lt ?_ ?_).mp h0
      · have : -(p + q) * s ≤ (p - q) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
        have e1 : (p + q) * s = Real.pi := by
          simp only [s]
          field_simp
        linarith [Real.pi_pos]
      · have : (p - q) * s ≤ (p + q) * s := mul_le_mul_of_nonneg_right (by linarith) hs.le
        have e1 : (p + q) * s = Real.pi := by
          simp only [s]
          field_simp
        linarith [Real.pi_pos]
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hs.ne'))
  set d := (1 - Real.cos ((p - q) * s)) / 2 with hd
  have hd0 : 0 < d := by
    rw [hd]
    linarith
  have hD : 0 < C * (1 + |s|) + 1 := by positivity
  refine ⟨s, d / 2, d / 2 / (C * (1 + |s|) + 1), hs, by positivity, by positivity,
    fun lam hl hl' ↦ ?_⟩
  have h3 := (abs_le.mp (hb lam s hl.ne')).1
  rw [hc, abs_of_pos hl] at h3
  rw [le_div_iff₀ hD] at hl'
  have h4 : C * (lam * (1 + |s|)) ≤ d / 2 := by nlinarith
  linarith

private theorem continuous_violation_div {n : ℕ} [NeZero n] (H : Matrix (Config n) (Config n) ℂ)
    (ψ : Config n → ℂ) (lam : ℝ) :
    Continuous fun s : ℝ ↦ violation H ψ (s / lam) := by
  unfold violation
  refine continuous_const.mul (continuous_finsetSum (f := fun j s ↦
    (star ψ ⬝ᵥ flow H (s / lam) (gaussOp j) *ᵥ ψ).re) univ fun j _ ↦ ?_)
  have h3 : Continuous fun s : ℝ ↦ flow H (s / lam) (gaussOp j) :=
    (continuous_flow H _).comp (continuous_id.div_const lam)
  exact Complex.continuous_re.comp (continuous_const.dotProduct
    (h3.matrix_mulVec continuous_const))

private theorem abs_meanViolation_sub_one_le {n : ℕ} [NeZero n]
    (H : Matrix (Config n) (Config n) ℂ) (ψ : Config n → ℂ)
    {p q C lam S : ℝ} (hC : 0 ≤ C) (hl : 0 < lam) (hS : 0 < S)
    (hpq : p + q ≠ 0) (hpq' : p - q ≠ 0)
    (hb : ∀ s : ℝ, |violation H ψ (s / lam) -
        (1 - Real.cos (p * s) * Real.cos (q * s))| ≤ C * (|lam| * (1 + |s|))) :
    |meanViolation H ψ (S / lam) - 1| ≤
      (|(p + q)⁻¹| + |(p - q)⁻¹|) / S + C * (lam * (1 + S)) := by
  have hcont : Continuous fun s : ℝ ↦ violation H ψ (s / lam) :=
    continuous_violation_div H ψ lam
  let F : ℝ → ℝ := fun s ↦ (Real.sin ((p + q) * s) / (p + q) + Real.sin ((p - q) * s) / (p - q)) / 2
  have hF : ∀ s, HasDerivAt F (Real.cos (p * s) * Real.cos (q * s)) s := fun s ↦ by
    have e : ∀ a : ℝ, a ≠ 0 → HasDerivAt (fun s ↦ Real.sin (a * s) / a) (Real.cos (a * s)) s :=
      fun a ha ↦ by
        refine ((((hasDerivAt_id s).const_mul a).sin).div_const a).congr_deriv ?_
        simp only [id]
        field_simp
    refine (((e _ hpq).add (e _ hpq')).div_const 2).congr_deriv ?_
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  have hcc : Continuous fun s ↦ Real.cos (p * s) * Real.cos (q * s) := by fun_prop
  have hI : ∫ s in (0 : ℝ)..S, Real.cos (p * s) * Real.cos (q * s) = F S := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (hcc.intervalIntegrable _ _)]
    simp [F]
  have hFb : |F S| ≤ |(p + q)⁻¹| + |(p - q)⁻¹| := by
    have e : ∀ a : ℝ, |Real.sin (a * S) / a| ≤ |a⁻¹| := fun a ↦ by
      rw [div_eq_mul_inv, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    simp only [F]
    rw [abs_div, abs_two]
    have h3 := (abs_add_le _ _).trans (add_le_add (e (p + q)) (e (p - q)))
    have h4 : 0 ≤ |(p + q)⁻¹| + |(p - q)⁻¹| := by positivity
    linarith
  have hm : meanViolation H ψ (S / lam) = (1 / S) * ∫ s in (0 : ℝ)..S, violation H ψ (s / lam) := by
    rw [meanViolation, intervalIntegral.integral_comp_div _ hl.ne', zero_div, smul_eq_mul]
    field_simp
  have hd : (∫ s in (0 : ℝ)..S, violation H ψ (s / lam)) - S + F S =
      ∫ s in (0 : ℝ)..S, (violation H ψ (s / lam) -
        (1 - Real.cos (p * s) * Real.cos (q * s))) := by
    have e1 : IntervalIntegrable (fun s ↦ 1 - Real.cos (p * s) * Real.cos (q * s))
        MeasureTheory.volume 0 S := (continuous_const.sub hcc).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) e1,
      intervalIntegral.integral_sub intervalIntegrable_const (hcc.intervalIntegrable _ _), hI,
      intervalIntegral.integral_const]
    simp
    ring
  have hn : ‖∫ s in (0 : ℝ)..S, (violation H ψ (s / lam) -
      (1 - Real.cos (p * s) * Real.cos (q * s)))‖ ≤ C * (lam * (1 + S)) * |S - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le hS.le] at hs
    refine (hb s).trans ?_
    rw [abs_of_pos hl, abs_of_pos hs.1]
    have := hs.2
    gcongr
  rw [← hd, sub_zero, abs_of_pos hS, Real.norm_eq_abs] at hn
  have h5 : meanViolation H ψ (S / lam) - 1 =
      (1 / S) * (((∫ s in (0 : ℝ)..S, violation H ψ (s / lam)) - S + F S) - F S) := by
    rw [hm]
    field_simp
    ring
  rw [h5, abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
  have h6 := (abs_sub _ _).trans (add_le_add hn hFb)
  calc _ ≤ 1 / S * (C * (lam * (1 + S)) * S + (|(p + q)⁻¹| + |(p - q)⁻¹|)) := by gcongr
    _ = _ := by
      field_simp
      ring

/-- **The time average reaches full violation at times of the order `1/λ`.** If `ω₀ ≠ ω_π`, then the
mean of the violation over `[0, S / λ]` is `1`, up to `B / S + C λ (1 + S)`, with constants `B`, `C`
that do not depend on `λ` and `S`. -/
theorem exists_abs_meanViolation_sub_one_le_four (hJa : Ja ≠ 0) (hJf : Jf ≠ 0) :
    ∃ ψ : Config 4 → ℂ, ‖toLp 2 ψ‖ = 1 ∧ (∀ j, gaussOp j *ᵥ ψ = 0) ∧
      ∀ c₁ c₂ c₃ c₄ : ℝ, freqZero Ja Jf c₃ c₄ ≠ freqPi Ja Jf c₁ c₂ c₃ c₄ →
        ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ lam S : ℝ, 0 < lam → 0 < S →
          |meanViolation (faulty 4 Ja Jf c₁ c₂ c₃ c₄ lam) ψ (S / lam) - 1| ≤
            B / S + C * (lam * (1 + S)) := by
  obtain ⟨ψ, h1, h2, -, -, h⟩ := exists_abs_violation_sub_le hJa hJf
  refine ⟨ψ, h1, h2, fun c₁ c₂ c₃ c₄ hne ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h c₁ c₂ c₃ c₄
  set p := freqZero Ja Jf c₃ c₄
  set q := freqPi Ja Jf c₁ c₂ c₃ c₄
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hpq : p + q ≠ 0 := fun h0 ↦ hne (by linarith)
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨|(p + q)⁻¹| + |(p - q)⁻¹|, C, by positivity, hC, fun lam S hl hS ↦ ?_⟩
  exact abs_meanViolation_sub_one_le _ ψ hC hl hS hpq hpq' (fun s ↦ hb lam s hl.ne')

end Z2Staircase

end LGT

end
