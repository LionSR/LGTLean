/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantEnergy

/-!
# Min-max values of the energy forms

For a class `𝒜` of real functions, a quadratic form `q` and a squared norm `N`, the `k`-th min-max
value, counted from zero, is the infimum of the numbers `e` for which there are `k + 1` functions in
`𝒜` whose nonzero linear combinations `ψ` have `N ψ > 0` and `q ψ ≤ e N ψ`
(`LGT.Orbifold.minMax`). For the form of a self-adjoint operator with discrete spectrum and a form
core `𝒜` this is the `k`-th eigenvalue, counted with multiplicity; no operator is used here.

The levels of the orbifold form are `LGT.Orbifold.orbifoldLevel`, those of the Kogut–Susskind form
`LGT.Orbifold.ksLevel`. The lowest ones are the ground energies (`LGT.Orbifold.orbifoldLevel_zero`,
`LGT.Orbifold.ksLevel_zero`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

/-- A linear combination of real functions. -/
def combo {X ι : Type*} [Fintype ι] (c : ι → ℝ) (ψ : ι → X → ℝ) (x : X) : ℝ := ∑ i, c i * ψ i x

/-- `k + 1` functions of the class `𝒜` span a space on which `q ≤ e N` and `N` is positive. -/
def IsTrial {X : Type*} (𝒜 : Set (X → ℝ)) (q N : (X → ℝ) → ℝ) (k : ℕ) (e : ℝ)
    (ψ : Fin (k + 1) → X → ℝ) : Prop :=
  (∀ i, ψ i ∈ 𝒜) ∧ (∀ c : Fin (k + 1) → ℝ, c ≠ 0 → 0 < N (combo c ψ)) ∧
    ∀ c : Fin (k + 1) → ℝ, q (combo c ψ) ≤ e * N (combo c ψ)

/-- **The `k`-th min-max value**, counted from zero. -/
def minMax {X : Type*} (𝒜 : Set (X → ℝ)) (q N : (X → ℝ) → ℝ) (k : ℕ) : ℝ :=
  sInf {e | ∃ ψ, IsTrial 𝒜 q N k e ψ}

section General

variable {X : Type*} {𝒜 : Set (X → ℝ)} {q N : (X → ℝ) → ℝ} {k : ℕ}

theorem minMax_bddBelow (hq : ∀ ψ, 0 ≤ q ψ) : BddBelow {e | ∃ ψ, IsTrial 𝒜 q N k e ψ} := by
  refine ⟨0, fun e ⟨ψ, _, h2, h3⟩ ↦ ?_⟩
  have h : (fun _ ↦ 1 : Fin (k + 1) → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  by_contra hlt
  have h4 := (hq _).trans (h3 fun _ ↦ 1)
  have h5 := mul_neg_of_neg_of_pos (not_le.1 hlt) (h2 _ h)
  linarith

theorem minMax_le (hq : ∀ ψ, 0 ≤ q ψ) {e : ℝ} {ψ : Fin (k + 1) → X → ℝ}
    (h : IsTrial 𝒜 q N k e ψ) : minMax 𝒜 q N k ≤ e := csInf_le (minMax_bddBelow hq) ⟨ψ, h⟩

theorem le_minMax {b : ℝ} (hne : ∃ e ψ, IsTrial 𝒜 q N k e ψ)
    (h : ∀ e ψ, IsTrial 𝒜 q N k e ψ → b ≤ e) : b ≤ minMax 𝒜 q N k :=
  le_csInf hne fun e ⟨ψ, hψ⟩ ↦ h e ψ hψ

theorem exists_isTrial_lt (hne : ∃ e ψ, IsTrial 𝒜 q N k e ψ) {ω : ℝ} (hω : 0 < ω) :
    ∃ e ψ, IsTrial 𝒜 q N k e ψ ∧ e < minMax 𝒜 q N k + ω := by
  obtain ⟨e, ⟨ψ, h⟩, he⟩ := Real.lt_sInf_add_pos (s := {e | ∃ ψ, IsTrial 𝒜 q N k e ψ}) hne hω
  exact ⟨e, ψ, h, he⟩

theorem combo_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (ψ : ι → X → ℝ) :
    combo (Pi.single i 1) ψ = ψ i := by
  funext x
  simp [combo, Pi.single_apply]

/-- The lowest min-max value is the infimum of the Rayleigh quotients. -/
theorem minMax_zero (hN : ∀ (c : ℝ) ψ, N (fun x ↦ c * ψ x) = c ^ 2 * N ψ)
    (hq : ∀ (c : ℝ) ψ, q (fun x ↦ c * ψ x) = c ^ 2 * q ψ) (hq0 : ∀ ψ, 0 ≤ q ψ) :
    minMax 𝒜 q N 0 = sInf {e | ∃ ψ ∈ 𝒜, 0 < N ψ ∧ e = q ψ / N ψ} := by
  have hc : ∀ (c : Fin (0 + 1) → ℝ) (ψ : Fin (0 + 1) → X → ℝ),
      combo c ψ = fun x ↦ c 0 * ψ 0 x := fun c ψ ↦ by
    funext x; simp [combo]
  have hiff : ∀ (e : ℝ) (ψ : Fin (0 + 1) → X → ℝ),
      IsTrial 𝒜 q N 0 e ψ ↔ ψ 0 ∈ 𝒜 ∧ 0 < N (ψ 0) ∧ q (ψ 0) / N (ψ 0) ≤ e := by
    intro e ψ
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := h2 (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))
      have h5 := h3 fun _ ↦ 1
      rw [hc] at h4 h5
      simp only [one_mul] at h4 h5
      exact ⟨h1 0, h4, (div_le_iff₀ h4).2 h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h1, fun c h ↦ ?_, fun c ↦ ?_⟩
      · have h0 : c 0 ≠ 0 := fun h' ↦ h (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h')
        rw [hc, hN]; positivity
      · rw [hc, hN, hq]
        have := (div_le_iff₀ h2).1 h3
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (c 0))]
  by_cases hne : ∃ ψ ∈ 𝒜, 0 < N ψ
  · obtain ⟨φ, hφ, hφ0⟩ := hne
    have hb : BddBelow {e | ∃ ψ ∈ 𝒜, 0 < N ψ ∧ e = q ψ / N ψ} :=
      ⟨0, fun e ⟨ψ, _, h4, h5⟩ ↦ h5 ▸ div_nonneg (hq0 _) h4.le⟩
    refine le_antisymm (le_csInf ⟨_, φ, hφ, hφ0, rfl⟩ ?_)
      (le_minMax ⟨_, fun _ ↦ φ, (hiff _ _).2 ⟨hφ, hφ0, le_rfl⟩⟩ fun e ψ h ↦ ?_)
    · rintro e ⟨ψ, h3, h4, rfl⟩
      exact minMax_le hq0 ((hiff _ fun _ ↦ ψ).2 ⟨h3, h4, le_rfl⟩)
    · have h2 := (hiff e ψ).1 h
      exact (csInf_le hb ⟨ψ 0, h2.1, h2.2.1, rfl⟩).trans h2.2.2
  · have h1 : {e | ∃ ψ, IsTrial 𝒜 q N 0 e ψ} = ∅ := eq_empty_of_forall_notMem fun e ⟨ψ, hψ⟩ ↦
      hne ⟨ψ 0, ((hiff e ψ).1 hψ).1, ((hiff e ψ).1 hψ).2.1⟩
    have h2 : {e | ∃ ψ ∈ 𝒜, 0 < N ψ ∧ e = q ψ / N ψ} = ∅ :=
      eq_empty_of_forall_notMem fun e ⟨ψ, h3, h4, _⟩ ↦ hne ⟨ψ, h3, h4⟩
    rw [minMax, h1, h2]

end General

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-- **The levels of `-½ Δ + W`**: the min-max values of its form on compactly supported `C¹`
functions. -/
def orbifoldLevel (μ : Measure (L → Matrix n n ℂ)) (W : (L → Matrix n n ℂ) → ℝ) (k : ℕ) : ℝ :=
  minMax {ψ | IsTest ψ} (formOf μ W) (normSqF μ) k

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- **The levels of the Kogut–Susskind Hamiltonian** with the potential `S`: the min-max values of
its form on `C¹` functions. -/
def ksLevel (S : (L → Matrix n n ℂ) → ℝ) (k : ℕ) : ℝ :=
  minMax {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k

theorem grad_const_mul (c : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    grad (fun Y ↦ c * ψ Y) Y = c • grad ψ Y := by
  have h : fderiv ℝ (fun Y ↦ c * ψ Y) Y = c • fderiv ℝ ψ Y :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := ψ) c) Y
  funext l
  simp only [grad, h, map_smul, Pi.smul_apply]

theorem lieProj_smul (c : ℝ) (A : Matrix n n ℂ) : lieProj (c • A) = c • lieProj A := by
  have h1 : (trace (c • A)).im = c * (trace A).im := by
    rw [trace_smul, Complex.smul_im, smul_eq_mul]
  have h2 : (((c * (trace A).im / Fintype.card n : ℝ) : ℂ) * Complex.I) =
      c • ((((trace A).im / Fintype.card n : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [lieProj, lieProj, h1, h2, conjTranspose_smul, star_trivial, smul_assoc]
  simp only [smul_sub, smul_comm c (1 / 2 : ℝ)]

theorem groupGrad_const_mul (c : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    groupGrad (fun Y ↦ c * ψ Y) Y = c • groupGrad ψ Y := by
  funext l
  rw [groupGrad, grad_const_mul, Pi.smul_apply, Matrix.smul_mul, lieProj_smul]
  rfl

/-- The lowest level is the ground energy. -/
theorem orbifoldLevel_zero {μ : Measure (L → Matrix n n ℂ)} {W : (L → Matrix n n ℂ) → ℝ}
    (hW : ∀ Y, 0 ≤ W Y) : orbifoldLevel μ W 0 = groundEnergy μ W := by
  refine minMax_zero (fun c ψ ↦ ?_) (fun c ψ ↦ ?_) (formOf_nonneg hW)
  · rw [normSqF, normSqF, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)
  · rw [formOf, formOf, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun Y ↦ by
      simp only [grad_const_mul, sqF_smul]; ring)

/-- The lowest level is the ground energy. -/
theorem ksLevel_zero {S : (L → Matrix n n ℂ) → ℝ} (hS : ∀ Y, 0 ≤ S Y) :
    ksLevel ν S 0 = kogutSusskindEnergy ν S := by
  refine minMax_zero (fun c ψ ↦ ?_) (fun c ψ ↦ ?_) (ksForm_nonneg ν hS)
  · rw [ksNorm, ksNorm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun Y ↦ by simp only; ring)
  · rw [ksForm, ksForm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun Y ↦ by
      simp only [groupGrad_const_mul, sqF_smul]; ring)

end LGT.Orbifold
