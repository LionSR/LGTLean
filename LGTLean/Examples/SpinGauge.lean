/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CutoffFlux
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Example: the spin-gauge truncation of compact QED

The spin-gauge model truncates the electric field of a `U(1)` link to the values
`m ∈ {-ℓ, …, ℓ}` of `L_z` in the spin-`ℓ` representation, and replaces the unitary raising
operator by the normalized ladder operator
`U = L₊ / √(ℓ(ℓ+1))`, `U |ℓ m⟩ = √(1 - m(m+1)/(ℓ(ℓ+1))) |ℓ, m+1⟩`.

The truncated link variable is not unitary, but its matrix elements depend on the flux only, so
it keeps the transformation laws of the link variable: the spin-gauge link is a gauge link
(`LGT.AbelianFlux.weightedLink`), and the spin-gauge Hamiltonian `eq:HSG`, a function of `L_z`
plus plaquette terms, is gauge invariant
(`LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian`). This file proves the matrix
elements of the source, that `U` annihilates the highest weight, the angular momentum relations
`[L_z, L₊] = L₊` and `[L₊, L₋] = 2 L_z` on the spin-`ℓ` states, and that functions of `L_z` are
electric terms.

The link space is that of the untruncated integer flux, `ℤ →₀ ℂ`; the truncated link acts on the
span of the `2ℓ + 1` states `|m⟩`, `|m| ≤ ℓ`, and annihilates the others.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, Section 5.2 (truncated cQED), lines
1867–1898, `eq:HSG`.

**Scope restriction (truncation):** these are statements about the truncated theory. Recorded in
`docs/paper-gaps/zb14_link_truncation.tex`.

## Main definitions

* `LGT.SpinGauge.link` — the spin-gauge link.

## Main results

* `LGT.SpinGauge.U_single` — `U |m⟩ = √(1 - m(m+1)/(ℓ(ℓ+1))) |m + 1⟩` for `|m| ≤ ℓ`.
* `LGT.SpinGauge.U_top` — `U |ℓ⟩ = 0`.
* `LGT.SpinGauge.Lz_mul_U_sub` — `[L_z, U] = U`.
* `LGT.SpinGauge.commutator_U_Urev_single` — `[U, U†] |m⟩ = 2m/(ℓ(ℓ+1)) |m⟩` for `|m| ≤ ℓ`, that
  is `[L₊, L₋] = 2 L_z`.
-/

noncomputable section

namespace LGT

open AbelianFlux

namespace SpinGauge

variable {G : Type*} [Group G] (c : G →* ℂˣ) (ℓ : ℕ)

/-- `|m| ≤ ℓ`. -/
def InRange (m : ℤ) : Prop :=
  -(ℓ : ℤ) ≤ m ∧ m ≤ ℓ

instance (m : ℤ) : Decidable (InRange ℓ m) := by
  unfold InRange
  infer_instance

/-- `1 - m(m+1)/(ℓ(ℓ+1))`, the square of the matrix element of `U` at `|m⟩`. -/
def up (m : ℤ) : ℝ :=
  1 - (m : ℝ) * (m + 1) / ((ℓ : ℝ) * (ℓ + 1))

/-- The weight of the raising operator: `√(1 - m(m+1)/(ℓ(ℓ+1)))` for `|m| ≤ ℓ`, and `0` outside. -/
def wUp (m : ℤ) : ℂ :=
  if InRange ℓ m then (Real.sqrt (up ℓ m) : ℂ) else 0

/-- The weight of the lowering operator: `√(1 - m(m-1)/(ℓ(ℓ+1)))` for `|m| ≤ ℓ`, and `0`
outside. -/
def wDown (m : ℤ) : ℂ :=
  if InRange ℓ m then (Real.sqrt (up ℓ (m - 1)) : ℂ) else 0

/-- **The spin-gauge link**: `U = L₊/√(ℓ(ℓ+1))` and `U† = L₋/√(ℓ(ℓ+1))` in the flux basis. It
is a gauge link. Source: arXiv:1503.02312v2, lines 1880–1883. -/
def link : GaugeLink (charRep c) (Module.End ℂ (ℤ →₀ ℂ)) :=
  weightedLink (integerPairing c) 1 (integerPairing_one c) (wUp ℓ) (wDown ℓ)

/-- The link variable. -/
abbrev U : Module.End ℂ (ℤ →₀ ℂ) :=
  raiseW 1 (wUp ℓ)

/-- The reverse link variable. -/
abbrev Urev : Module.End ℂ (ℤ →₀ ℂ) :=
  lowerW 1 (wDown ℓ)

theorem link_U : (link c ℓ).U = Matrix.of fun _ _ ↦ U ℓ :=
  rfl

theorem link_Urev : (link c ℓ).Urev = Matrix.of fun _ _ ↦ Urev ℓ :=
  rfl

/-- **The matrix elements of the source**: `U |m⟩ = √(1 - m(m+1)/(ℓ(ℓ+1))) |m + 1⟩` for
`|m| ≤ ℓ`. Source: arXiv:1503.02312v2, lines 1891–1893. -/
theorem U_single {m : ℤ} (hm : InRange ℓ m) (a : ℂ) :
    U ℓ (Finsupp.single m a) = Finsupp.single (m + 1) ((Real.sqrt (up ℓ m) : ℂ) * a) := by
  simp [raiseW_single, wUp, hm]

/-- `U† |m⟩ = √(1 - m(m-1)/(ℓ(ℓ+1))) |m - 1⟩` for `|m| ≤ ℓ`. -/
theorem Urev_single {m : ℤ} (hm : InRange ℓ m) (a : ℂ) :
    Urev ℓ (Finsupp.single m a) = Finsupp.single (m - 1) ((Real.sqrt (up ℓ (m - 1)) : ℂ) * a) := by
  simp [lowerW_single, wDown, hm]

theorem up_self (hℓ : 0 < ℓ) : up ℓ ℓ = 0 := by
  have : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  rw [up]
  push_cast
  field_simp
  ring

/-- **`U` annihilates the highest weight**: `U |ℓ⟩ = 0`, so `U` maps the span of the states
`|m⟩`, `|m| ≤ ℓ`, into itself. -/
theorem U_top (hℓ : 0 < ℓ) (a : ℂ) : U ℓ (Finsupp.single (ℓ : ℤ) a) = 0 := by
  rw [U_single ℓ ⟨by omega, le_rfl⟩, up_self ℓ hℓ]
  simp

/-- **`U†` annihilates the lowest weight**: `U† |-ℓ⟩ = 0`. -/
theorem Urev_bottom (hℓ : 0 < ℓ) (a : ℂ) : Urev ℓ (Finsupp.single (-(ℓ : ℤ)) a) = 0 := by
  rw [Urev_single ℓ ⟨le_rfl, by omega⟩]
  have : up ℓ (-(ℓ : ℤ) - 1) = 0 := by
    have : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
    rw [up]
    push_cast
    field_simp
    ring
  simp [this]

/-- `L_z`, the electric field, a function of the flux. -/
def Lz : Module.End ℂ (ℤ →₀ ℂ) :=
  fluxOperator fun m ↦ (m : ℂ)

/-- Functions of `L_z`, such as the electric energy `L_z²` of `eq:HSG`, are electric terms of the
spin-gauge link. -/
theorem fluxOperator_mem_invariants (f : ℤ → ℂ) :
    fluxOperator f ∈ (link c ℓ).invariants :=
  fluxOperator_mem_invariants_weighted _ _ _ _ _ f

/-- **`[L_z, U] = U`**, the commutation relation `[L_z, L₊] = L₊`. -/
theorem Lz_mul_U_sub : Lz * U ℓ - U ℓ * Lz = U ℓ :=
  Finsupp.lhom_ext fun m a ↦ by
    simp only [Lz, fluxOperator, LinearMap.sub_apply, Module.End.mul_apply, raiseW_single,
      diagEnd_single, Int.cast_add, Int.cast_one, ← Finsupp.single_sub]
    congr 1
    ring

/-- **`[L_z, U†] = -U†`**, the commutation relation `[L_z, L₋] = -L₋`. -/
theorem Lz_mul_Urev_sub : Lz * Urev ℓ - Urev ℓ * Lz = -Urev ℓ :=
  Finsupp.lhom_ext fun m a ↦ by
    simp only [Lz, fluxOperator, LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply,
      lowerW_single, diagEnd_single, Int.cast_sub, Int.cast_one, ← Finsupp.single_sub,
      ← Finsupp.single_neg]
    congr 1
    ring

theorem up_nonneg {m : ℤ} (hm : InRange ℓ m) (hℓ : 0 < ℓ) : 0 ≤ up ℓ m := by
  obtain ⟨h1, h2⟩ := hm
  have hpos : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  have h1' : -(ℓ : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ ℓ := by exact_mod_cast h2
  rw [up, sub_nonneg, div_le_one hpos]
  nlinarith

theorem up_pred_nonneg {m : ℤ} (hm : InRange ℓ m) (hℓ : 0 < ℓ) : 0 ≤ up ℓ (m - 1) := by
  obtain ⟨h1, h2⟩ := hm
  have hpos : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
  have h1' : -(ℓ : ℝ) ≤ m := by exact_mod_cast h1
  have h2' : (m : ℝ) ≤ ℓ := by exact_mod_cast h2
  rw [up, sub_nonneg, div_le_one hpos]
  push_cast
  nlinarith

theorem sqrt_mul_sqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

/-- `U U† |m⟩ = (1 - m(m-1)/(ℓ(ℓ+1))) |m⟩` for `|m| ≤ ℓ`. -/
theorem U_mul_Urev_single (hℓ : 0 < ℓ) {m : ℤ} (hm : InRange ℓ m) (a : ℂ) :
    (U ℓ * Urev ℓ) (Finsupp.single m a) = Finsupp.single m ((up ℓ (m - 1) : ℂ) * a) := by
  rw [Module.End.mul_apply, Urev_single ℓ hm]
  by_cases hm' : InRange ℓ (m - 1)
  · rw [U_single ℓ hm', sub_add_cancel, ← mul_assoc,
      sqrt_mul_sqrt_of_nonneg (up_pred_nonneg ℓ hm hℓ)]
  · have hbot : m = -(ℓ : ℤ) := by
      obtain ⟨h1, h2⟩ := hm
      simp only [InRange, not_and_or, not_le] at hm'
      omega
    subst hbot
    have h0 : up ℓ (-(ℓ : ℤ) - 1) = 0 := by
      have : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
      rw [up]
      push_cast
      field_simp
      ring
    simp [h0]

/-- `U† U |m⟩ = (1 - m(m+1)/(ℓ(ℓ+1))) |m⟩` for `|m| ≤ ℓ`. -/
theorem Urev_mul_U_single (hℓ : 0 < ℓ) {m : ℤ} (hm : InRange ℓ m) (a : ℂ) :
    (Urev ℓ * U ℓ) (Finsupp.single m a) = Finsupp.single m ((up ℓ m : ℂ) * a) := by
  rw [Module.End.mul_apply, U_single ℓ hm]
  by_cases hm' : InRange ℓ (m + 1)
  · rw [Urev_single ℓ hm', add_sub_cancel_right, ← mul_assoc,
      sqrt_mul_sqrt_of_nonneg (up_nonneg ℓ hm hℓ)]
  · have htop : m = ℓ := by
      obtain ⟨h1, h2⟩ := hm
      simp only [InRange, not_and_or, not_le] at hm'
      omega
    subst htop
    simp [up_self ℓ hℓ]

/-- **`[L₊, L₋] = 2 L_z`** on the spin-`ℓ` states: `[U, U†] |m⟩ = 2m/(ℓ(ℓ+1)) |m⟩` for
`|m| ≤ ℓ`. -/
theorem commutator_U_Urev_single (hℓ : 0 < ℓ) {m : ℤ} (hm : InRange ℓ m) (a : ℂ) :
    (U ℓ * Urev ℓ - Urev ℓ * U ℓ) (Finsupp.single m a) =
      Finsupp.single m (2 * m / ((ℓ : ℂ) * (ℓ + 1)) * a) := by
  rw [LinearMap.sub_apply, U_mul_Urev_single ℓ hℓ hm, Urev_mul_U_single ℓ hℓ hm,
    ← Finsupp.single_sub]
  congr 1
  have : (ℓ : ℂ) * (ℓ + 1) ≠ 0 := by
    have : (0 : ℝ) < ℓ * (ℓ + 1) := by positivity
    exact_mod_cast this.ne'
  simp only [up]
  push_cast
  field_simp
  ring

end SpinGauge

end LGT

end
