/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.AbelianComparison
import LGTLean.Examples.Z2Square.FlowCoordinates

/-!
# Uniform estimates for the low states in a rectangle of fields

Consider the toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`,
`b, J > 0`, on the `L × L` torus. Let `HasToricCode L κ b J h C c g M` mean that there are four
orthonormal eigenstates with energies within `C e^{-cL}` and a gap `g` above them, and that the
span of any such four states satisfies the estimates `LGT.AbelianFields.HasDressedCode`: local
indistinguishability on squares of macroscopic size and bounds on the preparation by circuits,
with constants depending only on `g` and a bound `M` for the couplings.

Let `l` be the number for which the `ℤ₂` gauge theory has topological order if and only if
`κ < l b / 2`. For every `κ₀ < l b / 2` there are `h₀ > 0` and constants such that for all large
`L` the property holds for all real `κ, h` with `|κ| ≤ κ₀`, `|h| ≤ h₀`, and also at the exchanged
couplings `(h, J, b, κ)`. The point `κ = 0` is included, and `h₀` does not depend on `L`.

## Main definitions

* `LGT.Z2.HasToricCode`.

## Main results

* `LGT.Z2.exists_codeRectangle`: the property in the rectangle.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

variable (L) in
/-- On the `L × L` torus there are four orthonormal low states with energies within `C e^{-cL}`
and a gap `g`, and the span of every such family satisfies the estimates `HasDressedCode` with the
constants `g` and `M`. -/
def HasToricCode (κ b J h C c g M : ℝ) : Prop :=
  (∃ ψ, IsLowStates L κ b J h C c g ψ) ∧
    ∀ ψ, IsLowStates L κ b J h C c g ψ →
      HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M

/-- The property `HasToricCode` gives four low states whose span satisfies the uniform estimates
`HasUniformCodeBounds`. -/
theorem HasToricCode.states (H : HasToricCode L κ b J h C c g M) :
    ∃ ψ, IsLowStates L κ b J h C c g ψ ∧ HasUniformCodeBounds (linkCode ψ) g M := by
  obtain ⟨ψ, hψ⟩ := H.1
  exact ⟨ψ, hψ, (H.2 ψ hψ).toHasUniformCodeBounds⟩

private theorem code_of_windows {κ₀ h₀ : ℝ} (hC : 0 ≤ C) (hg : 0 < g)
    (hsmall : 8 * (C * Real.exp (-(c * L))) ≤ g)
    (hw : ∀ u v : ℝ, |u| ≤ κ₀ → |v| ≤ h₀ → ToricWindow L u b J v C c g)
    (hκ : |κ| ≤ κ₀) (hh : |h| ≤ h₀) (hM : 2 * (κ₀ + |b| + |J| + h₀) ≤ M) :
    HasToricCode L κ b J h C c g M := by
  refine ⟨(hw _ _ hκ hh).states, fun ψ hψ ↦ hψ.codeBounds hC hg hsmall (by linarith) ?_⟩
  intro t ht
  apply hw
  · rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hκ
  · rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hh

/-- **Uniform estimates below the critical value.** There is `l > 0`, for which the `ℤ₂` gauge
theory has topological order if and only if `κ < l b / 2`, such that for all `b, J > 0` and
`κ₀ < l b / 2` there are `h₀, C, c, g > 0` and `M ≥ 0` with the following property: for all large
`L`, `8 C e^{-cL} ≤ g`, and for all real `κ, h` with `|κ| ≤ κ₀` and `|h| ≤ h₀`, `HasToricCode` holds
at `(κ, b, J, h)` and at `(h, J, b, κ)`. -/
theorem exists_codeRectangle : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ C c g M : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧ 0 ≤ M ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
          ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ →
            HasToricCode L κ b J h C c g M ∧ HasToricCode L h J b κ C c g M := by
  let : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  obtain ⟨l, hl, hcrit⟩ := exists_abelian_topologicalOrder_iff
  obtain ⟨lam, _, hA⟩ := exists_twoFieldWindows ℤˣ
  refine ⟨l, hl, fun {κ b} hκ hb ↦ ?_, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  · have h1 := (hcrit hκ (β := -(b / 2)) (by linarith)).2
    rw [abs_neg, abs_of_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc] at h1
    exact h1
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hκ₀ (by positivity))
  obtain ⟨v, hv, hv'⟩ := exists_between hu'
  have hu0 := (le_max_right _ _).trans_lt hu
  have hv0 := hu0.trans hv
  have htop := (hcrit hv0 (β := -(b / 2)) (by linarith)).1
  rw [abs_neg, abs_of_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc] at htop
  have h1 := hA (2 * b) (by positivity)
  have hlt : 2 * u < lam * (2 * b) := by
    have h2 := (h1.1 (2 * v) (by positivity)).2
    have h3 : 2 * v ≤ lam * (2 * b) := le_of_not_gt (fun h ↦ h2 h (htop.2 hv'))
    linarith
  obtain ⟨z, C, c, g, hz, hC, hc, hg, L₀, h0⟩ :=
    h1.2 (2 * J) (2 * u) (by positivity) (by positivity) hlt
  let M := 2 * (u + |b| + |J| + z / 2)
  refine ⟨z / 2, C, c, g, M, by positivity, hC, hc, hg, by unfold M; positivity,
    L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨hsmall, hw⟩ := h0 L hL
  have hsep : C * Real.exp (-(c * L)) < g := by linarith
  have hκ' := (le_max_left _ _).trans_lt hu
  have hw' (κ h : ℝ) (hκ : |κ| ≤ κ₀) (hh : |h| ≤ z / 2) : ToricWindow L κ b J h C c g :=
    toricWindow_of_abs (hw (2 * |κ|) ⟨by positivity, by linarith⟩
      (2 * |h|) ⟨by positivity, by linarith⟩).1 hsep
  refine ⟨hsmall, fun κ h hκ hh ↦ ⟨code_of_windows hC.le hg hsmall hw' hκ hh ?_,
    code_of_windows hC.le hg hsmall (κ₀ := z / 2) (h₀ := κ₀)
      (fun x y hx hy ↦ (hw' y x hy hx).dual hsep) hh hκ ?_⟩⟩ <;>
    unfold M <;> linarith

end LGT.Z2

end
