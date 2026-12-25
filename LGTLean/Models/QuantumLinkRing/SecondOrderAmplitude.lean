/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.NoncompliantResonance

/-!
# A criterion for a violation of the gauge symmetry at times of order `V`

Consider the faulty quantum link model `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` of
`LGTLean.Models.QuantumLinkRing.Defs` on a ring with `L` sites. Let `W = H₁ 𝒮(H₁)` be the operator of
second order, without the factor `λ² / V`. Let `φ` and `χ` be eigenvectors of `H₀` with one
eigenvalue `e` and of the protection with the eigenvalue zero, with `|⟨φ, W χ⟩| = w > 0`. If the
initial state is `ψ = χ + (H₀ - e) y` for some `y`, so that `χ` is its component of the energy `e`,
then the amplitude `⟨φ, e^{-itH} ψ⟩` is at least `s w / 16` for the times between `s V / (2 λ²)` and
`s V / λ²`, where `s > 0` depends on `φ` and `χ` only
(`LGT.QuantumLinkRing.exists_le_norm_amplitude_of_component`). If `φ` lies in another gauge sector,
this is a violation of the gauge symmetry.

## Main results

* `LGT.QuantumLinkRing.exists_le_norm_amplitude_of_component`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLinkRing

/-- The operator of second order on a ring with `L` sites, divided by `λ²`. -/
def secondOrderOn (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ :=
  errorTerm L * levelPrimitive (fun b ↦ -(totalCharge b : ℝ)) (errorTerm L)

/-- **The criterion for a transition at times of order `V`.** -/
theorem exists_le_norm_amplitude_of_component {L : ℕ} [NeZero L] {φ χ : Config L → ℂ} {w : ℝ}
    (hw : 0 < w) (hW : ‖star φ ⬝ᵥ secondOrderOn L *ᵥ χ‖ = w) (horth : star φ ⬝ᵥ χ = 0)
    (hφN : protection L *ᵥ φ = 0) (hχN : protection L *ᵥ χ = 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ J a μ g lam : ℝ, lam ≠ 0 → ∀ e : ℝ,
      hamiltonian L J a μ g *ᵥ φ = (e : ℂ) • φ → hamiltonian L J a μ g *ᵥ χ = (e : ℂ) • χ →
      ∀ y : Config L → ℂ, ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
        ∀ t ∈ Set.Icc (s * V / lam ^ 2 / 2) (s * V / lam ^ 2),
          s * w / 16 ≤ ‖star φ ⬝ᵥ exp ((-t) • (Complex.I • faultyHamiltonian L J a μ g lam V)) *ᵥ
            (χ + (hamiltonian L J a μ g *ᵥ y - (e : ℂ) • y))‖ := by
  set K := ‖toLp 2 (secondOrderOn L *ᵥ φ)‖ * ‖toLp 2 (secondOrderOn L *ᵥ χ)‖ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨w / (2 * (K + 1)), by positivity, fun J a μ g lam hlam e hφ hχ y ↦ ?_⟩
  set s := w / (2 * (K + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsK : s * K ≤ w / 2 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hl2 : 0 < lam ^ 2 := by positivity
  have hE : ((lam : ℂ) • errorTerm L).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_errorTerm L).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hE0 : levelPart (fun b ↦ -(totalCharge b : ℝ)) ((lam : ℂ) • errorTerm L) = 0 := by
    rw [levelPart_smul, levelPart_errorTerm, smul_zero]
  have hcomm := commute_protection_hamiltonian (L := L) J a μ g
  rw [protection_eq] at hcomm hφN hχN
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_norm_transition (ν := 0) (isHermitian_hamiltonian J a μ g)
    hcomm hE hE0 hχ hφ (by simpa using hχN) (by simpa using hφN) horth
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_transition_le (isHermitian_hamiltonian J a μ g) hcomm hE hE0
    hφ y
  have hW' : ((lam : ℂ) • errorTerm L) * levelPrimitive (fun b ↦ -(totalCharge b : ℝ))
      ((lam : ℂ) • errorTerm L) = ((lam ^ 2 : ℝ) : ℂ) • secondOrderOn L := by
    rw [levelPrimitive_smul, smul_mul_smul_comm, secondOrderOn]
    push_cast
    rw [pow_two]
  rw [hW'] at h1
  simp only [smul_mulVec, dotProduct_smul, toLp_smul, norm_smul, hW, Complex.norm_real,
    Real.norm_of_nonneg hl2.le] at h1
  refine ⟨max 1 (16 * (C₁ + C₂) * (1 + s / lam ^ 2) / (s * w)), le_max_left _ _,
    fun V hV t ht ↦ ?_⟩
  have hV1 : 1 ≤ V := (le_max_left _ _).trans hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have h3 := h1 V hV1 t
  have h4 := h2 V hV1 t
  have h5 : hamiltonian L J a μ g + (lam : ℂ) • errorTerm L +
      V • diagonalReal (fun b : Config L ↦ -(totalCharge b : ℝ)) =
        faultyHamiltonian L J a μ g lam V := by
    rw [faultyHamiltonian, protection_eq]
  rw [h5, abs_of_nonneg ht0] at h3 h4
  set x := t / V * lam ^ 2 with hx
  have hx1 : s / 2 ≤ x := by
    have h := ht.1
    rw [hx, div_mul_eq_mul_div, le_div_iff₀ hV0]
    rw [div_div, div_le_iff₀ (by positivity)] at h
    linarith
  have hx2 : x ≤ s := by
    have h := ht.2
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ hV0]
    rwa [le_div_iff₀ hl2] at h
  have h6 : (C₁ + C₂) * (1 / V + t / V ^ 2) ≤ s * w / 16 := by
    have e1 : 1 / V + t / V ^ 2 = (1 + x / lam ^ 2) / V := by
      rw [hx]
      field_simp
    have e2 : 16 * (C₁ + C₂) * (1 + s / lam ^ 2) / (s * w) ≤ V := (le_max_right _ _).trans hV
    rw [div_le_iff₀ (by positivity)] at e2
    rw [e1, mul_div_assoc', div_le_iff₀ hV0]
    have e3 : (C₁ + C₂) * (1 + x / lam ^ 2) ≤ (C₁ + C₂) * (1 + s / lam ^ 2) := by gcongr
    linarith
  have h7 : (t / V) ^ 2 * (lam ^ 2 * ‖toLp 2 (secondOrderOn L *ᵥ φ)‖ *
      (lam ^ 2 * ‖toLp 2 (secondOrderOn L *ᵥ χ)‖)) = x * (x * K) := by
    rw [hx, hK]
    ring
  have h7' : t / V * (lam ^ 2 * w) = x * w := by rw [hx]; ring
  rw [h7, h7'] at h3
  have h8 : x * (x * K) ≤ x * (w / 2) := by
    have : x * K ≤ s * K := by gcongr
    exact mul_le_mul_of_nonneg_left (this.trans hsK) (by linarith)
  have h9 : s / 2 * w ≤ x * w := by gcongr
  rw [mulVec_add, dotProduct_add]
  set u := star φ ⬝ᵥ exp ((-t) • (Complex.I • faultyHamiltonian L J a μ g lam V)) *ᵥ χ
  set v := star φ ⬝ᵥ exp ((-t) • (Complex.I • faultyHamiltonian L J a μ g lam V)) *ᵥ
    (hamiltonian L J a μ g *ᵥ y - (e : ℂ) • y)
  have h10 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
    have h := norm_sub_le (u + v) v
    rwa [add_sub_cancel_right] at h
  have h11 : (C₁ + C₂) * (1 / V + t / V ^ 2) =
      C₁ * (1 / V + t / V ^ 2) + C₂ * (1 / V + t / V ^ 2) := by ring
  have h12 : 0 < s * w := by positivity
  linarith

end QuantumLinkRing

end LGT

end
