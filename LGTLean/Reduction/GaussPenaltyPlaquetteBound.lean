/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GaussPenaltyPlaquettes

/-!
# The effective Hamiltonian of the exchange at the corners and of the link terms

For the perturbation `V = Ω Σ_p Σ_i ½ (L₊ L₋' + L₋ L₊') + Σ_e (A_e + B_e)` of
`LGTLean.Reduction.GaussPenaltyPlaquettes`, this file supplies what the spectral theorem
`LGT.GaussPenaltyBound.abs_eigenvalues_penalty_add_sub_le` asks for: `V` is symmetric when `L₊`
and `L₋`, and `A_e` and `B_e`, are adjoint, and

`‖V‖ ≤ |Ω| Σ_p Σ_i a_{p,i} a_{p,i+1} + 2 Σ_e b_e` if `‖L_±e‖ ≤ a_e` and `‖A_e‖, ‖B_e‖ ≤ b_e`.

The effective Hamiltonian is

`T = D - Ω²/(2λ) Σ_p (L₊L₋L₊L₋ + h.c.)_p - Ω²/(8λ) Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i}
  - 1/(2λ) Σ_e (A_e B_e + B_e A_e)`.

Source: Zohar, Cirac and Reznik, arXiv:1204.6574, lines 176–202, and arXiv:1208.4299, lines
125–145.

## Main results

* `LGT.PenaltyLinks.isSymmetric_sum_terms`, `LGT.PenaltyLinks.norm_sum_terms_le`.
* `LGT.PenaltyLinks.coe_effectiveWith_terms_apply` — **the effective Hamiltonian**.
-/

namespace LGT

namespace PenaltyLinks

open GaussPenalty GaussPenaltyBound

open scoped InnerProductSpace

variable {V E S M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {up down : E → Module.End ℂ M} {link : S → Fin 4 → E} [Fintype E] [Fintype S]

/-- **The perturbation is symmetric** when the raising and lowering operators, and the two terms
of every link, are adjoint, for a real strength of the exchange. -/
theorem isSymmetric_sum_terms (hL : IsLadder up down) (hlink : ∀ p, Function.Injective (link p))
    (hadj : ∀ e x y, ⟪up e x, y⟫_ℂ = ⟪x, down e y⟫_ℂ) (Ω : ℝ) {A B : E → Module.End ℂ M}
    (hAB : ∀ e x y, ⟪A e x, y⟫_ℂ = ⟪x, B e y⟫_ℂ) :
    (∑ k, terms up down link (Ω : ℂ) A B k).IsSymmetric := by
  have hadj' : ∀ e x y, ⟪down e x, y⟫_ℂ = ⟪x, up e y⟫_ℂ := fun e x y ↦ by
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  have hBA : ∀ e x y, ⟪B e x, y⟫_ℂ = ⟪x, A e y⟫_ℂ := fun e x y ↦ by
    rw [← inner_conj_symm, ← hAB, inner_conj_symm]
  rw [sum_terms]
  intro x y
  have h1 : ∀ p i, ⟪(up (link p i) * down (link p (i + 1)) +
      down (link p i) * up (link p (i + 1))) x, y⟫_ℂ =
      ⟪x, (up (link p i) * down (link p (i + 1)) +
        down (link p i) * up (link p (i + 1))) y⟫_ℂ := fun p i ↦ by
    have hne : link p (i + 1) ≠ link p i := (hlink p).ne (by simp)
    simp only [LinearMap.add_apply, Module.End.mul_apply, inner_add_left, inner_add_right, hadj,
      hadj']
    rw [← Module.End.mul_apply (up (link p (i + 1))),
      ← Module.End.mul_apply (down (link p (i + 1))),
      (hL.up_down hne).eq, ← (hL.up_down hne.symm).eq, add_comm]
    rfl
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, exchange,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    Complex.conj_ofReal, map_div₀, map_one, map_ofNat, hAB, hBA]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := h1 p i
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right] at h2
    rw [h2]
  · exact Finset.sum_congr rfl fun e _ ↦ add_comm _ _

/-- **The norm of the perturbation**: `|Ω| Σ_p Σ_i a_{p,i} a_{p,i+1} + 2 Σ_e b_e`. -/
theorem norm_sum_terms_le {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e) (hup : ∀ e x, ‖up e x‖ ≤ a e * ‖x‖)
    (hdown : ∀ e x, ‖down e x‖ ≤ a e * ‖x‖) (Ω : ℝ) {A B : E → Module.End ℂ M}
    (hA : ∀ e x, ‖A e x‖ ≤ b e * ‖x‖) (hB : ∀ e x, ‖B e x‖ ≤ b e * ‖x‖) (x : M) :
    ‖(∑ k, terms up down link (Ω : ℂ) A B k) x‖ ≤
      (|Ω| * ∑ p, ∑ i, a (link p i) * a (link p (i + 1)) + 2 * ∑ e, b e) * ‖x‖ := by
  have hmul : ∀ {P Q : Module.End ℂ M} {r s : ℝ}, 0 ≤ r → (∀ y, ‖P y‖ ≤ r * ‖y‖) →
      (∀ y, ‖Q y‖ ≤ s * ‖y‖) → ‖P (Q x)‖ ≤ r * s * ‖x‖ := fun hr hP hQ ↦
    (hP _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQ x) hr)
  have h1 : ‖exchange up down link x‖ ≤
      (∑ p, ∑ i, a (link p i) * a (link p (i + 1))) * ‖x‖ := by
    simp only [exchange, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.mul_apply, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun p _ ↦ norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul]
    have h2 := norm_add_le (up (link p i) (down (link p (i + 1)) x))
      (down (link p i) (up (link p (i + 1)) x))
    have h3 := hmul (ha (link p i)) (hup (link p i)) (hdown (link p (i + 1)))
    have h4 := hmul (ha (link p i)) (hdown (link p i)) (hup (link p (i + 1)))
    have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h5]
    linarith
  have h2 : ‖(∑ e, (A e + B e)) x‖ ≤ 2 * (∑ e, b e) * ‖x‖ := by
    simp only [LinearMap.sum_apply, LinearMap.add_apply, Finset.mul_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun e _ ↦ (norm_add_le _ _).trans ?_
    linarith [hA e x, hB e x]
  rw [sum_terms, LinearMap.add_apply, LinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul, mul_assoc |Ω|]
  gcongr

variable [DecidableEq V] [Finite V] {Λ : Lattice V E} {vert : S → Fin 4 → V}
  {G : V → Module.End ℂ M}

/-- **The effective Hamiltonian of second order** of the exchange at the corners and of the link
terms, with a diagonal term `D`:
`T = D - Ω²/(2λ) Σ_p (L₊L₋L₊L₋ + h.c.)_p - Ω²/(8λ) Σ_p Σ_i (L₊L₋ ⊗ L₋L₊ + L₋L₊ ⊗ L₊L₋)_{p,i}
- 1/(2λ) Σ_e (A_e B_e + B_e A_e)`. Source: arXiv:1204.6574, lines 180–200; the coefficients
printed there are twice those of the exchange `Ω Σ (L_x L_x' + L_y L_y')`, see
`LGTLean.Examples.PenaltySpinSpectrum`. -/
theorem coe_effectiveWith_terms_apply [(gaugeInvariant G).HasOrthogonalProjection]
    (h : IsPlaquettes Λ link vert) (hinj : Function.Injective (ends Λ))
    (hG : ∀ n, (G n).IsSymmetric) (hL : IsLadder up down)
    (hup : ∀ e, Shifts G (up e) (ends Λ e)) (hdown : ∀ e, Shifts G (down e) (-ends Λ e)) (Ω : ℂ)
    {A B : E → Module.End ℂ M} (hA : ∀ e, Shifts G (A e) (ends Λ e))
    (hB : ∀ e, Shifts G (B e) (-ends Λ e)) (D : Module.End ℂ M) (hDG : ∀ n, Commute (G n) D)
    (l : ℝ) (φ : gaugeInvariant G) :
    (effectiveWith D hDG (∑ k, terms up down link Ω A B k) l 2 φ : M) =
      D φ - (Ω ^ 2 / (2 * l)) • ∑ p, plaquette up down link p φ -
        (Ω ^ 2 / (8 * l)) • ∑ p, ∑ i, cornerDiagonal up down link p i φ -
        (1 / (2 * l) : ℂ) • ∑ e, (A e * B e + B e * A e) φ := by
  have hφ : (gaugeInvariant G).starProjection (φ : M) = φ :=
    Submodule.starProjection_eq_self_iff.mpr φ.2
  rw [coe_effectiveWith_apply, Feshbach.effective_apply, hφ, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, map_smul,
    starProjection_sq_apply h hinj hG hL hup hdown Ω hA hB φ.2]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_add, smul_smul]
  have h1 : ((l * 2 : ℝ) : ℂ)⁻¹ * Ω ^ 2 = Ω ^ 2 / (2 * l) := by
    push_cast
    ring
  have h2 : ((l * 2 : ℝ) : ℂ)⁻¹ * (Ω ^ 2 / 4) = Ω ^ 2 / (8 * l) := by
    push_cast
    ring
  have h3 : ((l * 2 : ℝ) : ℂ)⁻¹ = 1 / (2 * l) := by
    push_cast
    ring
  rw [h1, h2, h3]
  module

end PenaltyLinks

end LGT
