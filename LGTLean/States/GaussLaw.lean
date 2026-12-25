/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Gauss law of a matrix product state of matter and gauge field

A matrix product state of matter and gauge field alternates gauge-field tensors `B` on the even
sites and matter tensors `A` on the odd sites. A gauge transformation at the matter site `2K + 1`
acts by `𝓡(g)` on the site `2K`, by `𝓒(g)` on the site `2K + 1` and by `𝓛(g)` on the site
`2K + 2`. When the three tensors carry these physical actions into virtual ones that cancel in
pairs,

* `𝓡(g) · B = B V(g)`, `𝓒(g) · A = V(g)⁻¹ A W(g)`, `𝓛(g) · B = W(g)⁻¹ B`,

the state is invariant, because the product `B A B` of three consecutive matrices is. This file
proves this for every coefficient `tr(P B^a A^i B^b Q)` of the state, where `P` and `Q` stand
for the products of the matrices at the other sites; it holds for every chain length and
boundary condition.

Differentiating gives the Lie-algebra form: when the generators satisfy the virtual Gauss law

* `R_a · B = B τ`, `Q_a · A = -τ A + A τ'`, `L_a · B = -τ' B`,

the lattice Gauss law `(R_a^{[2K]} + Q_a^{[2K+1]} + L_a^{[2K+2]}) ψ = 0` holds. This file proves
the algebraic statement directly, without differentiation.

Source: Kull, Molnar, Zohar and Cirac, arXiv:1708.00362, Definition 4 (`def:BABSymm`) and the
`SU(2)` example at lines 2590–2693 (the virtual Gauss law and `eq:GaussLaw2`).

## Main results

* `LGT.MPS.trace_triple_invariant` — invariance under a gauge transformation at one matter site.
* `LGT.MPS.trace_triple_gaussLaw` — the lattice Gauss law from the virtual one.
-/

open Matrix

namespace LGT

namespace MPS

variable {a i b e k₀ k₁ k₂ k₃ : Type*} [Fintype a] [Fintype i] [Fintype b] [Fintype e]
  [Fintype k₀] [Fintype k₁] [Fintype k₂] [Fintype k₃] [DecidableEq k₁] [DecidableEq k₂]
  (X : a → Matrix k₀ k₁ ℂ) (Y : i → Matrix k₁ k₂ ℂ) (Z : b → Matrix k₂ k₃ ℂ)
  (R : Matrix a a ℂ) (C : Matrix i i ℂ) (L : Matrix b b ℂ)
  (P : Matrix e k₀ ℂ) (Q : Matrix k₃ e ℂ)

omit [DecidableEq k₁] [DecidableEq k₂] in
theorem trace_sum_triple (p : a) (q : i) (r : b) :
    (P * (∑ p', R p p' • X p') * (∑ q', C q q' • Y q') * (∑ r', L r r' • Z r') * Q).trace =
      ∑ r', ∑ q', ∑ p', L r r' * C q q' * R p p' * (P * X p' * Y q' * Z r' * Q).trace := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **A gauge transformation at one matter site fixes the state.** If `𝓡 · X = X V`,
`𝓒 · Y = V⁻¹ Y W` and `𝓛 · Z = W⁻¹ Z`, then `𝓡 ⊗ 𝓒 ⊗ 𝓛` fixes every coefficient
`tr(P X^p Y^q Z^r Q)`. Source: arXiv:1708.00362, lines 2673–2676. -/
theorem trace_triple_invariant {V Vinv : Matrix k₁ k₁ ℂ} {W Winv : Matrix k₂ k₂ ℂ}
    (hV : V * Vinv = 1) (hW : W * Winv = 1)
    (hX : ∀ p, ∑ p', R p p' • X p' = X p * V)
    (hY : ∀ q, ∑ q', C q q' • Y q' = Vinv * Y q * W)
    (hZ : ∀ r, ∑ r', L r r' • Z r' = Winv * Z r) (p : a) (q : i) (r : b) :
    ∑ r', ∑ q', ∑ p', L r r' * C q q' * R p p' * (P * X p' * Y q' * Z r' * Q).trace =
      (P * X p * Y q * Z r * Q).trace := by
  rw [← trace_sum_triple, hX, hY, hZ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vinv, hV, Matrix.one_mul, ← Matrix.mul_assoc W Winv, hW,
    Matrix.one_mul]

omit [DecidableEq k₁] [DecidableEq k₂] in
/-- **The lattice Gauss law from the virtual one.** If `R · X = X τ`, `Q · Y = -τ Y + Y τ'` and
`L · Z = -τ' Z`, then `(R^{[2K]} + Q^{[2K+1]} + L^{[2K+2]}) ψ = 0` on every coefficient
`tr(P X^p Y^q Z^r Q)`. Source: arXiv:1708.00362, `eq:GaussLaw2`, line 2678. -/
theorem trace_triple_gaussLaw (Rg : Matrix a a ℂ) (Qg : Matrix i i ℂ) (Lg : Matrix b b ℂ)
    {τ : Matrix k₁ k₁ ℂ} {τ' : Matrix k₂ k₂ ℂ}
    (hX : ∀ p, ∑ p', Rg p p' • X p' = X p * τ)
    (hY : ∀ q, ∑ q', Qg q q' • Y q' = -(τ * Y q) + Y q * τ')
    (hZ : ∀ r, ∑ r', Lg r r' • Z r' = -(τ' * Z r)) (p : a) (q : i) (r : b) :
    (∑ p', Rg p p' * (P * X p' * Y q * Z r * Q).trace) +
      (∑ q', Qg q q' * (P * X p * Y q' * Z r * Q).trace) +
      (∑ r', Lg r r' * (P * X p * Y q * Z r' * Q).trace) = 0 := by
  have h1 : ∑ p', Rg p p' * (P * X p' * Y q * Z r * Q).trace =
      (P * (∑ p', Rg p p' • X p') * Y q * Z r * Q).trace := by
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  have h2 : ∑ q', Qg q q' * (P * X p * Y q' * Z r * Q).trace =
      (P * X p * (∑ q', Qg q q' • Y q') * Z r * Q).trace := by
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  have h3 : ∑ r', Lg r r' * (P * X p * Y q * Z r' * Q).trace =
      (P * X p * Y q * (∑ r', Lg r r' • Z r') * Q).trace := by
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [h1, h2, h3, hX, hY, hZ, ← Matrix.trace_add, ← Matrix.trace_add]
  convert Matrix.trace_zero e ℂ using 2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

end MPS

end LGT
