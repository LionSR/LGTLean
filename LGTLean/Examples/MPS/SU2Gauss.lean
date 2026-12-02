/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MPS.ClebschGordan
import LGTLean.States.GaussLaw

/-!
# Example: a gauge-invariant matrix product state with the `SU(2)` Gauss law

The source builds an `SU(2)` gauge-invariant matrix product state from

* the matter tensor `A^{J,M} = Σ_{m,n} α_J ⟨J, M | r̄, m; l, n⟩ |m⟩⟨n|`, which carries the charge
  generators `Q_a = ⊕_J τ^J_a` into the virtual Gauss law
  `Σ_{M'} (τ^J_a)_{M M'} A^{J,M'} = -τ^r_a A^{J,M} + A^{J,M} τ^l_a`;
* the gauge-field tensor `B^{m,n} = |m⟩⟨n|`, with right generators `R_a = 1 ⊗ τ^r_a` and left
  generators `L_a = -(τ^l_a)ᵀ ⊗ 1` (the generators of `D̄^l ⊗ 1`),

and concludes the lattice Gauss law `(R_a^{[2K]} + Q_a^{[2K+1]} + L_a^{[2K+2]}) ψ_{AB} = 0`.

The argument uses neither the `su(2)` relations nor the specific Clebsch–Gordan coefficients:
this file proves it for arbitrary matrices `τ^r`, `τ^l` and an arbitrary invertible coupling
matrix `C`, with `Q = C (-(τ^r)ᵀ ⊗ 1 + 1 ⊗ τ^l) C⁻¹`, which is `⊕_J τ^J` when `C` is the
Clebsch–Gordan matrix. The weights `α_J` are absorbed into `C`, which stays invertible when they
are nonzero.

Source: Kull, Molnar, Zohar and Cirac, arXiv:1708.00362, the example "An `SU(2)` gauge invariant
MPV", lines 2590–2693: `eq:A_SUN_ex`, the virtual Gauss law, the generators `R_a`, `L_a`, and
`eq:GaussLaw2`.

## Main results

* `LGT.SU2Gauss.virtualGaussLaw_A`, `LGT.SU2Gauss.virtualGaussLaw_B_right`,
  `LGT.SU2Gauss.virtualGaussLaw_B_left` — the virtual Gauss laws of the two tensors.
* `LGT.SU2Gauss.gaussLaw` — the lattice Gauss law, `eq:GaussLaw2`.
-/

open Matrix Kronecker LGT.ClebschGordan

namespace LGT

namespace SU2Gauss

variable {r l ι : Type*} [Fintype r] [Fintype l] [Fintype ι] [DecidableEq r] [DecidableEq l]
  (τr : Matrix r r ℂ) (τl : Matrix l l ℂ) (C : Matrix ι (r × l) ℂ) (Cinv : Matrix (r × l) ι ℂ)

omit [Fintype ι] in
theorem tensor_add (M N : Matrix ι (r × l) ℂ) (α : ι) :
    tensor (M + N) α = tensor M α + tensor N α := by
  simp [tensor, add_smul, Finset.sum_add_distrib]

theorem tensor_one (p : r × l) :
    tensor (1 : Matrix (r × l) (r × l) ℂ) p = single p.1 p.2 1 := by
  simp only [tensor, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- The gauge-field tensor `B^{m,n} = |m⟩⟨n|`, between a left bond of the representation `l` and
a right bond of the representation `r`. -/
def B (p : l × r) : Matrix l r ℂ :=
  single p.1 p.2 1

/-- The charge generator on the matter site: `C (-(τ^r)ᵀ ⊗ 1 + 1 ⊗ τ^l) C⁻¹`. -/
def chargeGen : Matrix ι ι ℂ :=
  C * ((-τr)ᵀ ⊗ₖ (1 : Matrix l l ℂ) + (1 : Matrix r r ℂ)ᵀ ⊗ₖ τl) * Cinv

/-- The right generator on a gauge-field site, `R_a = 1 ⊗ τ^r_a`. -/
def rightGen : Matrix (l × r) (l × r) ℂ :=
  (1 : Matrix l l ℂ)ᵀ ⊗ₖ τr

/-- The left generator on a gauge-field site, `L_a = -(τ^l_a)ᵀ ⊗ 1`. -/
def leftGen : Matrix (l × r) (l × r) ℂ :=
  (-τl)ᵀ ⊗ₖ (1 : Matrix r r ℂ)

/-- **The virtual Gauss law of the matter tensor**:
`Σ_β Q_{αβ} A^β = -τ^r A^α + A^α τ^l`. Source: arXiv:1708.00362, lines 2638–2645. -/
theorem virtualGaussLaw_A (hC : Cinv * C = 1) (α : ι) :
    ∑ β, chargeGen τr τl C Cinv α β • tensor C β = -(τr * tensor C α) + tensor C α * τl := by
  rw [sum_smul_tensor, chargeGen, Matrix.mul_assoc, Matrix.mul_assoc, hC, Matrix.mul_one,
    ← sum_smul_tensor]
  simp only [tensor_add, tensor_kronecker, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul,
    smul_add, Finset.sum_add_distrib, smul_neg, Finset.sum_neg_distrib]
  simp only [tensor, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The virtual Gauss law of the gauge field, right**: `Σ R_{pp'} B^{p'} = B^p τ^r`. -/
theorem virtualGaussLaw_B_right (p : l × r) :
    ∑ p', rightGen τr p p' • B p' = B p * τr := by
  have h := sum_smul_tensor (rightGen τr) (1 : Matrix (l × r) (l × r) ℂ) p
  simp only [tensor_one, Matrix.mul_one, rightGen, tensor_kronecker, Matrix.one_mul] at h
  exact h

/-- **The virtual Gauss law of the gauge field, left**: `Σ L_{pp'} B^{p'} = -τ^l B^p`. -/
theorem virtualGaussLaw_B_left (p : l × r) :
    ∑ p', leftGen τl p p' • B p' = -(τl * B p) := by
  have h := sum_smul_tensor (leftGen τl) (1 : Matrix (l × r) (l × r) ℂ) p
  simp only [tensor_one, Matrix.mul_one, leftGen, tensor_kronecker, Matrix.neg_mul] at h
  exact h

/-- **The lattice Gauss law**, `eq:GaussLaw2`: for every coefficient `tr(P B^p A^α B^q Q)` of the
state, `(R^{[2K]} + Q^{[2K+1]} + L^{[2K+2]}) ψ_{AB} = 0`. Source: arXiv:1708.00362,
lines 2671–2677. -/
theorem gaussLaw {e : Type*} [Fintype e] (hC : Cinv * C = 1) (P : Matrix e l ℂ)
    (Q : Matrix r e ℂ) (p : l × r) (α : ι) (q : l × r) :
    (∑ p', rightGen τr p p' * (P * B p' * tensor C α * B q * Q).trace) +
      (∑ β, chargeGen τr τl C Cinv α β * (P * B p * tensor C β * B q * Q).trace) +
      (∑ q', leftGen τl q q' * (P * B p * tensor C α * B q' * Q).trace) = 0 :=
  MPS.trace_triple_gaussLaw B (tensor C) B P Q _ _ _ (virtualGaussLaw_B_right τr)
    (virtualGaussLaw_A τr τl C Cinv hC) (virtualGaussLaw_B_left τl) p α q

end SU2Gauss

end LGT
