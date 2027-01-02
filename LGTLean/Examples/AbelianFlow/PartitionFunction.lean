/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.EnergyTrace

/-!
# The partition function at zero field in closed form

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Let `Q_v` project onto trivial flux through the plaquette at `v`, let `R_v` average over
the gauge transformations at `v`, and let `weighted G b J = ∑ v, b v (1 - Q_v) + ∑ v, J v (1 - R_v)`
with real weights. For every complex `t`

    tr exp (t · weighted G b J) = Z_b(t) Z_J(t),
    Z_b(t) = ∏ v, (1 + (q - 1) e^{t b v}) + (q - 1) ∏ v, (1 - e^{t b v}),    q = |G|.

The second product accounts for the constraint that the product of all fluxes, or of all charges, is
trivial. For constant weights the products are powers with the exponent `L ^ 2`. The choice `t = -β`
gives the thermal partition function on the space without gauge constraint.

## Main definitions

* `LGT.AbelianFields.FourierTree.factor`, `LGT.AbelianFields.FourierTree.uniformFactor`: the factors
  `Z_b(t)`.

## Main results

* `LGT.AbelianFields.FourierTree.trace_exp_weighted`,
  `LGT.AbelianFields.FourierTree.trace_exp_zeroField`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

/-- The function `∏ i, (1 + (q - 1) e^{t b i}) + (q - 1) ∏ i, (1 - e^{t b i})`. -/
def factor {I : Type} [Fintype I] (q : ℕ) (b : I → ℝ) (t : ℂ) : ℂ :=
  (∏ i, (1 + (q - 1) * Complex.exp (t * b i))) +
    (q - 1) * ∏ i, (1 - Complex.exp (t * b i))

private theorem prod_expand {I : Type} [Fintype I] (c : ℂ) (b : I → ℝ) (t : ℂ) :
    (∏ i, (1 + c * Complex.exp (t * b i))) =
      ∑ S : Finset I, c ^ S.card * Complex.exp (t * (∑ i ∈ S, b i : ℝ)) := by
  classical
  rw [show (∏ i, (1 + c * Complex.exp (t * b i))) =
      ∏ i, (c * Complex.exp (t * b i) + 1) from prod_congr rfl fun _ _ ↦ add_comm _ _]
  rw [Fintype.prod_add (fun i ↦ c * Complex.exp (t * b i)) (fun _ ↦ 1)]
  simp only [prod_const_one, mul_one, prod_mul_distrib, prod_const, Complex.ofReal_sum,
    Finset.mul_sum, Complex.exp_sum]

/-- The factor is the sum over all subsets `S` of `patternCount q |S| · exp (t ∑ i ∈ S, b i)`. -/
theorem factor_eq {I : Type} [Fintype I] (q : ℕ) (b : I → ℝ) (t : ℂ) :
    factor q b t = ∑ S : Finset I, patternCount q S.card *
      Complex.exp (t * (∑ i ∈ S, b i : ℝ)) := by
  have h := prod_expand (-1) b t
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  rw [factor, prod_expand, h, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [patternCount, add_mul, mul_assoc]

/-- **The partition function for arbitrary weights.** For real weights `b`, `J` and complex `t`,
`tr exp (t · weighted G b J) = factor |G| b t · factor |G| J t`. -/
theorem trace_exp_weighted (b J : 𝒱 → ℝ) (t : ℂ) :
    (NormedSpace.exp (t • weighted G b J)).trace =
      factor (Fintype.card G) b t * factor (Fintype.card G) J t := by
  rw [trace_weighted, sum_support b J (fun e ↦ Complex.exp (t * e)), factor_eq, factor_eq,
    Finset.sum_mul]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- The function `(1 + (q - 1) e^{t b}) ^ n + (q - 1) (1 - e^{t b}) ^ n`, the factor for `n` equal
weights. -/
def uniformFactor (q n : ℕ) (b : ℝ) (t : ℂ) : ℂ :=
  (1 + (q - 1) * Complex.exp (t * b)) ^ n +
    (q - 1) * (1 - Complex.exp (t * b)) ^ n

/-- For constant weights on the vertices of the `L × L` torus the factor is
`uniformFactor q (L ^ 2) b t`. -/
theorem factor_const (q : ℕ) (b : ℝ) (t : ℂ) :
    factor q (fun _ : 𝒱 ↦ b) t = uniformFactor q (L ^ 2) b t := by
  simp only [factor, uniformFactor, prod_const, card_univ, Fintype.card_prod, ZMod.card,
    pow_two]

/-- **The partition function at zero fields.** For real `b`, `J` and complex `t`, the trace of
`exp (t · twoFieldMatrix G L 0 b J 0)` is
`uniformFactor |G| (L ^ 2) b t · uniformFactor |G| (L ^ 2) J t`. -/
theorem trace_exp_zeroField (b J : ℝ) (t : ℂ) :
    (NormedSpace.exp (t • twoFieldMatrix G L 0 b J 0)).trace =
      uniformFactor (Fintype.card G) (L ^ 2) b t * uniformFactor (Fintype.card G) (L ^ 2) J t := by
  rw [← weighted_const, trace_exp_weighted, factor_const, factor_const]

end LGT.AbelianFields.FourierTree

end
