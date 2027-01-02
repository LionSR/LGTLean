/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Projections

/-!
# The gauge model with two fields as a sum of local terms

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. The Hamiltonian is `twoFieldMatrix G L a b J h = a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑
v, (1 - R_v) + h ∑ e, (1 - S_e)`. Here `P_e` averages over the group element on the link `e`, `Q_v`
projects onto trivial flux through the plaquette at `v`, `R_v` averages over the gauge
transformations at the vertex `v`, and `S_e` projects onto `g e = 1`. All of these are orthogonal
projections supported in balls of radius one.

Consequently the Hamiltonian is a sum of terms of range one, one for each link, of norm at most
`|a| + |b| + |J| + |h|` (`HasTerms`). This also holds for the direction `twoFieldMatrix G L a 0 0 h`
of the affine path `t ↦ twoFieldMatrix G L (t a) b J (t h)`, with the bound `|a| + |h|`. These are
the locality hypotheses of the spectral flow, with a bound that does not depend on `L`.

## Main definitions

* `LGT.AbelianFields.twoFieldMatrix`: the Hamiltonian.

## Main results

* `LGT.AbelianFields.twoFieldMatrix_hasTerms`: the decomposition into local terms.
* `LGT.AbelianFields.twoFieldMatrix_hermitian`, `LGT.AbelianFields.twoFieldMatrix_path`.
* `LGT.AbelianFields.twoFieldMatrix_mulVec`: the action on functions of the configurations.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- The Hamiltonian `a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑ v, (1 - R_v) + h ∑ e, (1 - S_e)` on
the configurations of the links, with the electric means `P_e`, the flatness tests `Q_v`, the
averages `R_v` over gauge transformations and the tests `S_e` for the identity on a link. -/
def twoFieldMatrix (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b J h : ℝ) : LinkMatrix G L :=
  a • (∑ e : TorusLink L L, (1 - electricMean G e)) +
    b • (∑ v : ZMod L × ZMod L, (1 - flatTest G v)) +
    J • (∑ v : ZMod L × ZMod L, (1 - starMean G v)) +
    h • (∑ e : TorusLink L L, (1 - unitTest G e))

variable (G L) in
/-- The Hamiltonian is a sum of self-adjoint terms of range one, one for each link, of norm at most
`|a| + |b| + |J| + |h|`. -/
theorem twoFieldMatrix_hasTerms (a b J h : ℝ) :
    HasTerms (linkNet G L) (linkGeometry L) (|a| + |b| + |J| + |h|)
      (twoFieldMatrix G L a b J h) := by
  have hf : Function.Injective (fun v : ZMod L × ZMod L ↦ (v, false)) :=
    fun _ _ he ↦ congrArg Prod.fst he
  have h1 := (HasTerms.of_projections (g := linkGeometry L) Function.injective_id
    (electricMean_projection G) (electricMean_mem G)).smul a
  have h2 := (HasTerms.of_projections (g := linkGeometry L) hf
    (flatTest_projection G) (flatTest_mem G)).smul b
  have h3 := (HasTerms.of_projections (g := linkGeometry L) hf
    (starMean_projection G) (starMean_mem G)).smul J
  have h4 := (HasTerms.of_projections (g := linkGeometry L) Function.injective_id
    (unitTest_projection G) (unitTest_mem G)).smul h
  have H := ((h1.add h2).add h3).add h4
  simp only [mul_one] at H
  exact H

variable (G L) in
/-- The Hamiltonian is Hermitian. -/
theorem twoFieldMatrix_hermitian (a b J h : ℝ) : (twoFieldMatrix G L a b J h).IsHermitian :=
  (twoFieldMatrix_hasTerms G L a b J h).selfAdjoint

variable (G L) in
/-- The path `t ↦ twoFieldMatrix G L (t a) b J (t h)` is affine with the direction
`twoFieldMatrix G L a 0 0 h`. -/
theorem twoFieldMatrix_path (a b J h t d : ℝ) :
    twoFieldMatrix G L ((t + d) * a) b J ((t + d) * h) =
      twoFieldMatrix G L (t * a) b J (t * h) + d • twoFieldMatrix G L a 0 0 h := by
  simp only [twoFieldMatrix, add_mul, add_smul, zero_smul, smul_add, mul_smul, smul_zero]
  abel

/-- The electric mean replaces `f g` by the average of `f` over the values of `g` at the link
`e`. -/
theorem electricMean_mulVec (e : TorusLink L L) (f : (TorusLink L L → G) → ℂ)
    (g : TorusLink L L → G) :
    (electricMean G e *ᵥ f) g = (Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x) := by
  rw [electricMean, meanTranslation_mulVec (fun _ ↦ Pi.mulSingle_inv _ _)]
  have h1 (x : G) : Pi.mulSingle e x * g = Function.update g e (x * g e) := by
    funext e'
    by_cases he : e' = e
    · subst e'
      simp
    · simp [he]
  simp only [h1]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight (g e)) fun x ↦ f (Function.update g e x))

/-- The star mean replaces `f g` by the average of `f` over the gauge transforms of `g` at the
vertex `v`. -/
theorem starMean_mulVec (v : ZMod L × ZMod L) (f : (TorusLink L L → G) → ℂ)
    (g : TorusLink L L → G) :
    (starMean G v *ᵥ f) g = (Fintype.card G : ℂ)⁻¹ *
      ∑ x, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g) := by
  rw [starMean, meanTranslation_mulVec (starShift_inv _)]
  simp only [AbelianPotts.gaugeAct_eq_mul _ g, starShift]

/-- The action of the Hamiltonian on a function `f` of the configurations, written out with the
averages and the tests. -/
theorem twoFieldMatrix_mulVec (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ)
    (g : TorusLink L L → G) :
    (twoFieldMatrix G L a b J h *ᵥ f) g =
      a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x)) +
        b * ∑ v, (f g - if flux (torusPlaquettes L L) g v = 1 then f g else 0) +
        J * ∑ v, (f g - (Fintype.card G : ℂ)⁻¹ *
          ∑ x, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) +
        h * ∑ e, (f g - if g e = 1 then f g else 0) := by
  simp only [twoFieldMatrix, Matrix.add_mulVec, ← Complex.coe_smul, Matrix.smul_mulVec,
    Matrix.sum_mulVec, Matrix.sub_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.sub_apply, electricMean_mulVec, starMean_mulVec, flatTest, unitTest,
    mulVec_diagonal, ite_mul, one_mul, zero_mul]

end LGT.AbelianFields

end
