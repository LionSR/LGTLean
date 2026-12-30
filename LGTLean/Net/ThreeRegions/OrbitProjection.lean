/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.ConfigurationMap

/-!
# The invariant projection of a permutation action

The averaging convention evaluates a vector on the forward orbit.
The reverse order in multiplication of permutation matrices disappears
after the sum over the group.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {G T : Type*} [Group G] [Fintype G] [Fintype T] [DecidableEq T]

/-- Average the permutation matrices of the action. -/
def orbitPin (u : G →* Equiv.Perm T) : Matrix T T ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, (u g).permMatrix ℂ

theorem orbitPin_apply (u : G →* Equiv.Perm T) (x : EuclideanSpace ℂ T) (i : T) :
    toEuclideanLin (orbitPin u) x i = (Fintype.card G : ℂ)⁻¹ * ∑ g, x (u g i) := by
  change (orbitPin u *ᵥ x.ofLp) i = _
  rw [orbitPin, smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  simp only [smul_eq_mul, permMatrix_mulVec, Function.comp_apply]

theorem orbitPin_mul (u : G →* Equiv.Perm T) (h : G) :
    orbitPin u * (u h).permMatrix ℂ = orbitPin u := by
  rw [orbitPin, Matrix.smul_mul, Matrix.sum_mul]
  simp only [← permMatrix_mul, ← map_mul]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ (u g).permMatrix ℂ))

theorem orbitPin_projection (u : G →* Equiv.Perm T) : IsStarProjection (orbitPin u) := by
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · change orbitPin u * orbitPin u = orbitPin u
    conv_lhs => rhs; rw [orbitPin]
    rw [Matrix.mul_smul, Matrix.mul_sum]
    simp only [orbitPin_mul, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hg, one_smul]
  · change (orbitPin u)ᴴ = orbitPin u
    rw [orbitPin, conjTranspose_smul, conjTranspose_sum]
    simp only [star_inv₀, star_natCast, conjTranspose_permMatrix, ← map_inv]
    exact congrArg _ (Equiv.sum_comp (Equiv.inv G) (fun g ↦ (u g).permMatrix ℂ))

variable {E : Type*} [DecidableEq E] [Fintype E] {X : E → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {K : Finset E}

theorem orbitPin_mem {u : G →* Equiv.Perm (Config X)}
    (hu : ∀ g, QuantumCircuit.IsLocalPerm K (u g)) :
    orbitPin u ∈ supportedOperators X K :=
  (supportedOperators X K).smul_mem (sum_mem fun g _ ↦
    (hu g).permMatrix_mem_supportedOperators) _

end ManyBody.ThreeRegions

end
