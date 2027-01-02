/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SignedBasis
import LGTLean.Net.InversePositive.Complex

/-!
# Positivity of the two blocks in their physical inner products

Using only the adjoint identities for the creation and annihilation
operators, every real eigenvalue of either factor is strictly positive.
Combining this with the sign pattern selects a unique positive ground
vector for the cyclic product in the signed basis.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix ManyBody.InversePositive

theorem block_root_pos (s : Bool) {p : Fock} {t : ℕ} (hp : p ∈ pairFunctions false t)
    (hh : p ∈ harmonic) (hne : p ≠ 0) {d r : ℝ} (hd : 0 < d)
    (he : (d : ℂ) • block s p = (r : ℂ) • p) : 0 < r := by
  have he' := congrArg (fun q ↦ ⟪p, q⟫_ℂ) he
  change ⟪p, (d : ℂ) • block s p⟫_ℂ = ⟪p, (r : ℂ) • p⟫_ℂ at he'
  rw [inner_smul_right, inner_smul_right, block, LinearMap.comp_apply,
    ← inner_tripleCreate s (tripleCreate_mem_harmonic s hh),
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he'
  have h : d * ‖tripleCreate s p‖ ^ 2 = r * ‖p‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    exact he'
  have hn := norm_pos_iff.mpr (create_ne_zero s hp hh hne)
  exact pos_of_mul_pos_left (h ▸ mul_pos hd (pow_pos hn 2)) (sq_nonneg ‖p‖)

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem positiveRoots : PositiveRoots (Q.mat s n t) := by
  intro r v hv he
  have h := complex_eigen he
  rw [Q.map_mat] at h
  have hh := congrArg (Q.synth n (height s t)) h
  rw [Q.synth_action, map_smul, ← Q.map_scale s n t Complex.ofRealHom] at hh
  apply block_root_pos s (Q.synth_pair _ _ _) (Q.synth_harmonic _ _ _) _ (Q.scale_pos s n t) hh
  exact fun hz ↦ complex_ne_zero hv ((Q.synth_injective n (height s t))
    (hz.trans (map_zero _).symm))

/-- Integer product representing the nonzero spectrum up to `totalScale`. -/
def product {R : Type*} [CommRing R] : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Q.mat false n t * Q.mat true n t

def totalScale {R : Type*} [CommRing R] : R := Q.scale false n t * Q.scale true n t

theorem totalScale_pos : (0 : ℝ) < Q.totalScale n t :=
  mul_pos (Q.scale_pos false n t) (Q.scale_pos true n t)

theorem map_product {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (Q.product n t).map f = Q.product n t := by
  rw [product, Matrix.map_mul, Q.map_mat, Q.map_mat, product]

theorem map_totalScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (Q.totalScale n t) = Q.totalScale n t := by
  rw [totalScale, map_mul, Q.map_scale, Q.map_scale, totalScale]

theorem bottom (pf : PerronFor (Fin (n + 1))) : ∃ l v, IsBottom (Q.product n t) l v :=
  (Q.connected false n t).product (Q.connected true n t)
    (Q.positiveRoots false n t) (Q.positiveRoots true n t) pf

end LoopChain

end LGT.SU3Vertex.LoopChart

end
