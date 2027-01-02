/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralState
import LGTLean.Net.Krylov.DualVector

/-!
# Physical matrix elements without an overlap matrix

Compute one state from the forward band recurrence, and the
normalized left eigenvector from the reflected recurrence.
Their pairing gives normalized matrix elements in the original
Fock space. In particular it replaces every entry of the Gram
matrix by two passes of fixed width and a dot product.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

/-- Overall coordinate conversion to the physical space. -/
def decode : (Fin (n + 2) → ℂ) →ₗ[ℂ] Fock :=
  (Q.assemble s n t).comp ({
    toFun := Q.restore (n + 1)
    map_add' := by
      intro u v
      apply Q.encode_injective
      rw [map_add, encode_restore, encode_restore, encode_restore]
    map_smul' := by
      intro c v
      apply Q.encode_injective
      rw [map_smul, encode_restore, encode_restore]
      rfl
  } : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ))

theorem decode_apply (v : Fin (n + 2) → ℂ) :
    Q.decode s n t v = Q.assemble s n t (Q.restore (n + 1) v) := rfl

theorem decode_encode (v : Fin (n + 2) → ℂ) :
    Q.decode s n t (Q.encode (n + 1) v) = Q.assemble s n t v := by
  rw [decode_apply, restore_encode]

theorem decode_mem (v : Fin (n + 2) → ℂ) :
    Q.decode s n t v ∈ sector (Q.weight (n + 1) t s) := by
  rw [decode_apply]
  exact Q.assemble_mem _ _ _ _

theorem decode_state (z : ℂ) : Q.decode s n t (Q.stateVector n t z) =
    Q.spectralState s n t z := rfl

theorem decode_action (v : Fin (n + 2) → ℂ) :
    Q.decode s n t ((Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ v) =
      (Q.totalScale n t : ℂ) • seventhCasimir (Q.decode s n t v) := by
  rw [← Q.encode_restore (n + 1) v, complete_action, decode_encode, decode_encode, assemble_action]

theorem decode_pencil (z : ℂ) (v : Fin (n + 2) → ℂ) :
    Q.decode s n t (Q.fullPencil n t z *ᵥ v) =
      z • Q.decode s n t v - (Q.totalScale n t : ℂ) • seventhCasimir (Q.decode s n t v) := by
  have h : Matrix.scalar (Fin (n + 2)) z *ᵥ v = z • v := by
    rw [Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [fullPencil, sub_mulVec, map_sub, h, map_smul, decode_action]

theorem fullPencil_symmetric {z : ℂ} (h : Q.localDet n t (Int.castRingHom ℂ) z = 0)
    (u v : Fin (n + 2) → ℂ) :
    ⟪Q.decode s n t (Q.fullPencil n t z *ᵥ u), Q.decode s n t v⟫_ℂ =
      ⟪Q.decode s n t u, Q.decode s n t (Q.fullPencil n t z *ᵥ v)⟫_ℂ := by
  obtain ⟨r, -, rfl⟩ := Q.localDet_nonneg n t h
  rw [decode_pencil, decode_pencil, inner_sub_left, inner_sub_right,
    ← Q.map_totalScale n t Complex.ofRealHom,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    symmetric_seventhCasimir (Q.decode_mem s n t u) (Q.decode_mem s n t v)]
  simp

/-- Coefficients of the normalized linear functional, in input order. -/
def dualState (z : ℂ) :=
  dualVector (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1)
    (Q.stateVector n t z)

/-- **Two band solves give the physical projection amplitude.**
The input is any coefficient vector in the integer gauge. -/
theorem dualState_spec {z : ℂ} (h : Q.localDet n t (Int.castRingHom ℂ) z = 0)
    (v : Fin (n + 2) → ℂ) :
    Q.dualState n t z ⬝ᵥ v =
      ⟪Q.spectralState s n t z, Q.decode s n t v⟫_ℂ /
        ⟪Q.spectralState s n t z, Q.spectralState s n t z⟫_ℂ := by
  let p := Q.spectralState s n t z
  let g := (⟪p, p⟫_ℂ)⁻¹ • (innerₛₗ ℂ p).comp (Q.decode s n t)
  have hg (x) : g x = ⟪p, Q.decode s n t x⟫_ℂ / ⟪p, p⟫_ℂ := (div_eq_inv_mul _ _).symm
  change Q.dualState n t z ⬝ᵥ v = ⟪p, Q.decode s n t v⟫_ℂ / ⟪p, p⟫_ℂ
  rw [← hg]
  refine (Q.fullPencil_band n t z).dual_eval (Q.fullPencil_detect n t z)
    (g := g) (v := Q.stateVector n t z) ?_ ?_ (splitLength _ 4) v
  · intro x
    rw [hg, show p = _ from (Q.decode_state s n t z).symm, ← fullPencil_symmetric _ _ _ _ h,
      (Q.stateVector_spec n t h).1, map_zero, inner_zero_left, zero_div]
  · rw [hg, decode_state]
    exact div_self (mt inner_self_eq_zero.mp (Q.spectralState_spec s n t h).1)

end LGT.SU3Vertex.LoopChart.LoopChain

end
