/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralState
import LGTLean.Net.Krylov.DualVector

/-!
# Projections onto eigenvectors of the seventh Casimir operator without overlaps of kets

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`, and consider the sector
with `n + 2` kets. In its basis `e_0 - e_1, …, e_n - e_{n+1}, e_{n+1}` (`Q.assemble s n t`), after a
diagonal change of coordinates (`Q.encode`), the operator `N • C_T`, `N = Q.totalScale n t > 0`, has
an integer matrix `M = Q.completeMat n t` of order `n + 2`, with at most four nonzero diagonals on
each side and the entries `1` on the outermost upper one. We call `z ∈ ℂ` a root if `z - M`
(`Q.fullPencil n t z`) is singular. This is the equation `Q.localDet n t (Int.castRingHom ℂ) z = 0`,
where `localDet` is, up to sign, `z` times a determinant of order at most four. The eigenvalues of
`C_T` in the sector are the numbers `z / N` for the roots `z`.

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). For a root `z` the vector
`ψ(z) ∈ ℂ^(n+2)` (`Q.stateVector n t z`) is the unique solution of `M ψ = z ψ` with `ψ_k = 1`, and
`Ψ(z)` (`Q.spectralState s n t z`) is the corresponding vector of the sector.

Let `decode` (`Q.decode s n t`) be the isomorphism from `ℂ^(n+2)` to the sector that sends
coefficients in the integer coordinates to vectors. The file defines a row `δ(z) ∈ ℂ^(n+2)`
(`Q.dualState n t z`) by the same kind of recurrence, applied to the transpose of `z - M`, and
proves for every root `z` and every `v`

  `δ(z) · v = ⟨Ψ(z), decode v⟩ / ⟨Ψ(z), Ψ(z)⟩`.

This is the coefficient of `decode v` along `Ψ(z)` in the orthogonal decomposition into
eigenspaces, with the inner product of the Fock space. Its computation uses no inner products of
kets. The proof uses only that `C_T` is symmetric, and that the left null vectors of `z - M` form
a line.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.decode`, `LGT.SU3Vertex.LoopChart.LoopChain.dualState`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.dualState_spec` — the formula.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band
open scoped ComplexOrder

/-- The linear map from `ℂ^(n+2)` to the Fock space that sends the coefficients in the integer
coordinates to the vector of the sector. -/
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

/-- The integer matrix `M` represents the operator `N • C_T` in the coordinates `decode`. -/
theorem decode_action (v : Fin (n + 2) → ℂ) :
    Q.decode s n t ((Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ v) =
      (Q.totalScale n t : ℂ) • seventhCasimir (Q.decode s n t v) := by
  rw [← Q.encode_restore (n + 1) v, complete_action, decode_encode, decode_encode, assemble_action]

/-- The image of `(z - M) v` is `z • decode v - N • C_T (decode v)`. -/
theorem decode_pencil (z : ℂ) (v : Fin (n + 2) → ℂ) :
    Q.decode s n t (Q.fullPencil n t z *ᵥ v) =
      z • Q.decode s n t v - (Q.totalScale n t : ℂ) • seventhCasimir (Q.decode s n t v) := by
  have h : Matrix.scalar (Fin (n + 2)) z *ᵥ v = z • v := by
    rw [Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [fullPencil, sub_mulVec, map_sub, h, map_smul, decode_action]

/-- For a root `z` the matrix `z - M` is symmetric for the inner product of the Fock space. -/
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

/-- The row `δ(z)`, computed from the transpose of `z - M` and normalised by `δ(z) · ψ(z) = 1`. -/
def dualState (z : ℂ) :=
  dualVector (splitLength (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1)
    (Q.stateVector n t z)

/-- **The projection onto an eigenvector.** For a root `z` and every coefficient vector `v`,
`δ(z) · v = ⟨Ψ(z), decode v⟩ / ⟨Ψ(z), Ψ(z)⟩` with the inner product of the Fock space. -/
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
