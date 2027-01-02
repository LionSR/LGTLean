/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CompleteLift

/-!
# A matrix for the seventh Casimir operator on the whole sector

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

Let `C_T` be the seventh Casimir operator on the sector with `n + 2` kets. The map
`Φ = Q.assemble s n t` from `ℂ^{n+2}` to the sector takes `v` to
`Σ_{i ≤ n} v_i (e_i - e_{i+1}) + v_{n+1} e_{n+1}` with the signed kets `e_i = (-1)^i k_i`, up to an
exchange of species, and is injective. Let `M_A = Q.mat false n t` and `M_B = Q.mat true n t` be
the five-diagonal matrices of order `n + 1`, `c = Q.edgeColumn n t`, and
`H = Q.totalScale n t > 0`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.longMat`: the matrix `L` of order `n + 2` with the blocks
  `M_A M_B` and `M_A c` in the first `n + 1` rows, and last row zero.
* `LGT.SU3Vertex.LoopChart.LoopChain.fullPencil`: `z - N`, where `N = Q.completeMat n t` is the
  integer matrix similar to `L` whose fourth diagonal above the main one is constant equal to `1`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.assemble_action`: `Φ(L v) = H C_T Φ(v)`.
* `LGT.SU3Vertex.LoopChart.LoopChain.complete_action`: `N G v = G L v`, where
  `G = Q.encode (n + 1)` is the diagonal matrix with the entries `∏_{j=1}^i V(x + j)`,
  `V(x) = x₀ x₁ x₂`.
* `LGT.SU3Vertex.LoopChart.LoopChain.fullPencil_singular`: `z - N` has a nonzero kernel if and only
  if `Q.localDet n t` vanishes at `z`. This determinant is computed by a linear recurrence, up to a
  determinant of order at most four.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.Band

/-- The matrix `L = [[M_A M_B, M_A c], [0, 0]]` of `H C_T` in the coordinates `Q.assemble`. -/
def longMat {R : Type*} [CommRing R] : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  border (Q.product n t) (Q.mat false n t *ᵥ Q.edgeColumn n t)

/-- The first `n + 1` entries of `L v` are `M_A (M_B v' + v_{n+1} c)`, with
`v' = (v_0, …, v_n)`. -/
theorem longMat_init {R : Type*} [CommRing R] (v : Fin (n + 2) → R) :
    (Q.longMat n t *ᵥ v) ∘ Fin.castSucc =
      Q.mat false n t *ᵥ (Q.mat true n t *ᵥ (v ∘ Fin.castSucc) +
        v (Fin.last (n + 1)) • Q.edgeColumn n t) := by
  rw [longMat, border_mulVec_init, product, Matrix.mulVec_add, mulVec_mulVec, mulVec_smul]

/-- The last entry of `L v` is zero. -/
theorem longMat_last {R : Type*} [CommRing R] (v : Fin (n + 2) → R) :
    (Q.longMat n t *ᵥ v) (Fin.last (n + 1)) = 0 :=
  border_mulVec_last _ _ _

/-- **Intertwining.** `Φ(L v) = H C_T Φ(v)` for all `v ∈ ℂ^{n+2}`. -/
theorem assemble_action (v : Fin (n + 2) → ℂ) :
    Q.assemble s n t (Q.longMat n t *ᵥ v) =
      (Q.totalScale n t : ℂ) • seventhCasimir (Q.assemble s n t v) := by
  rw [assemble_apply, longMat_last, zero_smul, add_zero, longMat, border_mulVec_init, map_add,
    lift_product, map_smul, tip_action, assemble_apply, map_add, map_smul, smul_add,
    smul_comm (v (Fin.last (n + 1)))]

/-- The diagonal change of basis on `ℂ^{n+2}` restricts to the one on the first `n + 1`
coordinates. -/
theorem encode_init (v : Fin (n + 2) → ℂ) :
    Q.encode (n + 1) v ∘ Fin.castSucc = Q.encode n (v ∘ Fin.castSucc) := by
  funext i
  rw [Function.comp_apply, encode_apply, encode_apply]
  rfl

/-- The last column `M_A c` of `L` after the diagonal change of basis is the last column of the
integer matrix `N` times the last entry of the change of basis. -/
theorem unit_tail :
    Q.encode n (Q.mat false n t *ᵥ Q.edgeColumn n t) =
      (Q.stretch (n + 1) : ℂ) •
        (Int.castRingHom ℂ ∘ (Q.unitMat false n t *ᵥ Q.tailColumn n t)) := by
  rw [← unit_action, encode_edge, mulVec_smul]
  congr 1
  funext i
  rw [Function.comp_apply, RingHom.map_mulVec, map_tailColumn]

/-- `N G v = G L v` with the diagonal matrix `G = Q.encode (n + 1)`, which has positive entries. -/
theorem complete_action (v : Fin (n + 2) → ℂ) :
    (Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ Q.encode (n + 1) v =
      Q.encode (n + 1) (Q.longMat n t *ᵥ v) := by
  rw [completeMat_eq, border_map]
  funext i
  cases i using Fin.lastCases with
  | last => rw [border_mulVec_last, encode_apply, longMat_last, mul_zero]
  | cast i =>
    suffices h : (border ((Q.unitProduct n t).map (Int.castRingHom ℂ))
        (Int.castRingHom ℂ ∘ (Q.unitMat false n t *ᵥ Q.tailColumn n t)) *ᵥ
        Q.encode (n + 1) v) ∘ Fin.castSucc =
          Q.encode (n + 1) (Q.longMat n t *ᵥ v) ∘ Fin.castSucc from congrFun h i
    rw [border_mulVec_init, encode_init, encode_init, encoded_action, encode_apply, Fin.val_last,
      longMat, border_mulVec_init, map_add, map_smul, unit_tail, mul_comm (Q.stretch (n + 1) : ℂ),
      mul_smul]

/-- The matrix `z - N` of order `n + 2`, with the integer matrix `N = Q.completeMat n t`. -/
def fullPencil (z : ℂ) := Matrix.scalar (Fin (n + 2)) z -
  (Q.completeMat n t).map (Int.castRingHom ℂ)

/-- The matrix `z - N` has no entries beyond the diagonal number `min (n + 2) 4` on either side,
and the entries on this diagonal above the main one are `-1`. -/
theorem fullPencil_band (z : ℂ) :
    IsBand (min (n + 2) 4) (Q.fullPencil n t z) (fun _ _ ↦ -1) := by
  have h := (Q.complete_band n t).map (Int.castRingHom ℂ)
  rw [map_one] at h
  exact (h.clip.shift (by omega) z).band (by simp)

/-- `G v` is in the kernel of `z - N` if and only if `L v = z v`. -/
theorem fullPencil_encode (z : ℂ) (v : Fin (n + 2) → ℂ) :
    Q.fullPencil n t z *ᵥ Q.encode (n + 1) v = 0 ↔ Q.longMat n t *ᵥ v = z • v := by
  have h : Matrix.scalar (Fin (n + 2)) z *ᵥ Q.encode (n + 1) v =
      Q.encode (n + 1) (z • v) := by
    rw [map_smul, Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [fullPencil, sub_mulVec, h, complete_action, sub_eq_zero, (Q.encode_injective _).eq_iff,
    eq_comm]

/-- **Eigenvalues from the recurrence.** `Q.localDet n t` vanishes at `z` if and only if `z - N`
has a nonzero kernel. -/
theorem fullPencil_singular (z : ℂ) :
    Q.localDet n t (Int.castRingHom ℂ) z = 0 ↔ ∃ v, v ≠ 0 ∧ Q.fullPencil n t z *ᵥ v = 0 := by
  rw [← eval_localDet, ← complete_charpoly, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    Matrix.eval_charpoly, Matrix.exists_mulVec_eq_zero_iff]
  rfl

end LGT.SU3Vertex.LoopChart.LoopChain

end
