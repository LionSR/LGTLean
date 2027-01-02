/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CompleteMatrix
import LGTLean.Net.InversePositive.Perron

/-!
# The zero mode of the seventh Casimir operator has positive coordinates

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`. The chain spans
`sector (Q.weight n t s)`, and every nonzero sector is of this form.

Let `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) and `e_j = (-1)^j ket_j`. In the sector with
`n + 2` kets, `Q.lift s n t ξ = ∑ j, ξ_j (e_j - e_{j+1})` maps `ℂ^(n+1)` bijectively onto the
orthogonal complement of the one-dimensional kernel of `C_T`, and
`N • C_T (Q.lift s n t ξ) = Q.lift s n t (A B ξ)`. Here `A = Q.mat false n t` and
`B = Q.mat true n t` are the real five-diagonal matrices of `T_A T_A†` and `T_B T_B†`, with
denominators cleared, in chains of `n + 1` signed kets, which have `t` unpaired determinants for `A`
and `t + 1` for `B`. Their off-diagonal entries are nonpositive, and `N = Q.totalScale n t > 0`.

Adjoining `e_{n+1}` gives a basis of the sector:
`Q.assemble s n t v = ∑ j ≤ n, v_j (e_j - e_{j+1}) + v_{n+1} e_{n+1}` is an isomorphism from
`ℂ^(n+2)`, in which `N • C_T` has the matrix `Q.longMat n t`.

The matrix `Q.longMat n t` consists of `A B` with the additional column `A h'`,
`h' = Q.edgeColumn n t`, and a zero row. The entries of `h = -h'` are nonnegative and not all
zero. The result is that the vectors `v` in the kernel of this matrix are the multiples of
`(f, 1)`, where

  `f = B⁻¹ h`   (`Q.zeroProfile n t`),   `f_j > 0` for all `j`.

So each of the first `n + 1` coordinates determines a zero mode. The positivity holds because the
inverse of `B` has positive entries.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.zeroProfile` — the vector `f`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.zeroProfile_pos`,
  `LGT.SU3Vertex.LoopChart.LoopChain.zeroProfile_unique`,
  `LGT.SU3Vertex.LoopChart.LoopChain.zeroProfile_detect`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The entries of `-Q.edgeColumn n t` are nonnegative and not all zero. -/
theorem negative_edge : 0 ≤ -(Q.edgeColumn n t : Fin (n + 1) → ℝ) ∧
    -(Q.edgeColumn n t : Fin (n + 1) → ℝ) ≠ 0 := by
  have hp := volume_pos (rise Q.x n + 1) (fun _ ↦ Nat.succ_pos _)
  have h := mul_pos hp (edgeNear_pos (rise Q.x n) Q.y t)
  constructor
  · intro i
    simp only [edgeColumn, terminal, Pi.zero_apply, Pi.neg_apply]
    split_ifs <;> simp only [neg_neg, neg_zero]
    · exact h.le
    · exact mul_nonneg hp.le (volume_nonneg _)
    · exact le_rfl
  · intro he
    have ht := congrFun he (Fin.last n)
    simp only [edgeColumn, terminal, Fin.val_last, ite_true, Pi.zero_apply, Pi.neg_apply,
      neg_neg] at ht
    exact h.ne' ht

/-- The vector `f = B⁻¹ h`, `h = -Q.edgeColumn n t`. The zero mode of the seventh Casimir operator
has the coordinates `(f, 1)` in the basis consisting of the differences `e_j - e_{j+1}` of signed
kets and the last signed ket. -/
def zeroProfile := (Q.mat true n t)⁻¹ *ᵥ -(Q.edgeColumn n t : Fin (n + 1) → ℝ)

/-- All entries of `f = Q.zeroProfile n t` are positive. -/
theorem zeroProfile_pos (i : Fin (n + 1)) : 0 < Q.zeroProfile n t i :=
  ManyBody.InversePositive.mulVec_pos
    ((Q.connected true n t).inv_pos (Q.positiveRoots true n t) (perronFor _))
    (Q.negative_edge n t).1 (Q.negative_edge n t).2 i

/-- The defining equation `B f = -Q.edgeColumn n t`, over the complex numbers. -/
theorem zeroProfile_eq :
    Q.mat true n t *ᵥ (Complex.ofRealHom ∘ Q.zeroProfile n t) = -Q.edgeColumn n t := by
  have he : Q.mat true n t *ᵥ Q.zeroProfile n t = -Q.edgeColumn n t := by
    rw [zeroProfile, mulVec_mulVec, Matrix.mul_nonsing_inv _ (Q.positiveRoots true n t).unit,
      one_mulVec]
  rw [← Q.map_mat true n t Complex.ofRealHom, ← Q.map_edgeColumn n t Complex.ofRealHom]
  funext i
  rw [← RingHom.map_mulVec, he, Pi.neg_apply, map_neg, Pi.neg_apply, Function.comp_apply]

/-- The matrices `A` and `B` are injective on `ℂ^(n+1)`. -/
theorem complex_mat_injective : Function.Injective (Q.mat s n t (R := ℂ)).mulVec := by
  rw [← Q.map_mat s n t Complex.ofRealHom]
  apply Matrix.mulVec_injective_of_isUnit
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (Q.positiveRoots s n t).unit
  exact hu.map Complex.ofRealHom.mapMatrix

/-- If `Q.longMat n t` annihilates `v`, then the first `n + 1` entries of `v` are `v_{n+1}` times
`f`. -/
theorem zeroProfile_unique (v : Fin (n + 2) → ℂ) (h : Q.longMat n t *ᵥ v = 0) :
    v ∘ Fin.castSucc = v (Fin.last (n + 1)) • (Complex.ofRealHom ∘ Q.zeroProfile n t) := by
  have hh := Q.longMat_init n t v
  rw [h] at hh
  have hz := Q.complex_mat_injective false n t (hh.symm.trans (Matrix.mulVec_zero _).symm)
  apply Q.complex_mat_injective true n t
  rw [mulVec_smul, zeroProfile_eq, smul_neg]
  exact eq_neg_of_add_eq_zero_left hz

/-- If `Q.longMat n t` annihilates `v` and one of the first `n + 1` entries of `v` is zero, then
`v = 0`. -/
theorem zeroProfile_detect (v : Fin (n + 2) → ℂ) (h : Q.longMat n t *ᵥ v = 0)
    (j : Fin (n + 1)) (hj : v j.castSucc = 0) : v = 0 := by
  have he := Q.zeroProfile_unique n t v h
  have hz := congrFun he j
  rw [Function.comp_apply, hj, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hz
  have hl := (mul_eq_zero.mp hz.symm).resolve_right
    (Complex.ofReal_ne_zero.mpr (Q.zeroProfile_pos n t j).ne')
  rw [hl, zero_smul] at he
  funext i
  cases i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun he i

end LGT.SU3Vertex.LoopChart.LoopChain

end
