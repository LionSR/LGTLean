/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ZeroProfile
import LGTLean.Models.SU3Vertex.SeventhSpectrum

/-!
# One coordinate determines every eigenvector of the seventh Casimir operator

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

Let `k = 0` if `∑ Q.x ≤ ∑ Q.y` and `k = n` otherwise (`Q.sampleEnd n`). The result is that an
eigenvector of `Q.longMat n t`, for any complex eigenvalue including zero, vanishes if its
coordinate with index `k` vanishes. The index depends only on the two triples of `Q`.

For a positive eigenvalue the last coordinate of an eigenvector is zero, and the statement is
`LoopChain.sample_zero`. For the eigenvalue zero it follows from the positivity of the coordinates
of the zero mode (`ZeroProfile.lean`).

The same is stated for the integer matrix `M = Q.completeMat n t` obtained by a diagonal change of
coordinates, in the form `(z - M) v = 0`, `v_k = 0` implies `v = 0`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.probe` — the coordinate with index `k` on `ℂ^(n+2)`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.longMat_detect`,
  `LGT.SU3Vertex.LoopChart.LoopChain.fullPencil_detect` — the coordinate determines the
  eigenvector.
* `LGT.SU3Vertex.LoopChart.LoopChain.localDet_nonneg` — the roots of the determinant `Q.localDet`
  are nonnegative real numbers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- A vector of the sector is an eigenvector of the seventh Casimir operator for `z / N` if and
only if its coordinates are an eigenvector of `Q.longMat n t` for `z`. -/
theorem assemble_eigen_iff (v : Fin (n + 2) → ℂ) (z : ℂ) :
    seventhCasimir (Q.assemble s n t v) = (z / Q.totalScale n t) • Q.assemble s n t v ↔
      Q.longMat n t *ᵥ v = z • v := by
  rw [← (smul_right_injective _ (Q.totalScale_ne_zero n t)).eq_iff, ← assemble_action,
    smul_smul, mul_div_cancel₀ _ (Q.totalScale_ne_zero n t), ← map_smul,
    (Q.assemble_injective s n t).eq_iff]

/-- The eigenvalues of `Q.longMat n t` are nonnegative real numbers. -/
theorem longMat_nonneg {z : ℂ} {v : Fin (n + 2) → ℂ} (hv : v ≠ 0)
    (h : Q.longMat n t *ᵥ v = z • v) : ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  have h₀ : Q.assemble false n t v ≠ 0 :=
    fun e ↦ hv (Q.assemble_injective false n t (e.trans (map_zero _).symm))
  obtain ⟨r, hr, he⟩ := nonneg_of_seventhCasimir_eq_smul
    (sector_le_harmonic _ (Q.assemble_mem false n t v)) h₀
    ((Q.assemble_eigen_iff false n t v z).mpr h)
  refine ⟨r * Q.totalScale n t, mul_nonneg hr (Q.totalScale_pos n t).le, ?_⟩
  rw [Complex.ofReal_mul]
  exact ((div_eq_iff (Q.totalScale_ne_zero n t)).mp he).trans
    (congrArg ((r : ℂ) * ·) (Q.map_totalScale n t Complex.ofRealHom).symm)

/-- An eigenvector `v` of `Q.longMat n t`, for any complex eigenvalue, with `v_k = 0` at
`k = Q.sampleEnd n` vanishes. -/
theorem longMat_detect {z : ℂ} {v : Fin (n + 2) → ℂ} (h : Q.longMat n t *ᵥ v = z • v)
    (hj : v (Q.sampleEnd n).castSucc = 0) : v = 0 := by
  by_cases hz : z = 0
  · rw [hz, zero_smul] at h
    exact Q.zeroProfile_detect n t v h _ hj
  by_contra hv
  obtain ⟨r, hr, rfl⟩ := Q.longMat_nonneg n t hv h
  have hp := lt_of_le_of_ne hr (fun he ↦ hz (by rw [← he, Complex.ofReal_zero]))
  have hh := congrFun h (Fin.last (n + 1))
  rw [longMat_last, Pi.smul_apply, smul_eq_mul] at hh
  have hl := (mul_eq_zero.mp hh.symm).resolve_left hz
  have hi := Q.longMat_init n t v
  rw [h, hl, zero_smul, add_zero, mulVec_mulVec] at hi
  have hm := Q.sample_zero n t (perronFor _) hp (v := v ∘ Fin.castSucc)
    (by rw [map_product]; exact hi.symm) hj
  apply hv
  funext i
  cases i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun hm i

/-- The coordinate `v ↦ v_k` at `k = Q.sampleEnd n` on `ℂ^(n+2)`. -/
def probe : (Fin (n + 2) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (Q.sampleEnd n).castSucc

/-- For every complex `z`, a solution of `(z - M) v = 0` with `v_k = 0` vanishes, where
`M = Q.completeMat n t`. -/
theorem fullPencil_detect (z : ℂ) (v : Fin (n + 2) → ℂ)
    (hv : Q.fullPencil n t z *ᵥ v = 0) (hh : Q.probe n v = 0) : v = 0 := by
  let x := Q.restore (n + 1) v
  have hu : Q.encode (n + 1) x = v := Q.encode_restore (n + 1) v
  rw [← hu, fullPencil_encode] at hv
  have he := Q.longMat_detect n t hv (by
    change v (Q.sampleEnd n).castSucc / _ = 0
    rw [show v (Q.sampleEnd n).castSucc = 0 from hh, zero_div])
  rw [← hu, he, map_zero]

/-- The complex roots `z` of the determinant `Q.localDet n t (Int.castRingHom ℂ) z` are
nonnegative real numbers. -/
theorem localDet_nonneg {z : ℂ} (h : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  obtain ⟨v, hv, he⟩ := (Q.fullPencil_singular n t z).mp h
  rw [← Q.encode_restore (n + 1) v, fullPencil_encode] at he
  exact Q.longMat_nonneg n t (fun e ↦ hv (by rw [← Q.encode_restore (n + 1) v, e, map_zero])) he

end LGT.SU3Vertex.LoopChart.LoopChain

end
