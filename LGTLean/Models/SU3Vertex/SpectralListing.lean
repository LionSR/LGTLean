/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralDual

/-!
# A complete list of eigenvalues of the seventh Casimir operator and the dual bases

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

The map `Q.decode s n t` from `ℂ^(n+2)` to the sector sends coefficients in the integer
coordinates to vectors, so `Ψ(z)` is the image of `ψ(z)`. The row `δ(z)` (`Q.dualState n t z`)
satisfies `δ(z) · v = ⟨Ψ(z), decode v⟩ / ‖Ψ(z)‖²` for all `v`.

A listing is a family of `n + 2` pairwise distinct roots `r_0, …, r_{n+1}`, in any order
(`Q.IsListing n t r`). Since the spectrum of `C_T` is simple and the sector has dimension `n + 2`,
listings exist. The file also proves

  `δ(z) · ψ(z) = 1`,   `δ(z) · ψ(u) = 0` for roots `z ≠ u`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.LoopChain.IsListing` — a list of all roots.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.exists_listing` — there are `n + 2` distinct roots.
* `LGT.SU3Vertex.LoopChart.LoopChain.listed_root` — eigenvalues of `C_T` in the sector give roots.
* `LGT.SU3Vertex.LoopChart.LoopChain.dual_state`, `LGT.SU3Vertex.LoopChart.LoopChain.dual_cross` —
  the pairing of `δ` and `ψ`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The numbers `r_0, …, r_{n+1}` are pairwise distinct roots of the determinant `Q.localDet`.
Their number is the dimension of the sector. -/
structure IsListing (r : Fin (n + 2) → ℂ) : Prop where
  /-- Each `r_i` is a root. -/
  root : ∀ i, Q.localDet n t (Int.castRingHom ℂ) (r i) = 0
  /-- The `r_i` are pairwise distinct. -/
  injective : Function.Injective r

/-- If `C_T p = μ p` with `p ≠ 0` in the sector, then `N μ` is a root of the determinant
`Q.localDet`. -/
theorem listed_root {p : Fock} {μ : ℂ} (hp : p ∈ sector (Q.weight (n + 1) t s))
    (hn : p ≠ 0) (he : seventhCasimir p = μ • p) :
    Q.localDet n t (Int.castRingHom ℂ) (Q.totalScale n t * μ) = 0 := by
  rw [← Q.eval_seventh s]
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨p, hp⟩)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hn (congrArg Subtype.val h)⟩
  apply Subtype.ext
  simp only [LinearMap.smul_apply, sectorCasimir, LinearMap.restrict_apply,
    Submodule.coe_smul, he, mul_smul]

/-- The determinant `Q.localDet` has `n + 2` distinct complex roots. -/
theorem exists_listing : ∃ r, Q.IsListing n t r := by
  obtain ⟨m, b, μ, hb, hs, hμ, he⟩ := exists_orthonormal_seventhCasimir (Q.weight (n + 1) t false)
  have hm := finrank_span_eq_card hb.linearIndependent
  rw [hs, Q.dimension, Fintype.card_fin] at hm
  subst m
  refine ⟨fun i ↦ (Q.totalScale n t : ℂ) * μ i, fun i ↦ ?_, ?_⟩
  · apply Q.listed_root false n t _ (hb.ne_zero i) (he i)
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self _)
  intro i j hij
  exact hμ (Complex.ofReal_injective (mul_left_cancel₀ (Q.totalScale_ne_zero n t) hij))

variable {z u : ℂ}

/-- For a root `z` the vector `ψ(z)` is an eigenvector of the integer matrix, `M ψ(z) = z ψ(z)`. -/
theorem state_eigen (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    (Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ Q.stateVector n t z =
      z • Q.stateVector n t z := by
  have h := (Q.stateVector_spec n t hz).1
  rw [fullPencil, sub_mulVec, sub_eq_zero, Matrix.scalar_apply] at h
  exact h.symm.trans (funext (mulVec_diagonal _ _))

/-- For a root `z` one has `δ(z) · ψ(z) = 1`. -/
theorem dual_state (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.dualState n t z ⬝ᵥ Q.stateVector n t z = 1 := by
  rw [Q.dualState_spec false _ _ hz, decode_state]
  exact div_self (mt inner_self_eq_zero.mp (Q.spectralState_spec false n t hz).1)

/-- For a root `z` the row `δ(z)` is a left null vector of `z - M`. -/
theorem dual_pencil (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) (v : Fin (n + 2) → ℂ) :
    Q.dualState n t z ⬝ᵥ Q.fullPencil n t z *ᵥ v = 0 := by
  rw [Q.dualState_spec false _ _ hz, ← decode_state, ← fullPencil_symmetric _ _ _ _ hz,
    (Q.stateVector_spec n t hz).1, map_zero, inner_zero_left, zero_div]

/-- For distinct roots `z` and `u` one has `δ(z) · ψ(u) = 0`. -/
theorem dual_cross (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0)
    (hu : Q.localDet n t (Int.castRingHom ℂ) u = 0) (hne : z ≠ u) :
    Q.dualState n t z ⬝ᵥ Q.stateVector n t u = 0 := by
  have hh := Q.dual_pencil n t hz (Q.stateVector n t u)
  have h : Matrix.scalar (Fin (n + 2)) z *ᵥ Q.stateVector n t u = z • Q.stateVector n t u := by
    rw [Matrix.scalar_apply]
    exact funext (mulVec_diagonal _ _)
  rw [fullPencil, sub_mulVec, h, state_eigen _ _ _ hu, ← sub_smul, dotProduct_smul,
    smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)

end LGT.SU3Vertex.LoopChart.LoopChain

end
