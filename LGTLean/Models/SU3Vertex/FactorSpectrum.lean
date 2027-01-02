/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SplitSector
import LGTLean.Models.SU3Vertex.CasimirPolynomial
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Exact spectral reduction with a separate zero mode

The characteristic polynomial of the scaled Casimir is X times
the characteristic polynomial of an explicit product of two
integer pentadiagonal matrices. The lift and its inverse on each
nonzero eigenspace are valid at every spectral parameter.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open Matrix

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem totalScale_ne_zero : (Q.totalScale n t : ℂ) ≠ 0 := by
  rw [← Q.map_totalScale n t Complex.ofRealHom]
  exact Complex.ofReal_ne_zero.mpr (Q.totalScale_pos n t).ne'

theorem lift_eigen_iff (v : Fin (n + 1) → ℂ) (μ : ℂ) :
    seventhCasimir (Q.lift s n t v) = μ • Q.lift s n t v ↔
      Q.product n t *ᵥ v = ((Q.totalScale n t : ℂ) * μ) • v := by
  rw [← (Q.lift_injective s n t).eq_iff, lift_product, map_smul, mul_smul]
  exact (smul_right_injective _ (Q.totalScale_ne_zero n t)).eq_iff.symm

theorem exists_lift_of_eigen {p : Fock} {μ : ℂ} (hp : p ∈ sector (Q.weight (n + 1) t s))
    (hn : μ ≠ 0) (he : seventhCasimir p = μ • p) :
    ∃ v, Q.lift s n t v = p := by
  obtain ⟨z, hz, hz₀, hz'⟩ := Q.zero_mode s n t
  obtain ⟨⟨c, v⟩, hv⟩ := (supplement_bijective hz hz₀ hz').2 ⟨p, hp⟩
  have hu : c • z + Q.lift s n t v = p := congrArg Subtype.val hv
  have h : ⟪p, z⟫_ℂ = 0 := by
    have hs := sector_le_harmonic _ hz
    have he' := inner_seventhCasimir p hs
    rw [he, inner_smul_left, (seventhCasimir_eq_zero_iff hs).mp hz', inner_zero_right] at he'
    exact (mul_eq_zero.mp he').resolve_left (by simpa using hn)
  rw [← hu, inner_add_left, inner_smul_left, lift_orthogonal hz hz', add_zero] at h
  have hc : c = 0 := by simpa using (mul_eq_zero.mp h).resolve_right (mt inner_self_eq_zero.mp hz₀)
  exact ⟨v, by simpa [hc] using hu⟩

theorem lift_conj {z : Fock} (hz : z ∈ sector (Q.weight (n + 1) t s)) (hn : z ≠ 0)
    (he : seventhCasimir z = 0) :
    (splitEquiv hz hn he).conj
      ((0 : Module.End ℂ ℂ).prodMap (Q.product n t (R := ℂ)).mulVecLin) =
    (Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s) := by
  apply LinearMap.ext
  intro p
  obtain ⟨⟨c, v⟩, rfl⟩ := (splitEquiv hz hn he).surjective p
  apply Subtype.ext
  rw [LinearEquiv.conj_apply]
  have heq (u : ℂ × (Fin (n + 1) → ℂ)) :
      (splitEquiv hz hn he u : Fock) = u.1 • z + Q.lift s n t u.2 := supplement_apply hz u
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    heq, LinearMap.prodMap_apply, LinearMap.zero_apply, Matrix.mulVecLin_apply,
    LinearMap.smul_apply, Submodule.coe_smul, sectorCasimir, LinearMap.restrict_apply]
  rw [lift_product, map_add, map_smul, he, smul_zero, zero_smul, zero_add, zero_add]

/-- **Integer factorization of the spectral problem** for
arXiv:2407.19181v2, Eq. (67), all chain lengths at least one.
The parameters `n,t` give dimension `n+2` and absolute excess `t`. -/
theorem charpoly_factors :
    ((Q.totalScale n t : ℂ) • sectorCasimir (Q.weight (n + 1) t s)).charpoly =
      Polynomial.X * (Q.product n t (R := ℤ)).charpoly.map (Int.castRingHom ℂ) := by
  obtain ⟨z, hz, hn, he⟩ := Q.zero_mode s n t
  rw [← Q.lift_conj s n t hz hn he, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
    LinearMap.charpoly_zero, Module.finrank_self, pow_one, Matrix.charpoly_mulVecLin,
    ← Matrix.charpoly_map, Q.map_product]

end LoopChain

end LGT.SU3Vertex.LoopChart

end
