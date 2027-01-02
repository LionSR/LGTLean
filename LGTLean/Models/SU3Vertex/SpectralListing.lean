/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SpectralDual

/-!
# All levels from the local determinant

A listing consists of the prescribed number of distinct roots.
The eigenvectors and their duals are functions of one listed root
at a time. No relative normalization or ordering is required.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- Any list of the correct length which passes individual root
tests and has no repeats. -/
structure IsListing (r : Fin (n + 2) → ℂ) : Prop where
  root : ∀ i, Q.localDet n t (Int.castRingHom ℂ) (r i) = 0
  injective : Function.Injective r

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

theorem state_eigen (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    (Q.completeMat n t).map (Int.castRingHom ℂ) *ᵥ Q.stateVector n t z =
      z • Q.stateVector n t z := by
  have h := (Q.stateVector_spec n t hz).1
  rw [fullPencil, sub_mulVec, sub_eq_zero, Matrix.scalar_apply] at h
  exact h.symm.trans (funext (mulVec_diagonal _ _))

theorem dual_state (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) :
    Q.dualState n t z ⬝ᵥ Q.stateVector n t z = 1 := by
  rw [Q.dualState_spec false _ _ hz, decode_state]
  exact div_self (mt inner_self_eq_zero.mp (Q.spectralState_spec false n t hz).1)

theorem dual_pencil (hz : Q.localDet n t (Int.castRingHom ℂ) z = 0) (v : Fin (n + 2) → ℂ) :
    Q.dualState n t z ⬝ᵥ Q.fullPencil n t z *ᵥ v = 0 := by
  rw [Q.dualState_spec false _ _ hz, ← decode_state, ← fullPencil_symmetric _ _ _ _ hz,
    (Q.stateVector_spec n t hz).1, map_zero, inner_zero_left, zero_div]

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
