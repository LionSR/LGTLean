/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.NineDiagonals
import LGTLean.Models.SU3Vertex.CasimirPolynomial
import LGTLean.Net.Krylov.BandSpectrum

/-!
# The nine-diagonal matrix is similar to the sector operator

The similarity uses the original chain. No orthogonalization or Gram matrix
is needed for the characteristic polynomial. The upper outer diagonal is
everywhere nonzero, so forward substitution is valid at every shift.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Band

variable {s : Bool} {t a b c d e f : ℕ} {A : Matrix (Fin (chainLength d e f + 1))
  (Fin (chainLength d e f + 1)) ℚ}

theorem IsCasimirBand.outer (hA : IsCasimirBand s t a b c d e f A) :
    HasOuterBand 4 A := by
  constructor
  · intro i j hij
    by_contra hn
    exact (not_le.mpr hij) (mem_casimirWindow.mp (((hA j).2 i).1 hn)).1
  · intro i j hij
    by_contra hn
    exact (not_le.mpr hij) (mem_casimirWindow.mp (((hA j).2 i).1 hn)).2
  · exact fun i j hij ↦ ((hA j).2 i).2 (Or.inr hij.symm)

/-- The ket basis map. -/
def chainEquiv (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    (Fin (chainLength d e f + 1) → ℂ) ≃ₗ[ℂ] sector (label (quanta a b c d e f) s t) := by
  let g := fun i : Fin (chainLength d e f + 1) ↦ chainKet s t a b c d e f i
  let L := Fintype.linearCombination ℂ g
  have hm (x : Fin (chainLength d e f + 1) → ℂ) :
      L x ∈ sector (label (quanta a b c d e f) s t) := by
    rw [sector_eq_span_chain s t d e f h0, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨x, (Fintype.linearCombination_apply _ _ _).symm⟩
  refine LinearEquiv.ofBijective (L.codRestrict _ hm) ⟨?_, ?_⟩
  · intro x y he
    have h : L (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val he
    unfold L at h
    rw [Fintype.linearCombination_apply] at h
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_chainKet s t a b c d e f) _ h))
  · rintro ⟨y, hy⟩
    rw [sector_eq_span_chain s t d e f h0, Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext ((Fintype.linearCombination_apply _ _ _).trans hx)⟩

theorem chainEquiv_apply (h0 : a * b * c = 0) (x : Fin (chainLength d e f + 1) → ℂ) :
    (chainEquiv s t d e f h0 x : Fock) = ∑ i, x i • chainKet s t a b c d e f i :=
  Fintype.linearCombination_apply _ _ _

theorem IsCasimirBand.conj (hA : IsCasimirBand s t a b c d e f A) (h0 : a * b * c = 0) :
    (chainEquiv s t d e f h0).conj (A.map (algebraMap ℚ ℂ)).mulVecLin =
      sectorCasimir (label (quanta a b c d e f) s t) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (chainEquiv s t d e f h0).surjective y
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  apply Subtype.ext
  simp only [sectorCasimir, LinearMap.restrict_apply, chainEquiv_apply, map_sum]
  have he := fun i ↦ (hA i).1
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Finset.sum_smul, map_smul, he, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [mul_comm (x _) _]

theorem IsCasimirBand.charpoly (hA : IsCasimirBand s t a b c d e f A) (h0 : a * b * c = 0) :
    (sectorCasimir (label (quanta a b c d e f) s t)).charpoly =
      (A.map (algebraMap ℚ ℂ)).charpoly := by
  rw [← hA.conj h0, LinearEquiv.charpoly_conj, Matrix.charpoly_mulVecLin]

end LGT.SU3Vertex

end
