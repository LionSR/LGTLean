/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Highest
import LGTLean.Models.QubitEmbedding.TupleMinors

/-!
# Attainment of the electric minimum by an existing link minor

In the wave-function convention of `LGT.RepFunctions`, a minor of order `N-k`
has left central character `k`. The electric number used for the qubit
embedding is twice the Hamiltonian Casimir. Evaluating its recurrence
gives the exterior Casimir of arXiv:hep-lat/0107007v2, (56)–(59).
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)

open LGT.QubitEmbedding

theorem exteriorCasimir_reflect (h : k ≤ N) :
    exteriorCasimir N (N - k) = exteriorCasimir N k := by
  unfold exteriorCasimir
  rw [Nat.cast_sub h]
  ring

/-- Conversion from the electric normalization of the qubit embedding. -/
theorem level_eq_two_mul_exteriorCasimir (hN : N ≠ 0) (k : ℕ) :
    level N k = 2 * exteriorCasimir N k := by
  induction k with
  | zero => simp [level, exteriorCasimir_zero]
  | succ k ih =>
    rw [level, ih]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold exteriorCasimir
    push_cast
    field_simp
    ring

/-- The order `k` minors have the Casimir number of the `k`-th exterior power. -/
theorem casimir_tupleMinor (hN : N ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T)
    (I J : Fin k → Fin N) :
    casimir T (tupleMinor I J) = (exteriorCasimir N k : ℂ) • tupleMinor I J := by
  rw [casimir_eq_units hT, ← energy_apply, energy_tupleMinor hN,
    level_eq_two_mul_exteriorCasimir hN, smul_smul]
  push_cast
  congr 1
  ring

theorem tupleMinor_apply (I J : Fin k → Fin N) (g : specialUnitaryGroup (Fin N) ℂ) :
    (tupleMinor I J).val g = ((D₀ g).submatrix I J).det := by
  change eval g (tupleMinor I J) = _
  rw [tupleMinor, AlgHom.map_det]
  rfl

theorem tupleMinor_ne_zero {I : Fin k → Fin N} (hI : Function.Injective I) :
    tupleMinor I I ≠ 0 := by
  intro h
  have he := tupleMinor_apply I I 1
  rw [h, map_one, submatrix_one I hI, det_one] at he
  exact zero_ne_one he

variable [NeZero N]
variable {z₀ : specialUnitaryGroup (Fin N) ℂ}

theorem centre_tupleMinor (hz₀ : D₀ z₀ = rootN N • 1) (I J : Fin k → Fin N) :
    leftHom D₀ z₀ (tupleMinor I J) = (rootN N)⁻¹ ^ k • tupleMinor I J := by
  refine RepFunctions.ext fun g ↦ ?_
  rw [leftHom_apply, leftTranslate_apply, smul_apply, tupleMinor_apply, tupleMinor_apply, map_mul,
    apply_centre_inv hz₀, smul_mul_assoc, Matrix.one_mul, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, det_smul, Fintype.card_fin]

/-- Attainment of the electric number and central character on one and the
same nonzero matrix coefficient. -/
theorem exists_casimir_centre (hk : k ≤ N) (hz₀ : D₀ z₀ = rootN N • 1)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) :
    ∃ f : Space D₀, f ≠ 0 ∧ casimir T f = (exteriorCasimir N k : ℂ) • f ∧
      leftHom D₀ z₀ f = rootN N ^ k • f := by
  let I := Fin.castLE (Nat.sub_le N k)
  refine ⟨tupleMinor I I, tupleMinor_ne_zero (Fin.castLE_injective _), ?_, ?_⟩
  · rw [casimir_tupleMinor (NeZero.ne N) hT, exteriorCasimir_reflect hk]
  · rw [centre_tupleMinor hz₀, inv_pow, pow_sub₀ _ rootN_ne_zero hk,
      isPrimitiveRoot_rootN.pow_eq_one, one_mul, inv_inv]

end LGT.RepFunctions

end
