/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Highest
import LGTLean.Models.QubitEmbedding.TupleMinors

/-!
# Minors of a link variable are eigenfunctions of the electric energy

For `g ∈ SU(N)` and index tuples `I, J` of length `k` the minor `det (g_{I_i J_j})` is a
representative function of the defining representation (`tupleMinor I J`). It is a matrix element of
the `k`-th exterior power. Hence it is an eigenfunction of `E²` with the eigenvalue

  `exteriorCasimir N k = (N + 1) k (N - k) / (2 N)`,

in the normalization of arXiv:hep-lat/0107007v2, (56)–(59), and left translation by the central
element `e^{2πi/N}` multiplies it by `e^{-2πi k/N}`. Since `k` and `N - k` have the same Casimir,
the minors of order `N - k` show that for every `k ≤ N` the Casimir `exteriorCasimir N k` is
attained at a nonzero function on which this translation acts by `e^{2πi k/N}`.

The Casimir of a minor was computed for the qubit embedding by a recurrence in `k`, in a
normalization larger by the factor two; `level_eq_two_mul_exteriorCasimir` evaluates the recurrence.

## Main results

* `LGT.RepFunctions.casimir_tupleMinor`, `LGT.RepFunctions.centre_tupleMinor`: the two eigenvalues.
* `LGT.RepFunctions.exists_casimir_centre`: a function with given Casimir and central character.
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)

open LGT.QubitEmbedding

/-- The exterior powers of the degrees `k` and `N - k` have the same Casimir. -/
theorem exteriorCasimir_reflect (h : k ≤ N) :
    exteriorCasimir N (N - k) = exteriorCasimir N k := by
  unfold exteriorCasimir
  rw [Nat.cast_sub h]
  ring

/-- The electric number `level N k` of the qubit embedding, defined by a recurrence in `k`, is twice
the Casimir `(N + 1) k (N - k) / (2 N)`. -/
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

/-- A minor of order `k` is an eigenfunction of `E²` with the Casimir of the `k`-th exterior
power. -/
theorem casimir_tupleMinor (hN : N ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T)
    (I J : Fin k → Fin N) :
    casimir T (tupleMinor I J) = (exteriorCasimir N k : ℂ) • tupleMinor I J := by
  rw [casimir_eq_units hT, ← energy_apply, energy_tupleMinor hN,
    level_eq_two_mul_exteriorCasimir hN, smul_smul]
  push_cast
  congr 1
  ring

/-- The value of `tupleMinor I J` at `g` is the minor of `g` with the rows `I` and the columns
`J`. -/
theorem tupleMinor_apply (I J : Fin k → Fin N) (g : specialUnitaryGroup (Fin N) ℂ) :
    (tupleMinor I J).val g = ((D₀ g).submatrix I J).det := by
  change eval g (tupleMinor I J) = _
  rw [tupleMinor, AlgHom.map_det]
  rfl

/-- The principal minor of pairwise different indices is not the zero function. -/
theorem tupleMinor_ne_zero {I : Fin k → Fin N} (hI : Function.Injective I) :
    tupleMinor I I ≠ 0 := by
  intro h
  have he := tupleMinor_apply I I 1
  rw [h, map_one, submatrix_one I hI, det_one] at he
  exact zero_ne_one he

variable [NeZero N]
variable {z₀ : specialUnitaryGroup (Fin N) ℂ}

/-- Left translation by the central element `e^{2πi/N}` multiplies a minor of order `k` by
`e^{-2πi k/N}`. -/
theorem centre_tupleMinor (hz₀ : D₀ z₀ = rootN N • 1) (I J : Fin k → Fin N) :
    leftHom D₀ z₀ (tupleMinor I J) = (rootN N)⁻¹ ^ k • tupleMinor I J := by
  refine RepFunctions.ext fun g ↦ ?_
  rw [leftHom_apply, leftTranslate_apply, smul_apply, tupleMinor_apply, tupleMinor_apply, map_mul,
    apply_centre_inv hz₀, smul_mul_assoc, Matrix.one_mul, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, det_smul, Fintype.card_fin]

/-- For `k ≤ N` there is a nonzero representative function that is an eigenfunction of `E²` with the
eigenvalue `exteriorCasimir N k` and is multiplied by `e^{2πi k/N}` under left translation by the
central element `e^{2πi/N}`. -/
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
