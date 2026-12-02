/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2Half

/-!
# Example: generators and the strong-coupling energy of the `SU(2)` link at `J_max = ½`

The left and right translations of the `SU(2)` link truncated at `J_max = ½`
(`LGT.SU2Half.leftHom`, `LGT.SU2Half.rightHom`) act on the states `|½ m n⟩` by
`Ψ ↦ D(g⁻¹)ᵀ Ψ` and `Ψ ↦ Ψ D(g)ᵀ`, and trivially on `|0⟩`. For `D(g) = exp(i φ T)` their
generators are `L_T Ψ = -Tᵀ Ψ` and `R_T Ψ = Ψ Tᵀ`. This file proves, for every traceless `T`:

* the generator relations of the link variable, `[L_T, U_{ab}] = -(T U)_{ab}` and
  `[R_T, U_{ab}] = (U T)_{ab}`, which hold for the truncated link as for the untruncated one;

and for the generators `T_α = σ_α / 2` of `SU(2)`:

* `L² = Σ_α L_α² = R²`, equal to `0` on `|0⟩` and to `3/4 = j(j+1)` on the states `j = ½`;
* the strong-coupling computation of the source: `L² |0⟩ = 0` and `L² U_{ab} |0⟩ = ¾ U_{ab} |0⟩`,
  so a link excited by `U` costs the energy `g²/2 · C₂(½)`, and a flux tube of `R` excited links
  costs `g²/2 · C₂(½) · R`.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1104–1125 (`L² U |0⟩ = [L², U] |0⟩
= C₂ U |0⟩`, and `¾` for `SU(2)`); Zohar and Burrello, arXiv:1409.3085v2, `generators`
(lines 111–129) for the generator relations.

## Main results

* `LGT.SU2Half.leftGen_comm_U`, `LGT.SU2Half.rightGen_comm_U` — the generator relations.
* `LGT.SU2Half.casimirL_apply`, `LGT.SU2Half.casimirL_eq_casimirR` — `L² = R²` is `j(j+1)`.
* `LGT.SU2Half.casimirL_U_vacuum` — `L² U_{ab} |0⟩ = ¾ U_{ab} |0⟩`.
-/

open Matrix

noncomputable section

namespace LGT

namespace SU2Half

/-- The left generator of a matrix `T`: `Ψ ↦ -Tᵀ Ψ` on the states `j = ½`, `0` on `|0⟩`. -/
def leftGen (T : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space where
  toFun p := (0, -(Tᵀ * p.2))
  map_add' p q := by
    ext <;> simp [Matrix.mul_add, add_comm]
  map_smul' r p := by
    ext <;> simp

/-- The right generator of a matrix `T`: `Ψ ↦ Ψ Tᵀ` on the states `j = ½`, `0` on `|0⟩`. -/
def rightGen (T : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ Space where
  toFun p := (0, p.2 * Tᵀ)
  map_add' p q := by
    ext <;> simp [Matrix.add_mul]
  map_smul' r p := by
    ext <;> simp

@[simp]
theorem leftGen_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (p : Space) :
    leftGen T p = (0, -(Tᵀ * p.2)) :=
  rfl

@[simp]
theorem rightGen_apply (T : Matrix (Fin 2) (Fin 2) ℂ) (p : Space) :
    rightGen T p = (0, p.2 * Tᵀ) :=
  rfl

/-- **`[L_T, U_{ab}] = -(T U)_{ab}`** for traceless `T`. Source: arXiv:1409.3085v2,
`generators`, line 125. -/
theorem leftGen_comm_U {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.trace = 0) (a b : Fin 2) :
    leftGen T * U a b - U a b * leftGen T = -∑ k, T a k • U k b := by
  have h11 : T 1 1 = -T 0 0 := by
    rw [Matrix.trace_fin_two] at hT
    linear_combination hT
  refine LinearMap.ext fun p ↦ Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  all_goals
    fin_cases a <;> fin_cases b
  all_goals try (fin_cases i <;> fin_cases j)
  all_goals
    simp [ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, h11]
  all_goals ring

/-- **`[R_T, U_{ab}] = (U T)_{ab}`** for traceless `T`. Source: arXiv:1409.3085v2,
`generators`, line 125. -/
theorem rightGen_comm_U {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.trace = 0) (a b : Fin 2) :
    rightGen T * U a b - U a b * rightGen T = ∑ k, T k b • U a k := by
  have h11 : T 1 1 = -T 0 0 := by
    rw [Matrix.trace_fin_two] at hT
    linear_combination hT
  refine LinearMap.ext fun p ↦ Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  all_goals
    fin_cases a <;> fin_cases b
  all_goals try (fin_cases i <;> fin_cases j)
  all_goals
    simp [ε, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, h11]
  all_goals ring

/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The left Casimir `L² = Σ_α L_α²`, `L_α` the left generator of `σ_α / 2`. -/
def casimirL : Module.End ℂ Space :=
  ∑ α, leftGen ((1 / 2 : ℂ) • pauli α) * leftGen ((1 / 2 : ℂ) • pauli α)

/-- The right Casimir `R² = Σ_α R_α²`. -/
def casimirR : Module.End ℂ Space :=
  ∑ α, rightGen ((1 / 2 : ℂ) • pauli α) * rightGen ((1 / 2 : ℂ) • pauli α)

/-- **`L² = j(j+1)`**: `0` on `|0⟩` and `¾` on the states `j = ½`. -/
theorem casimirL_apply (p : Space) : casimirL p = (0, (3 / 4 : ℂ) • p.2) := by
  refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  · simp [casimirL, LinearMap.sum_apply, Prod.fst_sum]
  · fin_cases i <;> fin_cases j <;>
      simp [casimirL, Fin.sum_univ_three, pauli, Matrix.mul_apply,
        Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `R² = j(j+1)` as well. -/
theorem casimirR_apply (p : Space) : casimirR p = (0, (3 / 4 : ℂ) • p.2) := by
  refine Prod.ext ?_ (Matrix.ext fun i j ↦ ?_)
  · simp [casimirR, LinearMap.sum_apply, Prod.fst_sum]
  · fin_cases i <;> fin_cases j <;>
      simp [casimirR, Fin.sum_univ_three, pauli, Matrix.mul_apply,
        Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **`L² = R²`**, the Casimir of the link. Source: arXiv:1503.02312v2, `eq:SU2casimir`. -/
theorem casimirL_eq_casimirR : casimirL = casimirR :=
  LinearMap.ext fun p ↦ by rw [casimirL_apply, casimirR_apply]

/-- The strong-coupling vacuum of the link, `|0⟩`. -/
def vacuum : Space :=
  (1, 0)

/-- `L² |0⟩ = 0`: no electric field. Source: arXiv:1503.02312v2, line 1103. -/
theorem casimirL_vacuum : casimirL vacuum = 0 := by
  rw [casimirL_apply]
  simp [vacuum]

/-- **The strong-coupling energy of an excited link**: `L² U_{ab} |0⟩ = ¾ U_{ab} |0⟩`, with
`¾ = C₂(½)`. Source: arXiv:1503.02312v2, lines 1112–1122. -/
theorem casimirL_U_vacuum (a b : Fin 2) :
    casimirL (U a b vacuum) = (3 / 4 : ℂ) • U a b vacuum := by
  rw [casimirL_apply]
  ext i j <;> simp [vacuum, Matrix.single_apply]

end SU2Half

end LGT

end
