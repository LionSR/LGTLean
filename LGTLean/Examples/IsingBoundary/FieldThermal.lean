/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldTranslation

/-!
# The magnetization at positive temperature and its zero-temperature limit

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`). `fieldDensity L a b u j = L⁻² ⟨v_j, S v_j⟩` is the magnetization per
site in the normalized eigenvector `v_j` of `M_u`.

The thermal expectation of the spin at the origin at inverse temperature `T` is
`tr (Z_0 e^{T M_u}) / tr e^{T M_u}` (`siteThermal L a b u T`). For fixed `L`, real `u` and `b > 0`
it converges, as `T → ∞`, to the magnetization per site in the ground state.

This is the first of the limits in the definition of the residual magnetization [Björnberg,
arXiv:1405.6946v2, equations (1) and (3)]. We work with periodic squares as in [Björnberg and
Grimmett, arXiv:0901.0328v2, equation (6.1)].

## Main definitions

* `LGT.Ising.Boundary.siteThermal`: the thermal expectation of the spin at the origin.

## Main results

* `LGT.Ising.Boundary.tendsto_siteThermal`: the limit `T → ∞`.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b u : ℝ}

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal

private theorem fieldTrace_scaled (hb : 0 < b) {i : 𝕌}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i) (Φ : 𝕌 → ℝ) :
    Tendsto (fun T : ℝ ↦ Real.exp (-(T * (ℍ u).eigenvalues i)) *
      fieldTrace L a b u T Φ spinTotal) atTop
      (𝓝 (∑ U, Φ U * (ℍ u).eigenfunction i U ^ 2)) := by
  let M := (ℍ u)
  let c j := ∑ U, Φ U * M.eigenfunction j U ^ 2
  have he (T : ℝ) : Real.exp (-(T * M.eigenvalues i)) * fieldTrace L a b u T Φ spinTotal =
      ∑ j, Real.exp (-(T * (M.eigenvalues i - M.eigenvalues j))) * c j := by
    rw [fieldTrace, trace]
    simp only [periodicMatrix, Matrix.diag_apply, diagonal_mul, M.exp_smul_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold c
    rw [mul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [show -(T * (M.eigenvalues i - M.eigenvalues j)) =
      -(T * M.eigenvalues i) + T * M.eigenvalues j by ring, Real.exp_add]
    ring
  simp only [he]
  have hl : ∑ j, (if j = i then 1 else 0 : ℝ) * c j = c i := by simp
  change Tendsto _ _ (𝓝 (c i))
  rw [← hl]
  refine tendsto_finsetSum _ fun j _ ↦ Tendsto.mul_const _ ?_
  by_cases hj : j = i
  · subst j
    simp
  rw [ite_eq_right hj]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr (field_simple hb hi j hj)))

/-- The thermal expectation `tr (Z_0 e^{T M_u}) / tr e^{T M_u}` of the spin at the origin in the
longitudinal field `u`, at inverse temperature `T`. -/
def siteThermal (L : ℕ) [NeZero L] (a b u T : ℝ) : ℝ :=
  fieldTrace L a b u T (oneSign 0) spinTotal / fieldTrace L a b u T (fun _ ↦ 1) spinTotal

/-- For `b > 0`, as the inverse temperature tends to infinity the expectation of the spin at the
origin converges to the magnetization per site in the ground state in the field `u`. -/
theorem tendsto_siteThermal (hb : 0 < b) {i : 𝕌}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i) :
    Tendsto (siteThermal L a b u) atTop (𝓝 (fieldDensity L a b u i)) := by
  have hd := fieldTrace_scaled hb hi fun _ ↦ 1
  have hn : ∑ U, 1 * (ℍ u).eigenfunction i U ^ 2 = 1 := by
    simpa only [one_mul, sq, ite_true] using (ℍ u).sum_eigenfunction_mul i i
  rw [hn] at hd
  have hv := (fieldTrace_scaled hb hi (oneSign 0)).div hd one_ne_zero
  rw [div_one, ← field_site hb hi] at hv
  refine hv.congr fun T ↦ ?_
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end LGT.Ising.Boundary
