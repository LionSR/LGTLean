/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldPositive
import LGTLean.Examples.IsingBoundary.FieldSquare

/-!
# The lowest energies of periodic squares of consecutive widths

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`).

For `a, u ≥ 0`, `b > 0` and `L ≤ N ≤ L + 1`, the largest eigenvalues of `M_u` on the squares of
widths `L` and `N` differ by at most `6L (4a + u)`. A positive eigenvector on the smaller square,
regarded as a function of the configurations on the larger one that ignores the additional spins, is
an approximate eigenvector: the flips act in the same way, since flipping an additional spin changes
nothing, and the diagonal energies differ by at most `6L (4a + u)`. This allows one to pass from
squares of arbitrary width to squares of odd width.

## Main results

* `LGT.Ising.Boundary.field_top_distance`: the bound in a field `u ≥ 0`.
* `LGT.Ising.Boundary.zero_top_distance`: the bound `6L · 4a` at zero field.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L N : ℕ} [NeZero L] [NeZero N] {a b u : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕎" => Fin 2 → ZMod N
local notation "ℤ₂" => Multiplicative (ZMod 2)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕐" => (Fin 2 → ZMod N) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal
local notation "𝕄'" => isHermitian_twistedMatrix (l := N) (fun _ ↦ 1) a b
local notation "ℍ'" => isHermitian_addField (𝕄') spinTotal

/-- Let `e` be an injection of sites and let `f` depend only on the spins in its image. The sum over
all sites of the differences `f(U) − f(U with one spin flipped)` has contributions from the image of
`e` only. -/
theorem flip_sum (e : (𝕍) ↪ (𝕎)) (f : 𝕌 → ℝ) (U : 𝕐) :
    ∑ y, (f (U ∘ e) - f (flipSpin y U ∘ e)) =
      ∑ x, (f (U ∘ e) - f (flipSpin x (U ∘ e))) := by
  rw [← sum_subset (subset_univ (univ.image e)) (fun y _ hy ↦ ?_),
    sum_image e.injective.injOn]
  · refine sum_congr rfl fun x _ ↦ congrArg (fun V ↦ f (U ∘ e) - f V) ?_
    funext p
    by_cases h : p = x
    · subst p
      simp only [Function.comp_apply, flipSpin, Function.update_self]
    simp only [Function.comp_apply, flipSpin, Function.update_of_ne (e.injective.ne h),
      Function.update_of_ne h]
  · apply sub_eq_zero.mpr
    apply congrArg f
    funext p
    have hh : e p ≠ y := fun he ↦ hy (mem_image.mpr ⟨p, mem_univ _, he⟩)
    simp only [Function.comp_apply, flipSpin, Function.update_of_ne hh]

/-- The action of the matrix in a field: `(M_u f)(U) = −b ∑_p (f(U) − f(U with the spin at p
flipped)) + W(U) f(U)`, where `W = isingPotential (fun _ ↦ 1) a + u * spinTotal` is the diagonal
energy. -/
theorem field_action (a b u : ℝ) (f : 𝕌 → ℝ) (U : 𝕌) :
    (addField (periodicMatrix L a b) spinTotal u *ᵥ f) U =
      -(b * ∑ p, (f U - f (flipSpin p U))) +
      (isingPotential (fun _ ↦ 1) a U + u * spinTotal U) * f U := by
  rw [addField, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    periodicMatrix, twistedMatrix_mulVec_real, mulVec_diagonal]
  ring

/-- For `a, u ≥ 0`, `b > 0` and `L ≤ N ≤ L + 1`, the largest eigenvalues of the matrix in the field
`u` on the squares of widths `L` and `N` differ by at most `6L (4a + u)`. -/
theorem field_top_distance (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 ≤ u)
    (h : L ≤ N) (hn : N ≤ L + 1) {i : 𝕌} {j : 𝕐}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i)
    (hj : ∀ k, (ℍ' u).eigenvalues k ≤ (ℍ' u).eigenvalues j) :
    |(ℍ' u).eigenvalues j - (ℍ u).eigenvalues i| ≤ 6 * L * (4 * a + u) := by
  obtain ⟨f, hf, he⟩ := field_positive hb hi
  obtain ⟨g, hg, he'⟩ := field_positive hb hj
  let e := squareInclusion h
  refine positive_comparison (ℍ' u) (f := fun U ↦ f (U ∘ e)) (fun _ ↦ hf _) hg he' ?_
  intro U
  have hh := congrFun he (U ∘ e)
  rw [field_action, Pi.smul_apply, smul_eq_mul] at hh
  change |(addField (periodicMatrix N a b) spinTotal u *ᵥ fun V ↦ f (V ∘ e)) U -
    (ℍ u).eigenvalues i * f (U ∘ e)| ≤ _
  rw [field_action, flip_sum, ← hh, add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (hf _)]
  exact mul_le_mul_of_nonneg_right (square_energy_bound h hn ha hu U) (hf _).le

/-- The eigenvalues of the matrix in the field `u = 0` are those of `M`. -/
theorem field_zero_eq (a b : ℝ) (i : 𝕌) :
    (isHermitian_addField (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b)
      spinTotal 0).eigenvalues i =
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i := by
  simp only [addField, zero_smul, add_zero]

/-- For `a ≥ 0`, `b > 0` and `L ≤ N ≤ L + 1`, the largest eigenvalues of `M` on the squares of
widths `L` and `N` differ by at most `24 a L`. -/
theorem zero_top_distance (ha : 0 ≤ a) (hb : 0 < b) (h : L ≤ N) (hn : N ≤ L + 1)
    {i : 𝕌} {j : 𝕐} (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i)
    (hj : ∀ k, (𝕄').eigenvalues k ≤ (𝕄').eigenvalues j) :
    |(𝕄').eigenvalues j - (𝕄).eigenvalues i| ≤ 6 * L * (4 * a) := by
  have hi' : ∀ k, (ℍ 0).eigenvalues k ≤ (ℍ 0).eigenvalues i := by
    simpa only [field_zero_eq] using hi
  have hj' : ∀ k, (ℍ' 0).eigenvalues k ≤ (ℍ' 0).eigenvalues j := by
    simpa only [field_zero_eq] using hj
  simpa only [field_zero_eq, add_zero] using field_top_distance ha hb le_rfl h hn hi' hj'

end LGT.Ising.Boundary
