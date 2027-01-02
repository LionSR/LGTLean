/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# The decay of block spin correlations over a given time

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. For a normalized eigenvector `v` of `M` with eigenvalue `−E`,
`groundPair L a b i p q = ⟨v, Z_p Z_q v⟩` and `groundTwo L a b i J Φ Ψ = ⟨Φ v, e^{−J (H − E)} Ψ v⟩`,
where `i` is the index of `v`.

Let `b ≥ 0` and `J ≥ 0`, and for a finite set `D` of sites let `S_D = ∑_{p ∈ D} Z_p`. The first
moment `⟨S_D v, (H − E) S_D v⟩` is at most `2b |D|`, because each term of `H` that does not commute
with `S_D` flips one spin of `D`. Since `e^{−x} ≥ 1 − x`, the correlation loses at most `2b J |D|`
over the time `J`:
`∑_{p,q ∈ D} ⟨v, Z_p Z_q v⟩ ≤ ∑_{p,q ∈ D} ⟨Z_p v, e^{−J (H − E)} Z_q v⟩ + 2b J |D|`.

## Main definitions

* `LGT.Ising.Boundary.sumSign`: the sum `S_D` of the spins in `D`.

## Main results

* `LGT.Ising.Boundary.sum_groundPair_le`: the inequality above.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- The sum `∑_{x ∈ D} Z_x` of the spins in a finite set `D` of sites. -/
def sumSign (D : Finset (𝕍)) (U : 𝕌) := ∑ x ∈ D, oneSign x U

omit [NeZero L] in
/-- Flipping the spin at `x` changes the sum over `D` by `±2` if `x ∈ D` and not at all otherwise.
-/
theorem sumSign_flip (D : Finset (𝕍)) (x : 𝕍) (U : 𝕌) :
    (sumSign D U - sumSign D (flipSpin x U)) ^ 2 = if x ∈ D then 4 else 0 := by
  unfold sumSign oneSign
  rw [← sum_sub_distrib]
  by_cases h : x ∈ D
  · rw [ite_eq_left h, sum_eq_single_of_mem x h]
    · rw [flipSpin, Function.update_self, signR_ofAdd_mul]
      rcases GroupElement.sgn_eq (U x) with he | he <;> rw [he] <;> norm_num
    intro y _ hy
    rw [flipSpin, Function.update_of_ne hy, sub_self]
  · rw [ite_eq_right h, sum_eq_zero (fun y hy ↦ ?_), zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [flipSpin, Function.update_of_ne (show y ≠ x from fun he ↦ h (he ▸ hy)), sub_self]

/-- The sum of the pair correlations over `D` is the second moment `‖S_D v‖²` in the eigenvector
`v`. -/
theorem sum_groundPair (D : Finset (𝕍)) (i : 𝕌) :
    ∑ p ∈ D, ∑ q ∈ D, groundPair L a b i p q =
      ∑ U, (sumSign D U * (𝕄).eigenfunction i U) ^ 2 := by
  unfold groundPair
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun U _ ↦ ?_
  simp only [sumSign, oneSign, pairSign, ← sum_mul, ← mul_sum, mul_pow, ← sq]

/-- The sum over `p, q ∈ D` of the two-time correlations is the two-time correlation of `S_D`. -/
theorem sum_groundTwo (D : Finset (𝕍)) (i : 𝕌) (J : ℝ) :
    ∑ p ∈ D, ∑ q ∈ D, groundTwo L a b i J (oneSign p) (oneSign q) =
      groundTwo L a b i J (sumSign D) (sumSign D) := by
  unfold groundTwo
  rw [sum_congr rfl fun _ _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  let v := (𝕄).eigenfunction i
  let c p := (𝕄).realCoefficient (fun U ↦ oneSign p U * v U) j
  have hc : (𝕄).realCoefficient (fun U ↦ sumSign D U * v U) j = ∑ p ∈ D, c p := by
    unfold c Matrix.IsHermitian.realCoefficient sumSign
    rw [sum_comm (s := D)]
    exact sum_congr rfl fun U _ ↦ by rw [← mul_sum, ← sum_mul]
  rw [hc]
  simp only [← mul_sum, ← sum_mul, c, v]

/-- For `b ≥ 0` and `J ≥ 0`, the sum of the equal-time correlations over `D` exceeds the sum of the
correlations at time separation `J` by at most `2b J |D|`. -/
theorem sum_groundPair_le (hb : 0 ≤ b) (D : Finset (𝕍)) (i : 𝕌) {J : ℝ} (hJ : 0 ≤ J) :
    ∑ p ∈ D, ∑ q ∈ D, groundPair L a b i p q ≤
      (∑ p ∈ D, ∑ q ∈ D, groundTwo L a b i J (oneSign p) (oneSign q)) +
        2 * b * J * D.card := by
  rw [sum_groundPair, sum_groundTwo]
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  let f U := sumSign D U * M.eigenfunction i U
  have h₁ := sum_rule_of_le a hb (M.mulVec_eigenfunction i) (sum_eigenfunction_sq a b i)
    (sumSign D) (fun p ↦ if p ∈ D then 4 else 0) fun p U ↦ (sumSign_flip D p U).le
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at h₁
  have h₂ : (∑ U, f U ^ 2) - J * (M.eigenvalues i * ∑ U, f U ^ 2 -
      form (periodicMatrix L a b) f) ≤ groundTwo L a b i J (sumSign D) (sumSign D) := by
    rw [form, M.sum_mul_mulVec, M.sum_sq, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    have he := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (J * (M.eigenvalues j - M.eigenvalues i)))
      (sq_nonneg (M.realCoefficient f j))
    change _ ≤ Real.exp (J * (M.eigenvalues j - M.eigenvalues i)) *
      (M.realCoefficient f j * M.realCoefficient f j)
    linarith only [he]
  unfold f M at h₂
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hJ]

end LGT.Ising.Boundary
