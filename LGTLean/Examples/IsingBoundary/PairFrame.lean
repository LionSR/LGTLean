/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockClosing

/-!
# The total overlap of a state with two-spin states

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. For a normalized ground state `v` with energy `E₀`,
`groundPair L a b i x y = ⟨v, Z_x Z_y v⟩` is the equal-time correlation, where `i` is the index of
`v` in the eigenbasis of `M`.

Let `a ≥ 0` and `b > 0`, and fix a site `x`. The states `Z_x Z_y v`, for all sites `y`, have the
Gram matrix `⟨Z_x Z_y v, Z_x Z_z v⟩ = ⟨v, Z_y Z_z v⟩`, whose entries are nonnegative and whose row
sums do not depend on the row, by translation invariance. Let `S = ∑_y ⟨v, Z_0 Z_y v⟩` be this row
sum. By Schur's test `∑_y ⟨Z_x Z_y v, f⟩² ≤ S` for every normalized function `f`. No estimate on
correlations of four spins is used.

## Main results

* `LGT.Ising.Boundary.sum_inner_sq_le_abs_row`: Schur's test for a finite family of vectors.
* `LGT.Ising.Boundary.pair_row_spinTotal`: `L² S` is the second moment of the total spin.
* `LGT.Ising.Boundary.pair_frame`: the bound on the overlaps.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

/-- **Schur's test.** Let `v_y` be finitely many real vectors with `∑_z |⟨v_y, v_z⟩| ≤ S` for every
`y`, and let `f` have norm one. Then `∑_y ⟨v_y, f⟩² ≤ S`. -/
theorem sum_inner_sq_le_abs_row {Y I : Type*} [Fintype Y] [Nonempty Y] [Fintype I]
    (v : Y → I → ℝ) (f : I → ℝ) (S : ℝ)
    (hf : ∑ i, f i ^ 2 = 1)
    (hs : ∀ y, ∑ z, |∑ i, v y i * v z i| ≤ S) :
    ∑ y, (∑ i, v y i * f i) ^ 2 ≤ S := by
  let c y := ∑ i, v y i * f i
  let g i := ∑ y, c y * v y i
  have he : ∑ y, c y ^ 2 = ∑ i, g i * f i := by
    simp only [g, sum_mul]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun y _ ↦ by rw [sq]; simp only [mul_assoc, ← mul_sum]; rfl
  have hq : (∑ y, c y ^ 2) ^ 2 ≤ ∑ i, g i ^ 2 := by
    rw [he]
    simpa only [hf, mul_one] using sum_mul_sq_le_sq_mul_sq univ g f
  let G y z := ∑ i, v y i * v z i
  have hsym (y z) : G y z = G z y :=
    sum_congr rfl fun i _ ↦ mul_comm _ _
  have hx : ∑ i, g i ^ 2 = ∑ y, ∑ z, c y * c z * G y z := by
    simp only [g, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ ↦ by
      unfold G
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
  have hu : ∑ y, ∑ z, c y * c z * G y z ≤ (∑ y, c y ^ 2) * S := by
    have hu' (y z) : c y * c z * G y z ≤
        (c y ^ 2 * |G y z| + c z ^ 2 * |G z y|) / 2 := by
      rw [hsym z y]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      linarith only [mul_nonneg (sq_nonneg (|c y| - |c z|)) (abs_nonneg (G y z)),
        congrArg (· * |G y z|) (sq_abs (c y)), congrArg (· * |G y z|) (sq_abs (c z))]
    refine (sum_le_sum (s := univ) fun y _ ↦
      sum_le_sum (s := univ) fun z _ ↦ hu' y z).trans ?_
    simp only [← sum_div, sum_add_distrib]
    rw [sum_comm (f := fun y z ↦ c z ^ 2 * |G z y|)]
    simp only [← mul_sum, G, add_self_div_two, sum_mul]
    refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hs y) (sq_nonneg _)
  rw [hx] at hq
  have h := hq.trans hu
  by_cases hp : 0 < ∑ y, c y ^ 2
  · rw [sq] at h
    exact (mul_le_mul_iff_right₀ hp).mp h
  · have hS : 0 ≤ S := by
      obtain ⟨y⟩ := ‹Nonempty Y›
      exact (sum_nonneg (fun _ _ ↦ abs_nonneg _)).trans (hs y)
    exact (not_lt.mp hp).trans hS

variable {L : ℕ} [NeZero L] {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- For `b > 0` the sum over `y` of the ground state correlations `⟨v, Z_x Z_y v⟩` does not depend
on `x`. -/
theorem pair_row (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) (x : 𝕍) :
    ∑ y, groundPair L a b i x y = ∑ y, groundPair L a b i 0 y := by
  refine Eq.symm (Fintype.sum_equiv (Equiv.addRight x) _ _ fun y ↦ ?_)
  simpa only [Equiv.coe_addRight, zero_add] using
    (groundPair_symm hb hi (Equiv.addRight x) (isingPotential_add a x) 0 y).symm

/-- For `b > 0`, `L²` times the row sum `∑_y ⟨v, Z_0 Z_y v⟩` is the second moment `‖(∑_x Z_x) v‖²`
of the total spin in the ground state. -/
theorem pair_row_spinTotal (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    (L : ℝ) ^ 2 * ∑ y, groundPair L a b i 0 y =
      ∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2 := by
  have h := sum_groundPair (a := a) (b := b) univ i
  simp only [pair_row hb hi, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow] at h
  exact h

/-- For `a ≥ 0`, `b > 0`, a ground state `v`, a site `x` and a normalized function `f`, the sum over
`y` of `⟨Z_x Z_y v, f⟩²` is at most the row sum `∑_y ⟨v, Z_0 Z_y v⟩`. -/
theorem pair_frame (ha : 0 ≤ a) (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (x : 𝕍) (f : 𝕌 → ℝ) (hf : ∑ U, f U ^ 2 = 1) :
    ∑ y, (∑ U, pairSign x y U * (𝕄).eigenfunction i U * f U) ^ 2 ≤
      ∑ y, groundPair L a b i 0 y := by
  let v y U := pairSign x y U * (𝕄).eigenfunction i U
  have he (y z) : ∑ U, v y U * v z U = groundPair L a b i y z := by
    refine sum_congr rfl fun U _ ↦ ?_
    unfold v pairSign
    rcases GroupElement.sgn_eq (U x) with h | h <;> rw [h] <;> ring
  exact sum_inner_sq_le_abs_row v f _ hf fun y ↦ by
    simp only [he, abs_of_nonneg (groundPair_nonneg ha hb hi _ _), pair_row hb hi, le_refl]

end LGT.Ising.Boundary
