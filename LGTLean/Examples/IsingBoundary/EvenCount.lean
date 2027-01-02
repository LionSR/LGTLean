/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.PairFrame
import LGTLean.Examples.IsingBoundary.EvenResolution

/-!
# Counting even states of low energy from a two-time correlation

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. For a normalized ground state `v` with energy `E₀`,
`groundPair L a b i x y = ⟨v, Z_x Z_y v⟩` is the equal-time correlation and
`groundTwo L a b i J Φ Ψ = ⟨Φ v, e^{−J (H − E₀)} Ψ v⟩` is the correlation at imaginary time
separation `J`, where `i` is the index of `v` in the eigenbasis of `M`. `IsEvenResolution a b v e`
says that `v_1, …, v_m` is an orthonormal basis of the functions that are even under the flip of all
spins, with `M v_j = e_j v_j`.

Let `n = L²`, let `S = ∑_y ⟨v, Z_0 Z_y v⟩` be the row sum of the equal-time correlations,
`K = ⟨Z_p v, e^{−J (H − E₀)} Z_q v⟩` a two-time correlation at a separation `J ≥ 1`, and `N` the
number of even eigenstates `v_j` with energy at most `E₀ + g`, including the ground state. Then

    n (K² − exp (−gJ)) ≤ N S.

By Griffiths' second inequality `K²` is at most the two-time autocorrelation of `Z_x Z_y` for
suitable pairs. For a fixed `x`, summed over `y`, the states of energy at most `E₀ + g` contribute
at most `N S` to these autocorrelations by Schur's test, and the others at most `n exp (−gJ)`.

## Main results

* `LGT.Ising.Boundary.IsEvenResolution.sum_auto_le`: the bound on the sum of autocorrelations.
* `LGT.Ising.Boundary.IsEvenResolution.count_pair`: the counting inequality.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b g : ℝ} {m J : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `∑_j c_j² = 1`, `e_j ≤ Λ` and `t ≥ 0`. Then `∑_j e^{t (e_j − Λ)} c_j²` is at most the sum of
`c_j²` over the `j` with `e_j ≥ Λ − g`, plus `e^{−g t}`. -/
theorem spectral_upper {Λ t : ℝ} (e c : Fin m → ℝ)
    (ht : 0 ≤ t) (he : ∀ j, e j ≤ Λ) (hc : ∑ j, c j ^ 2 = 1) :
    ∑ j, Real.exp (t * (e j - Λ)) * c j ^ 2 ≤
      (∑ j ∈ univ.filter (fun j ↦ Λ - g ≤ e j), c j ^ 2) + Real.exp (-(g * t)) := by
  calc
    _ ≤ (∑ j ∈ univ.filter (fun j ↦ Λ - g ≤ e j), c j ^ 2) +
        Real.exp (-(g * t)) * ∑ j, c j ^ 2 := by
      rw [sum_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      split_ifs with hj
      · have h : Real.exp (t * (e j - Λ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (he j)))
        exact (mul_le_of_le_one_left (sq_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      rw [zero_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left (not_le.mp hj).le ht]
    _ = _ := by rw [hc, mul_one]

namespace IsEvenResolution

variable {v : Fin m → ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ}
  {e : Fin m → ℝ} (h : IsEvenResolution a b v e)
  {i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)}

include h in
/-- The eigenvalues of `M` on even functions are at most its largest eigenvalue. -/
theorem level_le (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) (j : Fin m) :
    e j ≤ (𝕄).eigenvalues i := by
  obtain ⟨k, hk⟩ : ∃ k, (𝕄).realCoefficient (v j) k ≠ 0 := by
    by_contra! hz
    have hu := (𝕄).sum_sq (v j)
    simp only [sq, h.orthogonal, hz, mul_zero, sum_const_zero] at hu
    exact one_ne_zero hu
  rw [← coeff_eigenvalue (𝕄) (h.eigen j) k hk]
  exact hi _

include h in
/-- For `b > 0`, at most one vector of the even eigenbasis belongs to the largest eigenvalue of `M`.
-/
theorem top_card_le (hb : 0 < b) (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    (univ.filter fun j ↦ (𝕄).eigenvalues i ≤ e j).card ≤ 1 := by
  let c j := (𝕄).realCoefficient (v j) i
  have hc (j) (hj : (𝕄).eigenvalues i ≤ e j) (U) :
      v j U = c j * (𝕄).eigenfunction i U := by
    refine (𝕄).eq_of_le_energy (twistedMatrix_top _ a hb hi).1 ?_ U
    rw [h.eigen]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [mul_left_comm _ (e j), ← sq]
    exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
  have hc' (j) (hj : (𝕄).eigenvalues i ≤ e j) : c j ≠ 0 := by
    intro hz
    have hs := h.orthogonal j j
    simp [hc j hj, hz] at hs
  refine card_le_one.mpr fun j hj k hk ↦ ?_
  replace hj := (mem_filter.mp hj).2
  replace hk := (mem_filter.mp hk).2
  by_contra hjk
  have ho := h.orthogonal j k
  rw [ite_eq_right hjk] at ho
  have he : c j * c k * ∑ U, (𝕄).eigenfunction i U ^ 2 = 0 := by
    rw [mul_sum, ← ho]
    exact sum_congr rfl fun U _ ↦ by rw [hc j hj, hc k hk]; ring
  rw [sum_eigenfunction_sq, mul_one] at he
  exact mul_ne_zero (hc' j hj) (hc' k hk) he

include h in
/-- For `b > 0` and `t ≥ 0`, the autocorrelation of `Z_x Z_y` in the ground state `v` at time
separation `t` is at most the sum of `⟨Z_x Z_y v, v_j⟩²` over the even states `v_j` with energy at
most `E₀ + g`, plus `e^{−g t}`. -/
theorem auto_le (hb : 0 < b) (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (t : ℝ) (ht : 0 ≤ t) (g : ℝ) (x y : 𝕍) :
    groundTwo L a b i t (pairSign x y) (pairSign x y) ≤
      (∑ j ∈ univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j),
        (∑ U, pairSign x y U * (𝕄).eigenfunction i U * v j U) ^ 2) +
      Real.exp (-(g * t)) := by
  let f U := pairSign x y U * (𝕄).eigenfunction i U
  have hf (U) : f (flipAll U) = f U := by
    unfold f
    rw [pairSign_flipAll, (twistedMatrix_top _ a hb hi).2]
  have hw := weighted_coeff (𝕄) (fun z ↦ Real.exp (t * (z - (𝕄).eigenvalues i))) v e
    h.eigen f (h.expand f hf)
  unfold groundTwo
  simp only [← sq]
  refine le_trans hw.le (spectral_upper _ (fun j ↦ ∑ U, f U * v j U) ht (h.level_le hi) ?_)
  have hu := weighted_coeff (𝕄) (fun _ ↦ 1) v e h.eigen f (h.expand f hf)
  simp only [one_mul, ← (𝕄).sum_sq] at hu
  rw [← hu]
  simp only [f, mul_pow, sq_pairSign, one_mul]
  exact sum_eigenfunction_sq a b i

include h in
/-- For `a ≥ 0`, `b > 0`, `t ≥ 0` and a site `x`, the sum over `y` of the autocorrelations of
`Z_x Z_y` at time separation `t` is at most `N S + L² e^{−g t}`, where `N` is the number of even
states with energy at most `E₀ + g` and `S = ∑_y ⟨v, Z_0 Z_y v⟩`. -/
theorem sum_auto_le (ha : 0 ≤ a) (hb : 0 < b)
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (t : ℝ) (ht : 0 ≤ t) (g : ℝ) (x : 𝕍) :
    ∑ y, groundTwo L a b i t (pairSign x y) (pairSign x y) ≤
      ((univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card : ℝ) *
        (∑ y, groundPair L a b i 0 y) + (L : ℝ) ^ 2 * Real.exp (-(g * t)) := by
  refine (sum_le_sum (s := univ) (fun y _ ↦ h.auto_le hb hi t ht g x y)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow, sum_comm]
  apply add_le_add_left
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ ↦ pair_frame ha hb hi x (v j) ?_
  simpa [sq] using h.orthogonal j j

variable (a b) in
private theorem mixed_le (t : ℝ)
    (i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2))
    (Φ Ψ : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ) :
    2 * groundTwo L a b i t Φ Ψ ≤ groundTwo L a b i t Φ Φ + groundTwo L a b i t Ψ Ψ := by
  unfold groundTwo
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  nlinarith only [sq_nonneg ((𝕄).realCoefficient (fun U ↦ Φ U * (𝕄).eigenfunction i U) j -
    (𝕄).realCoefficient (fun U ↦ Ψ U * (𝕄).eigenfunction i U) j)]

include h in
/-- **Counting inequality.** Let `a ≥ 0`, `b > 0` and `J ≥ 1`. For the correlation `K` of `Z_p` and
`Z_q` in the ground state at time separation `J`, `L² (K² − e^{−gJ}) ≤ N S`, where `N` is the number
of even states with energy at most `E₀ + g`, and `S = ∑_y ⟨v, Z_0 Z_y v⟩`. -/
theorem count_pair (ha : 0 ≤ a) (hb : 0 < b)
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (g : ℝ) (p q : 𝕍) :
    (L : ℝ) ^ 2 * (groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 - Real.exp (-(g * J))) ≤
      ((univ.filter (fun j ↦ (𝕄).eigenvalues i - g ≤ e j)).card : ℝ) *
        (∑ y, groundPair L a b i 0 y) := by
  rw [groundTwo_shift hb hi hJ]
  let d := q - p
  let G x y := groundTwo L a b i J (pairSign x y) (pairSign x y)
  have he (y) := (mul_le_mul_of_nonneg_left (sq_groundTwo_le ha hb hi hJ d 0 y)
    (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mixed_le a b J i (pairSign 0 y) (pairSign (d + 0) (d + y)))
  have hh := sum_le_sum (s := univ) (fun y _ ↦ he y)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, Nat.cast_pow] at hh
  have hd : ∑ y, G (d + 0) (d + y) = ∑ y, G (d + 0) y :=
    Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ ↦ rfl
  change _ ≤ (∑ y, G 0 y) + ∑ y, G (d + 0) (d + y) at hh
  rw [hd] at hh
  have hu := add_le_add (h.sum_auto_le ha hb hi J (Nat.cast_nonneg J) g 0)
    (h.sum_auto_le ha hb hi J (Nat.cast_nonneg J) g (d + 0))
  unfold G d at hh
  linarith only [hh.trans hu]

end IsEvenResolution

end LGT.Ising.Boundary
