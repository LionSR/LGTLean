/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Power

/-!
# The order of the square of a root of `-1`

Let `z ∈ ℂ` with `z^L = -1`, `L ≥ 1`. In the applications `z` is the eigenvalue of a translation
whose `L`-th power reverses all spins. The order `k` of `z²` divides `L`, and `L/k` is odd.
Moreover `|z - 1| ≥ 2/k`. Hence, if `R |z - 1| < 1`, then `k > 2R`.

It follows that the powers `z², z⁴, …, z^{2M}` are distinct as soon as every divisor `k > 2R` of
`L` with `L/k` odd satisfies `k ≥ M`. If `L` is a power of two or a prime, the only divisor
`k > 1` of `L` with odd cofactor is `L` itself.

## Main results

* `LGT.Winding.exists_period`: the order of `z²`.
* `LGT.Winding.powers_injective_of_period`: distinct even powers.
* `LGT.Winding.eq_of_odd_cofactor`: the cases of a prime and of a power of two.
-/

open Finset

noncomputable section

namespace LGT.Winding

variable {L M : ℕ} {R : ℝ} {z : ℂ}

/-- Let `|z| = 1`, `z^L = -1`, `R ≥ 0` and `R |z - 1| < 1`. Then `z²` is a primitive root of unity
of an order `k` which divides `L`, with `L/k` odd and `k > 2R`. -/
theorem exists_period (hL : 0 < L) (hz : ‖z‖ = 1) (ht : z ^ L = -1)
    (hR : 0 ≤ R) (h : R * ‖z - 1‖ < 1) :
    ∃ k : ℕ, k ∣ L ∧ Odd (L / k) ∧ 2 * R < k ∧ IsPrimitiveRoot (z ^ 2) k := by
  let k := orderOf (z ^ 2)
  have hk : k ∣ L := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, ht]; norm_num)
  have hk' : 0 < k := Nat.pos_of_dvd_of_pos hk hL
  have hp : IsPrimitiveRoot (z ^ 2) k := IsPrimitiveRoot.iff_orderOf.mpr rfl
  have he : z ^ k = -1 := by
    have hs : (z ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one]
    rcases sq_eq_one_iff.mp hs with he | he
    · have h' := ht
      rw [← Nat.mul_div_cancel' hk, pow_mul, he, one_pow] at h'
      norm_num at h'
    exact he
  refine ⟨k, hk, ?_, ?_, hp⟩
  · rcases Nat.even_or_odd (L / k) with heven | hodd
    · rw [← Nat.mul_div_cancel' hk, pow_mul, he, heven.neg_one_pow] at ht
      norm_num at ht
    exact hodd
  have hb : 2 ≤ (k : ℝ) * ‖z - 1‖ := by
    have h' : ‖z ^ k - (1 : ℂ)‖ ≤ (k : ℝ) * ‖z - 1‖ := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
      rw [hm]
      simpa [hz] using norm_pow_sub_pow_le z 1 m
    rw [he, show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num, norm_neg, Complex.norm_ofNat] at h'
    exact h'
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk'
  linarith only [mul_le_mul_of_nonneg_left hb hR, mul_lt_mul_of_pos_left h hk₀]

/-- Let `|z| = 1`, `z^L = -1` and `R |z - 1| < 1`. If every divisor `k > 2R` of `L` with `L/k` odd
satisfies `M ≤ k`, then `z², z⁴, …, z^{2M}` are distinct. -/
theorem powers_injective_of_period (hL : 0 < L) (hz : ‖z‖ = 1) (ht : z ^ L = -1)
    (hR : 0 ≤ R) (h : R * ‖z - 1‖ < 1)
    (hsep : ∀ k : ℕ, k ∣ L → Odd (L / k) → 2 * R < k → M ≤ k) :
    Function.Injective (fun i : Fin M ↦ z ^ (2 * (i.val + 1))) := by
  obtain ⟨k, hk, ho, hk', hp⟩ := exists_period hL hz ht hR h
  have hm := hsep k hk ho hk'
  intro i j he
  simp only [pow_mul, pow_succ] at he
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  exact Fin.ext (hp.pow_inj (i.isLt.trans_le hm) (j.isLt.trans_le hm)
    (mul_right_cancel₀ (pow_ne_zero 2 hz') he))

/-- If `L` is a prime or a power of two, a divisor `k > 1` of `L` with `L/k` odd equals `L`. -/
theorem eq_of_odd_cofactor (hL : Nat.Prime L ∨ ∃ n : ℕ, L = 2 ^ n) {k : ℕ}
    (hk : k ∣ L) (ho : Odd (L / k)) (hk' : 1 < k) : k = L := by
  rcases hL with hL | ⟨n, rfl⟩
  · exact ((Nat.dvd_prime hL).mp hk).resolve_left hk'.ne'
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
  subst k
  rcases hm.eq_or_lt with h | h
  · rw [h]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n from h)
  rw [ht, add_assoc, pow_add, Nat.mul_div_cancel_left _ (by positivity),
    add_comm, pow_succ] at ho
  obtain ⟨k, hk⟩ := ho
  omega

end LGT.Winding
