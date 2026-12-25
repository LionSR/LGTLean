/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolymerSums
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The number of connected families and of configurations of bounded height

* Let the sets `S i`, `i ∈ ι`, have at most `k` elements and let every site belong to at most `d` of
  them. The number of the connected sets of at most `M` indices with a given site in their union is
  at most `(e k d)^M`, `e = exp 1` (`ManyBody.card_connected_le`).
* Let every state `a` of a site have a height `f a`, and let `Σ_a z^{f a} ≤ Z`, `0 < z ≤ 1`. The
  number of the configurations on at most `m` sites of total height at most `H` is at most
  `Z^m / z^H` (`ManyBody.card_height_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

namespace ManyBody

/-- **The number of connected sets of at most `M` indices** whose union contains a given site. -/
theorem card_connected_le {ι E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
    {S : ι → Finset E} {k d : ℕ} (hk1 : 1 ≤ k) (hk : ∀ i, (S i).card ≤ k) (hd1 : 1 ≤ d)
    (hd : ∀ e, (univ.filter fun i ↦ e ∈ S i).card ≤ d) (M : ℕ) (e : E) {𝒬 : Finset (Finset ι)}
    (h𝒬 : ∀ Q ∈ 𝒬, IsConnectedFamily S Q ∧ e ∈ Q.biUnion S ∧ Q.card ≤ M) :
    (𝒬.card : ℝ) ≤ 2 * (Real.exp 1 * k * d) ^ M := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set B : ℝ := Real.exp 1 * k * d with hB
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 hk1') hd1'
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  -- The criterion for the constant weight `1/B`.
  have h1 := sum_connected_prod_le (J := S) (s := univ) (v := fun _ ↦ B⁻¹) (β := 1 / k)
    (fun _ _ ↦ by positivity) (fun e' ↦ by
      calc _ ≤ ∑ i with e' ∈ S i, B⁻¹ * Real.exp 1 := by
            refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (by positivity)
            rw [one_div_mul_eq_div, div_le_one hk0]
            exact_mod_cast hk i
        _ ≤ d * (B⁻¹ * Real.exp 1) := by
            rw [sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hd e'
        _ = 1 / k := by
            rw [hB]
            field_simp) e
  have h2 : Real.exp (1 / (k : ℝ)) - 1 ≤ 2 := by
    have h3 : Real.exp (1 / (k : ℝ)) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 ((div_le_one hk0).2 hk1')
    have h4 := Real.exp_one_lt_d9
    linarith
  have h3 : (𝒬.card : ℝ) * (B ^ M)⁻¹ ≤ 2 := by
    refine le_trans ?_ (h1.trans h2)
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun Q : Finset ι ↦ ∏ _i ∈ Q, B⁻¹) fun Q hQ ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun Q hQ ↦ ?_) fun Q _ _ ↦ by positivity)
    · rw [prod_const, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hB1 (h𝒬 Q hQ).2.2)
    · exact mem_filter.2 ⟨mem_powerset.2 (subset_univ Q), (h𝒬 Q hQ).1, (h𝒬 Q hQ).2.1⟩
  rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3

/-- **The number of configurations of bounded height**, in the state `o` outside a set `J` of at
most `m` sites. -/
theorem card_height_le {E α : Type*} [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]
    {f : α → ℕ} {o : α} {z Z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hZ1 : 1 ≤ Z)
    (hZ : ∑ a, z ^ f a ≤ Z) (hfo : f o = 0) {J : Finset E} {m H : ℕ} (hJ : J.card ≤ m)
    {𝒴 : Finset (E → α)}
    (h𝒴 : ∀ y ∈ 𝒴, (∀ e ∉ J, y e = o) ∧ ∑ e, f (y e) ≤ H) : (𝒴.card : ℝ) ≤ Z ^ m / z ^ H := by
  rw [le_div_iff₀ (by positivity)]
  calc (𝒴.card : ℝ) * z ^ H ≤ ∑ y ∈ 𝒴, z ^ ∑ e, f (y e) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun y hy ↦ pow_le_pow_of_le_one hz.le hz1 (h𝒴 y hy).2
    _ ≤ ∑ y ∈ Fintype.piFinset fun e ↦ if e ∈ J then univ else {o}, z ^ ∑ e, f (y e) := by
        refine sum_le_sum_of_subset_of_nonneg (fun y hy ↦ Fintype.mem_piFinset.2 fun e ↦ ?_)
          fun _ _ _ ↦ by positivity
        split_ifs with he
        · exact mem_univ _
        · exact mem_singleton.2 ((h𝒴 y hy).1 e he)
    _ = ∏ e, ∑ a ∈ if e ∈ J then univ else {o}, z ^ f a := by
        rw [prod_univ_sum]
        exact sum_congr rfl fun y _ ↦ (prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ ∏ e, if e ∈ J then Z else 1 := by
        refine prod_le_prod₀ (fun e _ ↦ sum_nonneg fun a _ ↦ by positivity) fun e _ ↦ ?_
        split_ifs
        · exact hZ
        · simp [hfo]
    _ = Z ^ J.card := by rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter,
        univ_inter]
    _ ≤ Z ^ m := pow_le_pow_right₀ hZ1 hJ

end ManyBody
