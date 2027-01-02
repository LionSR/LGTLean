/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlockShift

/-!
# Flows with disjoint supports on a two-dimensional torus

On the torus `(ℤ/L)²` let `flow n n x ν` be the function on the oriented links whose pairing with
the gradient of a function `s` is the difference of the averages of `s` over the square of side
`n` at `x` and over the adjacent square, translated by `n` steps in the direction `ν`
(`LGT.Block.average_sub_eq`). Its links start in a square of side `2n` at `x`. For `2n ≤ L` we
place such squares on a grid of spacing `2n`, leaving out the remaining strip if `2n` does not
divide `L`. This gives points `x_i`, `i ∈ {1, …, m}²`, with `L ≤ 4nm`, such that the flows at
different `x_i` have disjoint supports.

## Main results

* `LGT.Block.exists_packed_flows`: the points `x_i`.
-/

open Finset

noncomputable section

namespace LGT.Block

variable {L n : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "ℰ" => (Fin 2 → ZMod L) × Fin 2

private theorem coefficient_witness {x p : 𝕍} (hp : coefficient n x p ≠ 0) :
    ∃ i < n, ∃ j < n, shift x i j = p := by
  by_contra! h
  apply hp
  unfold coefficient
  have he (i) (hi : i ∈ range n) :
      ∑ j ∈ range n, (if shift x i j = p then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun j hj ↦ ite_eq_right (h i (mem_range.mp hi) j (mem_range.mp hj))
  rw [sum_eq_zero he, mul_zero]

private theorem flow_witness {x : 𝕍} {ν : Fin 2} {e : ℰ} (hp : flow n n x ν e ≠ 0)
    (μ : Fin 2) : ∃ t < 2 * n, e.1 μ = x μ + (t : ZMod L) := by
  unfold flow at hp
  split_ifs at hp with he
  · obtain ⟨k, hk, h⟩ := exists_ne_zero_of_sum_ne_zero hp
    obtain ⟨i, hi, j, hj, hp⟩ := coefficient_witness h
    have hu := mem_range.mp hk
    have h' : e.1 μ = x μ + ((Pi.single ν (k : ZMod L) : 𝕍) μ +
        (![i, j] : Fin 2 → ZMod L) μ) := by
      rw [← hp, shift, Pi.add_apply, Pi.add_apply, add_assoc]
    rw [h']
    by_cases hμ : μ = ν
    · rw [← hμ, Pi.single_eq_same]
      fin_cases μ
      · exact ⟨k + i, by omega, by simp⟩
      exact ⟨k + j, by omega, by simp⟩
    rw [Pi.single_eq_of_ne hμ, zero_add]
    fin_cases μ
    · exact ⟨i, by omega, by simp⟩
    exact ⟨j, by omega, by simp⟩
  exact absurd rfl hp

/-- Let `n ≥ 1` and `2n ≤ L`. There are `m ≥ 1` with `L ≤ 4nm` and points `x_i ∈ (ℤ/L)²`,
`i ∈ {1, …, m}²`, with coordinates at most `L - 2n`, such that no link lies in the supports of
`flow n n x_i ν` and `flow n n x_j ν` for `i ≠ j`. -/
theorem exists_packed_flows (hn : 0 < n) (hL : 2 * n ≤ L) (ν : Fin 2) :
    ∃ (m : ℕ) (x : (Fin 2 → Fin m) → 𝕍),
      0 < m ∧ L ≤ 4 * n * m ∧
      (∀ i μ, (x i μ).val + 2 * n ≤ L) ∧
      ∀ i j e, flow n n (x i) ν e ≠ 0 → flow n n (x j) ν e ≠ 0 → i = j := by
  let m := L / (2 * n)
  have hm : 0 < m := Nat.div_pos hL (by omega)
  have hm' : 2 * n * m ≤ L := Nat.mul_div_le _ _
  let f (i : Fin 2 → Fin m) (μ) := 2 * n * (i μ).val
  let x (i : Fin 2 → Fin m) : 𝕍 := fun μ ↦ (f i μ : ZMod L)
  have hf (i μ) : f i μ + 2 * n ≤ L := by
    unfold f
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (i μ).isLt).trans hm'
  have hx (i μ) : (x i μ).val = f i μ :=
    ZMod.val_natCast_of_lt (by have := hf i μ; omega)
  have he (i : Fin 2 → Fin m) (e : ℰ) (h : flow n n (x i) ν e ≠ 0) (μ : Fin 2) :
      f i μ ≤ (e.1 μ).val ∧ (e.1 μ).val < f i μ + 2 * n := by
    obtain ⟨t, ht, he⟩ := flow_witness h μ
    have hb : f i μ + t < L := by have := hf i μ; omega
    change e.1 μ = (f i μ : ZMod L) + t at he
    rw [he, ← Nat.cast_add, ZMod.val_natCast_of_lt hb]
    omega
  refine ⟨m, x, hm, ?_, fun i μ ↦ by rw [hx]; exact hf i μ, ?_⟩
  · have hh : L < 2 * n * (m + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (show L / (2 * n) < m + 1
        from Nat.lt_succ_self _)
    have h : m + 1 ≤ 2 * m := by omega
    exact hh.le.trans ((Nat.mul_le_mul_left _ h).trans_eq (by ring))
  intro i j e hi hj
  funext μ
  apply Fin.ext
  have h₁ := he i e hi μ
  have h₂ := he j e hj μ
  apply le_antisymm
  · by_contra! h
    have h' := Nat.mul_le_mul_left (2 * n) (show (j μ).val + 1 ≤ (i μ).val from h)
    rw [Nat.mul_succ] at h'
    unfold f at h₁ h₂
    omega
  by_contra! h
  have h' := Nat.mul_le_mul_left (2 * n) (show (i μ).val + 1 ≤ (j μ).val from h)
  rw [Nat.mul_succ] at h'
  unfold f at h₁ h₂
  omega

end LGT.Block
