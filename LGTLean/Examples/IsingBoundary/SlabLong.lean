/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabMass

/-!
# Large temporal response forces a large boundary correlation

If a spatial translate of the response has small overlap with the
original, their squared difference is large for every time at which
the mass is large. The single-bond estimate then limits the number
of such times. This argument works for odd and even circumferences.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L

theorem response_difference (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 < τ) (ht' : τ < 1)
    (d : ZMod L) :
    ∑ s : ZMod N, ∑ p : 𝕍, (faceResponse L N w τ s p -
      faceResponse L N w τ s (p + Pi.single 0 d)) ^ 2 ≤
    (L : ℝ) ^ 3 * ((1 + τ) ^ 2 / τ) := by
  let e : ZMod L × (ZMod L × ZMod N) ≃ ZMod N × (𝕍) :=
    { toFun z := (z.2.2, ![z.1, z.2.1])
      invFun z := (z.2 0, z.2 1, z.1)
      left_inv _ := rfl
      right_inv z := Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl) }
  have hc := sum_le_sum (s := univ) fun x _ ↦ slab_infrared (N := N) hw hw' ht ht' x (x + d)
  rw [sum_const, card_univ, nsmul_eq_mul, ZMod.card] at hc
  refine le_trans ?_ (hc.trans_eq (by ring))
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine (sum_congr rfl fun z _ ↦ ?_).le
  have he : (![z.1, z.2.1] : 𝕍) + Pi.single 0 d = ![z.1 + d, z.2.1] := by
    funext i
    fin_cases i <;> simp
  rw [← he]
  rfl

private theorem separation (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    (d : 𝕍) (s : ZMod N) :
    faceMass L N w τ s ^ 2 ≤ (L : ℝ) ^ 2 *
      (∑ p : 𝕍, (faceResponse L N w τ s p - faceResponse L N w τ s (p + d)) ^ 2) +
      2 * (L : ℝ) ^ 4 * faceResponse L N w τ 0 d := by
  let g := faceResponse L N w τ s
  have hc (p) : g p ^ 2 ≤ (g p - g (p + d)) ^ 2 + 2 * faceResponse L N w τ 0 d := by
    have hu : g p * g (p + d) ≤ faceResponse L N w τ 0 d := response_mul hw hw' ht ht' s p d
    linarith only [hu, sq_nonneg (g (p + d))]
  have hh := (sq_sum_le_card_mul_sum_sq (s := univ) (f := g)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ hc p) (Nat.cast_nonneg _))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow] at hh
  unfold g at hh
  exact hh.trans_eq (by ring)

theorem large_face (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 < τ) (ht' : τ < 1)
    {S : ℕ} (hs : S < N) (hs' : 128 * (L : ℝ) ^ 5 * ((1 + τ) ^ 2 / τ) ≤ S)
    (hm : ∀ s ≤ S, 1 / 8 ≤ faceMass L N w τ s) (d : ZMod L) :
    1 / (256 * (L : ℝ) ^ 4) ≤ faceResponse L N w τ 0 (Pi.single 0 d) := by
  let v : 𝕍 := Pi.single 0 d
  let D (s : ZMod N) := ∑ p : 𝕍, (faceResponse L N w τ s p -
      faceResponse L N w τ s (p + v)) ^ 2
  have hu (s : ℕ) (h : s ∈ range S) :
      1 / 64 ≤ (L : ℝ) ^ 2 * D s + 2 * (L : ℝ) ^ 4 * faceResponse L N w τ 0 v := by
    have hl := pow_le_pow_left₀ (by norm_num) (hm s (mem_range.mp h).le) 2
    exact (by norm_num : (1 : ℝ) / 64 ≤ (1 / 8 : ℝ) ^ 2).trans
      (hl.trans (separation (N := N) hw hw' ht.le ht' v s))
  have hd : (∑ i ∈ range S, D i) ≤ (L : ℝ) ^ 3 * ((1 + τ) ^ 2 / τ) := by
    have hi : Set.InjOn (fun i : ℕ ↦ (i : ZMod N)) (range S) := by
      intro i hi j hj he
      have hi' := lt_trans (mem_range.mp hi) hs
      have hj' := lt_trans (mem_range.mp hj) hs
      simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he
    rw [← sum_image hi]
    refine le_trans (sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    exact response_difference hw hw' ht ht' d
  have hh := sum_le_sum hu
  rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_range, nsmul_eq_mul,
    nsmul_eq_mul] at hh
  have hL := NeZero.pos L
  have hS : 0 < (S : ℝ) := lt_of_lt_of_le (by positivity) hs'
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hS
  unfold v at hh
  linarith only [hh, hs', mul_le_mul_of_nonneg_left hd (sq_nonneg (L : ℝ))]

end LGT.Ising.Boundary
