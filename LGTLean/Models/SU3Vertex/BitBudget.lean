/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RowBound
import LGTLean.Models.SU3Vertex.GroundAlgorithm

/-!
# A bit bound for every entry of a solved segment

Each of p equations costs at most 1 + 6⌈log₂ B⌉ extra bits
in a continuant. Here B is the common input scale. Search
tables have p ≤ 2⌈log₇(d−1)⌉+1 and output tables have p ≤ 3k+1.
No integer bound proportional to the full chain length is
needed at fixed accuracy.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

variable (Q : LoopChain) (n t : ℕ) {l m i : ℕ}

theorem clip_bound (hs : l + m ≤ n) (i : ℕ) (hi : i < m + 1) :
    ((Q.integerChain n t).clip l m i).Bound ((Q.rowScale n t : ℤ) ^ 6) := by
  obtain ⟨ha, hb, hc, hd⟩ := Q.row_bound n t (show l + i ≤ n by omega)
  simp only [IntegerChain.clip, integerChain, Q.compile_eq n t (show l + i ≤ n by omega)]
  refine ⟨?_, hb, hc, ?_⟩
  · simp only
    split <;> [simp; exact ha]
  · simp only
    split <;> [simp; exact hd]

def bitsPerRow := 1 + Nat.clog 2 (Q.rowScale n t) * 6

theorem per_row : 2 * (Q.rowScale n t : ℤ) ^ 6 ≤ (2 : ℤ) ^ (Q.bitsPerRow n t) := by
  rw [bitsPerRow, pow_add, pow_one, pow_mul]
  have hp : (Q.rowScale n t : ℤ) ≤ 2 ^ Nat.clog 2 (Q.rowScale n t) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) _
  gcongr

/-- Bound on the actual table integers, before taking any ratios. -/
theorem table_bound (hs : l + m ≤ n) (hi : i ≤ m + 1) :
    |lookup ((Q.integerChain n t).solve l m).entries i| ≤
      (2 : ℤ) ^ (1 + Q.bitsPerRow n t * (m + 1)) := by
  simp only [IntegerChain.solve, lookup_table _ _ hi]
  refine (bound_coefficient (Q.clip_bound n t hs) hi).trans ?_
  rw [pow_add (2 : ℤ) 1, pow_one, pow_mul]
  gcongr
  exact Q.per_row n t

theorem table_bits (hs : l + m ≤ n) (hi : i ≤ l + m + 1) :
    ((Q.integerChain n t).solve l m).atSite i <
      2 ^ (2 + Q.bitsPerRow n t * (m + 1)) := by
  have hh := Q.table_bound n t hs (show i - l ≤ m + 1 by omega)
  have hh' := (le_abs_self _).trans hh
  change (lookup ((Q.integerChain n t).solve l m).entries (i - l)).toNat < _
  have hx : (lookup ((Q.integerChain n t).solve l m).entries (i - l)).toNat ≤
      2 ^ (1 + Q.bitsPerRow n t * (m + 1)) := by
    rw [Int.toNat_le]
    exact_mod_cast hh'
  exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end LGT.SU3Vertex.LoopChart.LoopChain

end
