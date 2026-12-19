/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Int.CardIntervalMod
import LGTLean.Reduction.FermionElimination.TorusMesons

/-!
# Elimination of fermionic matter: strings that wrap around the torus

The transformed strings of `LGTLean/Reduction/FermionElimination/TorusMesons.lean` are stated
for straight strings of `1 ≤ N < L` links, which do not wrap around the `L × L` torus. Here the
strings to the right and up have any length `N ≥ 1`: they may cross the seam, close (`N = L`) or
wind several times around the torus, passing links more than once. The general transformation
of a string (`LGT.FermionElimination.Setup.globalConj_string`) needs no injectivity, and only the
number of crossings of sign factors changes: the sign factor of the link `j` contains the link to
the left of its start, which is the link `i` of the string for every `i < j` with `i ≡ j - 1`
modulo `L`, so there are `(N - 1) + ∑_{t < N - 1} ⌊t / L⌋` crossings. The coefficient is

`-i^N (-1)^{∑_{t < N - 1} ⌊t / L⌋}`,

which is the bulk value `-i^N` for `N ≤ L + 1`, and the sign factors `ξ_𝓜` and
`∏_j P_{left j} P_{ver j}` are those of the strings that do not wrap.

The closed strings around the torus, the Wilson loops of the `L` links of a row or a column,
have the coefficient `-i^L`, unlike the contractible plaquettes with coefficient `1`, and the sign
factor of the links of the loop and the links up from the row (to the left of the column).

The source does not discuss periodic boundary conditions (it mentions the torus only for the
topological sectors of line 446); the statements are an extension, recorded in
`docs/paper-gaps/zc18_bulk_sign_factors.tex`, paragraph "The torus".

## Main results

* `LGT.FermionElimination.torusOrder_crossings_hor`,
  `LGT.FermionElimination.torusOrder_crossings_vert` — the crossings of a string of any length.
* `LGT.FermionElimination.Setup.globalConj_torusWrapMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusWrapVertMeson` — the transformed strings to the
  right and up of any length.
* `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_hor`,
  `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_vert` — the transformed Wilson loops
  around the torus.
-/

open Matrix Finset

noncomputable section

namespace LGT

/-- Among `0, …, t` there are `⌊t / L⌋ + 1` numbers congruent to `t` modulo `L`. -/
private theorem card_filter_natCast_eq {L : ℕ} [NeZero L] (t : ℕ) :
    #{i ∈ range (t + 1) | ((i : ℕ) : ZMod L) = t} = t / L + 1 := by
  have hL : 0 < L := NeZero.pos L
  rw [Finset.filter_congr (fun i _ ↦ ZMod.natCast_eq_natCast_iff i t L),
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hL, Nat.succ_div]
  by_cases h : L ∣ t + 1
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · have hd := Nat.div_add_mod t L
    have hlt : t % L + 1 < L := by
      have := Nat.mod_lt t hL
      refine lt_of_le_of_ne this fun he ↦ h ⟨t / L + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      linarith
    have h1 : (t + 1) % L = t % L + 1 := by
      rw [show t + 1 = (t % L + 1) + L * (t / L) by linarith, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt]
    simp [h, h1]

namespace FermionElimination

variable {L : ℕ} [Fact (1 < L)]

/-- The sum over `j < N` of the number of `i < j` with `i ≡ j - 1` modulo `L`. -/
private theorem sum_crossings_wrap (N : ℕ) {f : ℕ → ℕ}
    (hf : ∀ j, f j = #{i ∈ range j | ((i : ℕ) : ZMod L) = (j : ZMod L) - 1}) :
    ∑ j ∈ range N, f j = N - 1 + ∑ t ∈ range (N - 1), t / L := by
  have : NeZero L := ⟨by have := (Fact.out : 1 < L); omega⟩
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [hf, Nat.cast_succ, add_sub_cancel_right, card_filter_natCast_eq, range_zero,
      filter_empty, card_empty, add_zero, Nat.add_sub_cancel, sum_add_distrib, sum_const,
      card_range, smul_eq_mul, mul_one]
    omega

/-- **The crossings of a horizontal string on the torus**: for the string of `N` links to the right
from `(a, b)`, the link `j` meets the earlier link `i` in its sign factor when `i ≡ j - 1` modulo
`L` (the left link at its start), so the number of crossings is
`(N - 1) + ∑_{t < N - 1} ⌊t / L⌋`. For `N ≤ L + 1` it is `N - 1`. Source: arXiv:1805.05347,
`sgnfactors` (lines 244–255). -/
theorem torusOrder_crossings_hor (a b : ZMod L) (N : ℕ) :
    crossings (fun j : ℕ ↦ (((a + j, b), false) : (ZMod L × ZMod L) × Bool))
      (fun j ↦ (torusOrder L).xiLinks ((a + j, b), false)) N =
      N - 1 + ∑ t ∈ range (N - 1), t / L := by
  refine sum_crossings_wrap N fun j ↦ ?_
  beta_reduce
  rw [torusOrder_xiLinks_hor, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [torusXiHor, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.true_eq_false, and_false, ite_false, and_true, zero_add, add_zero]
  congr 1
  rw [add_sub_assoc, add_right_inj]
  exact propext eq_comm

/-- **The crossings of a vertical string on the torus**: for the string of `N` links up from
`(a, b)`, the number of crossings is `(N - 1) + ∑_{t < N - 1} ⌊t / L⌋`, as for the horizontal
strings, the link `j` meeting the earlier link `i` when `i ≡ j - 1` modulo `L` (the lower link at
its start). Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem torusOrder_crossings_vert (a b : ZMod L) (N : ℕ) :
    crossings (fun j : ℕ ↦ (((a, b + j), true) : (ZMod L × ZMod L) × Bool))
      (fun j ↦ (torusOrder L).xiLinks ((a, b + j), true)) N =
      N - 1 + ∑ t ∈ range (N - 1), t / L := by
  refine sum_crossings_wrap N fun j ↦ ?_
  beta_reduce
  rw [torusOrder_xiLinks_vert, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [torusXiVert, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, true_and, and_true, zero_add,
    add_zero]
  congr 1
  rw [add_sub_assoc, add_right_inj]
  exact propext eq_comm

/-- `(-1)^(M + s) (-i)^(M + 1) = -i^(M + 1) (-1)^s`. -/
private theorem neg_one_pow_mul_neg_I_pow (M s : ℕ) :
    (-1 : ℂ) ^ (M + s) * (-Complex.I) ^ (M + 1) = -(Complex.I ^ (M + 1)) * (-1) ^ s := by
  have hM : ((-1 : ℂ) ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_add, neg_pow Complex.I]
  linear_combination (-(-1 : ℂ) ^ s * Complex.I ^ (M + 1)) * hM

namespace Setup

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (torusOrder L) R)
  {k : Type*} [Fintype k] [DecidableEq k]

/-- **`mestr` for a horizontal string of any length on the torus.** For the string of `N ≥ 1`
links to the right in the row `b` from `x = (a, b)` to `y = (a + N, b)`, which may wrap around
the torus and pass a link several times,
`Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N (-1)^{∑_{t < N - 1} ⌊t / L⌋} ξ_𝓜 η_x† U_1 ⋯ U_N η_y Ω`, with
`ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0} P_{down N}` as in
`LGT.FermionElimination.Setup.globalConj_torusMeson`. The extra sign is `1` for `N ≤ L + 1`; in
particular for `N = L` the string closes, `y = x`. An extension of the source, which does not
discuss periodic boundary conditions. Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusWrapMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N) * (-1) ^ ∑ t ∈ range (N - 1), t / L) •
        (xiMeson S.P (fun j ↦ torusLeft (a + j, b)) (fun j ↦ torusUp (a + j, b))
            (fun j ↦ torusDown (a + j, b)) N *
          ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
            (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ
              fun i ↦ S.c (a + N, b) * ψ i))) * Ω := by
  have h := S.globalConj_string (N := N) (v := fun j : ℕ ↦ (a + j, b))
    (ℓ := fun j : ℕ ↦ ((a + j, b), false)) (rev := fun _ ↦ false)
    (W := fun j ↦ U ((a + j, b), false))
    (fun j _ ↦ ⟨rfl, by simp only [Bool.false_eq_true, ite_false]; push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ hU _) hψ hΩ
  have hξ := (torusOrder L).prod_xiLinks_horString S.parity
    (hor := fun j ↦ torusLeft (a + j, b)) (up := fun j ↦ torusUp (a + j, b))
    (down := fun j ↦ torusDown (a + j, b)) (z := fun j ↦ (a + j, b)) hN
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusLeft_natCast_succ] at hξ
  rw [h, torusOrder_crossings_hor, hξ, smul_mul_assoc]
  simp only [Nat.cast_zero, add_zero, List.countP_false, Function.const_apply, pow_zero,
    mul_one]
  congr 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, neg_one_pow_mul_neg_I_pow]

/-- **The transformed string up of any length on the torus.** For the string of `N ≥ 1` links up in
the column `a` from `x = (a, b)` to `y = (a, b + N)`, which may wrap around the torus,
`Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N (-1)^{∑_{t < N - 1} ⌊t / L⌋} ξ η_x† U_1 ⋯ U_N η_y Ω`, with
`ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}` as in
`LGT.FermionElimination.Setup.globalConj_torusVertMeson`. An extension of the source (line 304).
Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `mes0` and `mestr`
(lines 303–316). -/
theorem globalConj_torusWrapVertMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N) * (-1) ^ ∑ t ∈ range (N - 1), t / L) •
        (xiVertMeson S.P (fun j ↦ torusDown (a, b + j)) (fun j ↦ torusLeft (a, b + j)) N *
          ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
            (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ
              fun i ↦ S.c (a, b + N) * ψ i))) * Ω := by
  have h := S.globalConj_string (N := N) (v := fun j : ℕ ↦ (a, b + j))
    (ℓ := fun j : ℕ ↦ ((a, b + j), true)) (rev := fun _ ↦ false)
    (W := fun j ↦ U ((a, b + j), true))
    (fun j _ ↦ ⟨rfl, by simp only [Bool.false_eq_true, ite_false]; push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ hU _) hψ hΩ
  have hξ := (torusOrder L).prod_xiLinks_vertString (P := S.P)
    (ver := fun j ↦ torusDown (a, b + j)) (right := fun j ↦ torusRight (a, b + j))
    (left := fun j ↦ torusLeft (a, b + j)) (z := fun j ↦ (a, b + j)) (L := N)
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusDown_natCast_succ] at hξ
  rw [h, torusOrder_crossings_vert, hξ, smul_mul_assoc]
  simp only [Nat.cast_zero, add_zero, List.countP_false, Function.const_apply, pow_zero,
    mul_one]
  congr 1
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, neg_one_pow_mul_neg_I_pow]

/-- `(-1)^(N - 1) (-i)^N = -i^N` for `N ≠ 0`. -/
private theorem neg_one_pow_mul_neg_I_pow_self {N : ℕ} (hN : N ≠ 0) :
    (-1 : ℂ) ^ (N - 1) * (-Complex.I) ^ N = -(Complex.I ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simpa using neg_one_pow_mul_neg_I_pow M 0

/-- `⌊t / L⌋ = 0` for `t < L - 1`. -/
private theorem sum_range_div_self (L : ℕ) : ∑ t ∈ range (L - 1), t / L = 0 :=
  sum_eq_zero fun t ht ↦ Nat.div_eq_of_lt (by simp at ht; omega)

/-- **The transformed Wilson loop around the torus along a row.** For the closed string of the `L`
horizontal links of the row `b`, on the vacuum `Ω` of the modes of type II,
`Φ(Tr(U_1 ⋯ U_L)) Ω = -i^L ξ Tr(U_1 ⋯ U_L) Ω` with `ξ = ∏_{0 ≤ j < L} P_{up j} P_{hor j}`, the
operators `P` of the links up from the row and of the links of the row: the two lower links
`down 0` and `down L` of `ξ_𝓜` coincide and cancel. The coefficient differs from that of the
contractible plaquettes, `1`.
An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `HBtr` (lines 294–302) and appendix B (lines 591–615). -/
theorem globalConj_torusWilsonLoop_hor {a b : ZMod L} {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace ((List.range L).map fun j : ℕ ↦ U ((a + j, b), false)).prod) * Ω =
      (-(Complex.I ^ L)) •
        (((List.range L).map fun j : ℕ ↦
            S.P (torusUp (a + j, b)) * S.P (torusLeft (a + j, b))).prod *
          trace ((List.range L).map fun j : ℕ ↦ U ((a + j, b), false)).prod * Ω) := by
  have hL : L ≠ 0 := by have := (Fact.out : 1 < L); omega
  have h := S.globalConj_wilsonLoop (N := L) (v := fun j : ℕ ↦ (a + j, b))
    (ℓ := fun j : ℕ ↦ ((a + j, b), false)) (rev := fun _ ↦ false)
    (W := fun j ↦ U ((a + j, b), false))
    (fun j _ ↦ ⟨rfl, by simp only [Bool.false_eq_true, ite_false]; push_cast; rw [add_assoc]⟩)
    (by simp) (fun j _ ↦ hU _) hΩ
  have hξ := (torusOrder L).prod_xiLinks_horString S.parity
    (hor := fun j ↦ torusLeft (a + j, b)) (up := fun j ↦ torusUp (a + j, b))
    (down := fun j ↦ torusDown (a + j, b)) (z := fun j ↦ (a + j, b)) hL
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusLeft_natCast_succ] at hξ
  rw [h, torusOrder_crossings_hor, hξ, xiMeson, ZMod.natCast_self, Nat.cast_zero,
    S.parity.mul_self, mul_one, sum_range_div_self]
  simp only [List.countP_false, Function.const_apply, pow_zero, mul_one, add_zero]
  rw [neg_one_pow_mul_neg_I_pow_self hL]

/-- **The transformed Wilson loop around the torus along a column.** For the closed string of the
`L` vertical links of the column `a`, on the vacuum `Ω` of the modes of type II,
`Φ(Tr(U_1 ⋯ U_L)) Ω = -i^L ξ Tr(U_1 ⋯ U_L) Ω` with `ξ = ∏_{0 ≤ j < L} P_{left j} P_{down j}`,
the operators `P` of the links to the left of the column and of the links of the column. An
extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `HBtr` (lines 294–302) and appendix B (lines 591–615). -/
theorem globalConj_torusWilsonLoop_vert {a b : ZMod L} {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace ((List.range L).map fun j : ℕ ↦ U ((a, b + j), true)).prod) * Ω =
      (-(Complex.I ^ L)) •
        (((List.range L).map fun j : ℕ ↦
            S.P (torusLeft (a, b + j)) * S.P (torusDown (a, b + j))).prod *
          trace ((List.range L).map fun j : ℕ ↦ U ((a, b + j), true)).prod * Ω) := by
  have h := S.globalConj_wilsonLoop (N := L) (v := fun j : ℕ ↦ (a, b + j))
    (ℓ := fun j : ℕ ↦ ((a, b + j), true)) (rev := fun _ ↦ false)
    (W := fun j ↦ U ((a, b + j), true))
    (fun j _ ↦ ⟨rfl, by simp only [Bool.false_eq_true, ite_false]; push_cast; rw [add_assoc]⟩)
    (by simp) (fun j _ ↦ hU _) hΩ
  have hξ := (torusOrder L).prod_xiLinks_vertString (P := S.P)
    (ver := fun j ↦ torusDown (a, b + j)) (right := fun j ↦ torusRight (a, b + j))
    (left := fun j ↦ torusLeft (a, b + j)) (z := fun j ↦ (a, b + j)) (L := L)
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusDown_natCast_succ] at hξ
  rw [h, torusOrder_crossings_vert, hξ, xiVertMeson, sum_range_div_self]
  simp only [List.countP_false, Function.const_apply, pow_zero, mul_one, add_zero]
  rw [neg_one_pow_mul_neg_I_pow_self (by have := (Fact.out : 1 < L); omega)]

end Setup

end FermionElimination

end LGT
