/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.TorusWrappingMesons

/-!
# Elimination of fermionic matter: strings to the left and down that wrap around the torus

The strings to the left and down of `LGT.FermionElimination.Setup.globalConj_torusLeftMeson` and
`LGT.FermionElimination.Setup.globalConj_torusDownMeson` are stated for `1 ≤ N < L` links, which
do not wrap around the `L × L` torus. Here they have any length `N ≥ 1`: they may cross the seam,
close (`N = L`) or wind several times around the torus, passing links more than once, as the
strings to the right and up of `LGTLean/Reduction/FermionElimination/TorusWrappingMesons.lean`.

The string to the left from `x = (a + N, b)` to `y = (a, b)` follows backwards the links of the
string to the right from `y` to `x`, the link `j` from `(a + j, b)` to `(a + j + 1, b)` being met
at the step `N - 1 - j`. The proof applies the general transformation of a string
(`LGT.FermionElimination.Setup.globalConj_string`, which needs no injectivity) to this reversed
sequence of links, every link followed backwards, and reads the sign factor and the product of
the matrices backwards with `LGT.FermionElimination.Setup.prod_xiLinks_sub` and
`LGT.FermionElimination.map_range_sub`, as for the bulk strings in
`LGTLean/Reduction/FermionElimination/LeftDownTerms.lean`. The algebra `R` carries no adjoint, so
the strings are not obtained as Hermitian conjugates of the strings to the right; with `W = U†`
they are the conjugates `ψ_x† U_N† ⋯ U_1† ψ_y` of the strings to the right from `y` to `x`.

Only the number of crossings changes. The sign factor of the link `j` contains the link to the
left of its start, the link `j - 1` modulo `L`; followed backwards, this link comes earlier in the
string exactly when it is the link `i` with `j < i < N` and `i ≡ j - 1` modulo `L`. Numbering the
steps of the reversed string, the step `j` meets the earlier step `i` when `i ≡ j + 1` modulo
`L`, and there are `∑_{t < N} ⌊(t + 1) / L⌋` crossings. The coefficient is

`i^N (-1)^{∑_{t < N} ⌊(t + 1) / L⌋}`,

which is the bulk value `i^N` for `N < L` and `-i^L` for the closed string `N = L`, and the sign
factors `ξ_𝓜` and `∏_j P_{left j} P_{ver j}` are those of the strings to the right and up with the
same links. The Wilson loops around the torus followed to the left and down have the coefficient
`-i^L`, as those followed to the right and up, and the same sign factors.

The source does not discuss periodic boundary conditions (it mentions the torus only for the
topological sectors of line 446), and states `mestr` for the horizontal meson to the right only;
the statements are an extension, recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`,
paragraph "The torus".

## Main results

* `LGT.FermionElimination.torusOrder_crossings_left`,
  `LGT.FermionElimination.torusOrder_crossings_down` — the crossings of a string to the left or
  down of any length.
* `LGT.FermionElimination.Setup.globalConj_torusWrapLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusWrapDownMeson` — the transformed strings to the
  left and down of any length.
* `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_left`,
  `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_down` — the transformed Wilson loops
  around the torus followed to the left and down.
-/

open Matrix Finset

noncomputable section

namespace LGT

/-- Among `0, …, j - 1` there are `⌊(j + 1) / L⌋` numbers congruent to `j + 1` modulo `L`. -/
private theorem card_filter_natCast_eq_succ {L : ℕ} (hL : 1 < L) (j : ℕ) :
    #{i ∈ range j | ((i : ℕ) : ZMod L) = ((j + 1 : ℕ) : ZMod L)} = (j + 1) / L := by
  rw [Finset.filter_congr (fun i _ ↦ ZMod.natCast_eq_natCast_iff i (j + 1) L),
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by omega), Nat.succ_div]
  congr 1
  by_cases h : L ∣ j + 1
  · have hj : j % L ≠ 0 := fun h0 ↦ by
      have := (Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero h0)).mp h
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    simp [h, Nat.mod_eq_zero_of_dvd h, Nat.pos_of_ne_zero hj]
  · have hlt : j % L + 1 < L := by
      have := Nat.mod_lt j (by omega : 0 < L)
      refine lt_of_le_of_ne this fun he ↦ h ⟨j / L + 1, ?_⟩
      have hd := Nat.div_add_mod j L
      rw [Nat.mul_add, Nat.mul_one]
      linarith
    have h1 : (j + 1) % L = j % L + 1 := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt hlt]
    simp [h, h1]

namespace FermionElimination

variable {L : ℕ} [Fact (1 < L)]

/-- The sum over `j < N` of the number of `i < j` with `i ≡ j + 1` modulo `L`. -/
private theorem sum_crossings_wrap_rev (N : ℕ) {f : ℕ → ℕ}
    (hf : ∀ j < N, f j = #{i ∈ range j | ((i : ℕ) : ZMod L) = ((j + 1 : ℕ) : ZMod L)}) :
    ∑ j ∈ range N, f j = ∑ t ∈ range N, (t + 1) / L :=
  sum_congr rfl fun j hj ↦ by
    rw [hf j (mem_range.mp hj), card_filter_natCast_eq_succ (Fact.out : 1 < L)]

omit [Fact (1 < L)] in
/-- The residue of `N - i - 1` for `i < N`. -/
private theorem natCast_sub_sub_one {N i : ℕ} (hi : i < N) :
    ((N - i - 1 : ℕ) : ZMod L) = N - i - 1 := by
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The crossings of a horizontal string to the left on the torus**: for the string of `N` links
to the left from `(a + N, b)` to `(a, b)`, whose step `j` follows backwards the link from
`(a + (N - j - 1), b)` to `(a + (N - j), b)`, the step `j` meets the earlier step `i` in its sign
factor when `i ≡ j + 1` modulo `L` (the link to the left of the start of the link of the step
`j`), so the number of crossings is `∑_{t < N} ⌊(t + 1) / L⌋`. It is `0` for `N < L`. Source:
arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem torusOrder_crossings_left (a b : ZMod L) (N : ℕ) :
    crossings (fun j : ℕ ↦ (((a + ((N - j - 1 : ℕ) : ZMod L), b), false) :
        (ZMod L × ZMod L) × Bool))
      (fun j ↦ (torusOrder L).xiLinks ((a + ((N - j - 1 : ℕ) : ZMod L), b), false)) N =
      ∑ t ∈ range N, (t + 1) / L := by
  refine sum_crossings_wrap_rev N fun j hj ↦ ?_
  beta_reduce
  rw [torusOrder_xiLinks_hor, card_filter]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  simp only [torusXiHor, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.true_eq_false, and_false, ite_false, and_true, zero_add, add_zero]
  congr 1
  rw [natCast_sub_sub_one (by omega : i < N), natCast_sub_sub_one hj]
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · push_cast
    linear_combination h
  · push_cast at h
    linear_combination h

/-- **The crossings of a vertical string down on the torus**: for the string of `N` links down from
`(a, b + N)` to `(a, b)`, the number of crossings is `∑_{t < N} ⌊(t + 1) / L⌋`, as for the
strings to the left, the step `j` meeting the earlier step `i` when `i ≡ j + 1` modulo `L` (the
lower link at the start of the link of the step `j`). Source: arXiv:1805.05347, `sgnfactors`
(lines 244–255). -/
theorem torusOrder_crossings_down (a b : ZMod L) (N : ℕ) :
    crossings (fun j : ℕ ↦ (((a, b + ((N - j - 1 : ℕ) : ZMod L)), true) :
        (ZMod L × ZMod L) × Bool))
      (fun j ↦ (torusOrder L).xiLinks ((a, b + ((N - j - 1 : ℕ) : ZMod L)), true)) N =
      ∑ t ∈ range N, (t + 1) / L := by
  refine sum_crossings_wrap_rev N fun j hj ↦ ?_
  beta_reduce
  rw [torusOrder_xiLinks_vert, card_filter]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  simp only [torusXiVert, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, true_and, and_true, zero_add,
    add_zero]
  congr 1
  rw [natCast_sub_sub_one (by omega : i < N), natCast_sub_sub_one hj]
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · push_cast
    linear_combination h
  · push_cast at h
    linear_combination h

/-- `(-1)^k (-i)^N (-1)^N = i^N (-1)^k`. -/
private theorem neg_one_pow_mul_neg_I_pow_mul_neg_one_pow (k N : ℕ) :
    (-1 : ℂ) ^ k * (-Complex.I) ^ N * (-1) ^ N = Complex.I ^ N * (-1) ^ k := by
  rw [mul_assoc, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg]
  ring

namespace Setup

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (torusOrder L) R)
  {k : Type*} [Fintype k] [DecidableEq k]

/-- **The transformed string to the left of any length on the torus.** For the string of `N ≥ 1`
links to the left in the row `b` from `x = (a + N, b)` to `y = (a, b)`, which may wrap around
the torus and pass a link several times, with matrices `W` on the links (the adjoint link
variables in the source),
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N (-1)^{∑_{t < N} ⌊(t + 1) / L⌋} ξ_𝓜 η_x† W_N ⋯ W_1 η_y Ω`, with
`ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0} P_{down N}` the sign factor of the string to
the right from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_torusWrapMeson`. The
extra sign is `1` for `N < L`, which recovers
`LGT.FermionElimination.Setup.globalConj_torusLeftMeson`, and `-1` for the closed string
`N = L`. An extension of the source (line 304), which does not discuss periodic boundary
conditions. Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `etadef`
(line 267), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusWrapLeftMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0)
    {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      (Complex.I ^ N * (-1) ^ ∑ t ∈ range N, (t + 1) / L) •
        (xiMeson S.P (fun j ↦ torusLeft (a + j, b)) (fun j ↦ torusUp (a + j, b))
            (fun j ↦ torusDown (a + j, b)) N *
          ((fun i ↦ ψd i * S.c (a + N, b)) ⬝ᵥ
            (((List.range N).reverse.map fun j : ℕ ↦ W ((a + j, b), false)).prod *ᵥ
              fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  have h := S.globalConj_string (N := N) (v := fun j : ℕ ↦ (a + ((N - j : ℕ) : ZMod L), b))
    (ℓ := fun j : ℕ ↦ ((a + ((N - j - 1 : ℕ) : ZMod L), b), false)) (rev := fun _ ↦ true)
    (W := fun j ↦ W ((a + ((N - j - 1 : ℕ) : ZMod L), b), false))
    (fun j hj ↦ ⟨by simp [Nat.sub_sub], by
      simp only [ite_true]
      rw [show N - j = N - j - 1 + 1 by omega]
      push_cast
      rw [add_assoc]⟩)
    (fun j _ ↦ hW _) hψ hΩ
  have hW' := map_range_sub (fun k ↦ W ((a + ((k - 1 : ℕ) : ZMod L), b), false)) N
  have hx := S.prod_xiLinks_sub (fun k ↦ ((a + ((k - 1 : ℕ) : ZMod L), b), false)) N
  simp only [Nat.add_sub_cancel] at hW' hx
  have hξ := (torusOrder L).prod_xiLinks_horString S.parity
    (hor := fun j ↦ torusLeft (a + j, b)) (up := fun j ↦ torusUp (a + j, b))
    (down := fun j ↦ torusDown (a + j, b)) (z := fun j ↦ (a + j, b)) hN
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusLeft_natCast_succ] at hξ
  rw [torusOrder_crossings_left, hx, hξ, hW', List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow] at h
  rw [h, smul_mul_assoc]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero]

/-- **The transformed string down of any length on the torus.** For the string of `N` links down
in the column `a` from `x = (a, b + N)` to `y = (a, b)`, which may wrap around the torus, with
matrices `W` on the links,
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N (-1)^{∑_{t < N} ⌊(t + 1) / L⌋} ξ η_x† W_N ⋯ W_1 η_y Ω`, with
`ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}` the sign factor of the string up from `y` to `x` as in
`LGT.FermionElimination.Setup.globalConj_torusWrapVertMeson`. The extra sign is `1` for `N < L`,
which recovers `LGT.FermionElimination.Setup.globalConj_torusDownMeson`. An extension of the
source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255),
`etadef` (line 267), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusWrapDownMeson {a b : ZMod L} {N : ℕ}
    {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      (Complex.I ^ N * (-1) ^ ∑ t ∈ range N, (t + 1) / L) •
        (xiVertMeson S.P (fun j ↦ torusDown (a, b + j)) (fun j ↦ torusLeft (a, b + j)) N *
          ((fun i ↦ ψd i * S.c (a, b + N)) ⬝ᵥ
            (((List.range N).reverse.map fun j : ℕ ↦ W ((a, b + j), true)).prod *ᵥ
              fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  have h := S.globalConj_string (N := N) (v := fun j : ℕ ↦ (a, b + ((N - j : ℕ) : ZMod L)))
    (ℓ := fun j : ℕ ↦ ((a, b + ((N - j - 1 : ℕ) : ZMod L)), true)) (rev := fun _ ↦ true)
    (W := fun j ↦ W ((a, b + ((N - j - 1 : ℕ) : ZMod L)), true))
    (fun j hj ↦ ⟨by simp [Nat.sub_sub], by
      simp only [ite_true]
      rw [show N - j = N - j - 1 + 1 by omega]
      push_cast
      rw [add_assoc]⟩)
    (fun j _ ↦ hW _) hψ hΩ
  have hW' := map_range_sub (fun k ↦ W ((a, b + ((k - 1 : ℕ) : ZMod L)), true)) N
  have hx := S.prod_xiLinks_sub (fun k ↦ ((a, b + ((k - 1 : ℕ) : ZMod L)), true)) N
  simp only [Nat.add_sub_cancel] at hW' hx
  have hξ := (torusOrder L).prod_xiLinks_vertString (P := S.P)
    (ver := fun j ↦ torusDown (a, b + j)) (right := fun j ↦ torusRight (a, b + j))
    (left := fun j ↦ torusLeft (a, b + j)) (z := fun j ↦ (a, b + j)) (L := N)
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusDown_natCast_succ] at hξ
  rw [torusOrder_crossings_down, hx, hξ, hW', List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow] at h
  rw [h, smul_mul_assoc]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, add_zero]

/-- `∑_{t < L} ⌊(t + 1) / L⌋ = 1`: only `t = L - 1` contributes. -/
private theorem sum_range_succ_div_self (L : ℕ) [Fact (1 < L)] :
    ∑ t ∈ range L, (t + 1) / L = 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := (Fact.out : 1 < L); omega⟩
  rw [sum_range_succ, sum_eq_zero fun t ht ↦ Nat.div_eq_of_lt (by simp at ht; omega),
    Nat.div_self (by omega)]

/-- **The transformed Wilson loop around the torus along a row, followed to the left.** For the
closed string of the `L` horizontal links of the row `b` followed to the left, with matrices `W`
on the links (the adjoint link variables in the source), on the vacuum `Ω` of the modes of type
II, `Φ(Tr(W_L ⋯ W_1)) Ω = -i^L ξ Tr(W_L ⋯ W_1) Ω` with `ξ = ∏_{0 ≤ j < L} P_{up j} P_{hor j}`,
as for the loop followed to the right
(`LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_hor`): the backward steps give `i^L`,
and the one crossing, the link of the first step in the sign factor of the last, the sign `-1`.
An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `HBtr` (lines 294–302) and appendix B (lines 591–615). -/
theorem globalConj_torusWilsonLoop_left {a b : ZMod L} {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace ((List.range L).reverse.map fun j : ℕ ↦
        W ((a + j, b), false)).prod) * Ω =
      (-(Complex.I ^ L)) •
        (((List.range L).map fun j : ℕ ↦
            S.P (torusUp (a + j, b)) * S.P (torusLeft (a + j, b))).prod *
          trace ((List.range L).reverse.map fun j : ℕ ↦ W ((a + j, b), false)).prod * Ω) := by
  have hL : L ≠ 0 := by have := (Fact.out : 1 < L); omega
  have h := S.globalConj_wilsonLoop (N := L) (v := fun j : ℕ ↦ (a + ((L - j : ℕ) : ZMod L), b))
    (ℓ := fun j : ℕ ↦ ((a + ((L - j - 1 : ℕ) : ZMod L), b), false)) (rev := fun _ ↦ true)
    (W := fun j ↦ W ((a + ((L - j - 1 : ℕ) : ZMod L), b), false))
    (fun j hj ↦ ⟨by simp [Nat.sub_sub], by
      simp only [ite_true]
      rw [show L - j = L - j - 1 + 1 by omega]
      push_cast
      rw [add_assoc]⟩)
    (by simp) (fun j _ ↦ hW _) hΩ
  have hW' := map_range_sub (fun k ↦ W ((a + ((k - 1 : ℕ) : ZMod L), b), false)) L
  have hx := S.prod_xiLinks_sub (fun k ↦ ((a + ((k - 1 : ℕ) : ZMod L), b), false)) L
  simp only [Nat.add_sub_cancel] at hW' hx
  have hξ := (torusOrder L).prod_xiLinks_horString S.parity
    (hor := fun j ↦ torusLeft (a + j, b)) (up := fun j ↦ torusUp (a + j, b))
    (down := fun j ↦ torusDown (a + j, b)) (z := fun j ↦ (a + j, b)) hL
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusLeft_natCast_succ] at hξ
  rw [torusOrder_crossings_left, hx, hξ, hW', List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow, sum_range_succ_div_self, xiMeson,
    ZMod.natCast_self, Nat.cast_zero, S.parity.mul_self, mul_one, pow_one, mul_neg_one] at h
  exact h

/-- **The transformed Wilson loop around the torus along a column, followed down.** For the closed
string of the `L` vertical links of the column `a` followed down, with matrices `W` on the links,
on the vacuum `Ω` of the modes of type II, `Φ(Tr(W_L ⋯ W_1)) Ω = -i^L ξ Tr(W_L ⋯ W_1) Ω` with
`ξ = ∏_{0 ≤ j < L} P_{left j} P_{down j}`, as for the loop followed up
(`LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_vert`). An extension of the source
(line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `HBtr`
(lines 294–302) and appendix B (lines 591–615). -/
theorem globalConj_torusWilsonLoop_down {a b : ZMod L} {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace ((List.range L).reverse.map fun j : ℕ ↦
        W ((a, b + j), true)).prod) * Ω =
      (-(Complex.I ^ L)) •
        (((List.range L).map fun j : ℕ ↦
            S.P (torusLeft (a, b + j)) * S.P (torusDown (a, b + j))).prod *
          trace ((List.range L).reverse.map fun j : ℕ ↦ W ((a, b + j), true)).prod * Ω) := by
  have h := S.globalConj_wilsonLoop (N := L) (v := fun j : ℕ ↦ (a, b + ((L - j : ℕ) : ZMod L)))
    (ℓ := fun j : ℕ ↦ ((a, b + ((L - j - 1 : ℕ) : ZMod L)), true)) (rev := fun _ ↦ true)
    (W := fun j ↦ W ((a, b + ((L - j - 1 : ℕ) : ZMod L)), true))
    (fun j hj ↦ ⟨by simp [Nat.sub_sub], by
      simp only [ite_true]
      rw [show L - j = L - j - 1 + 1 by omega]
      push_cast
      rw [add_assoc]⟩)
    (by simp) (fun j _ ↦ hW _) hΩ
  have hW' := map_range_sub (fun k ↦ W ((a, b + ((k - 1 : ℕ) : ZMod L)), true)) L
  have hx := S.prod_xiLinks_sub (fun k ↦ ((a, b + ((k - 1 : ℕ) : ZMod L)), true)) L
  simp only [Nat.add_sub_cancel] at hW' hx
  have hξ := (torusOrder L).prod_xiLinks_vertString (P := S.P)
    (ver := fun j ↦ torusDown (a, b + j)) (right := fun j ↦ torusRight (a, b + j))
    (left := fun j ↦ torusLeft (a, b + j)) (z := fun j ↦ (a, b + j)) (L := L)
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl)
  simp only [torusDown_natCast_succ] at hξ
  rw [torusOrder_crossings_down, hx, hξ, hW', List.countP_true, List.length_range,
    neg_one_pow_mul_neg_I_pow_mul_neg_one_pow, sum_range_succ_div_self, xiVertMeson, pow_one,
    mul_neg_one] at h
  exact h

end Setup

end FermionElimination

end LGT
