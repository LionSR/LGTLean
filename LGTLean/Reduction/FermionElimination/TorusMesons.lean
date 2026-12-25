/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Int.CardIntervalMod
import LGTLean.Reduction.FermionElimination.TorusOrder

/-!
# Elimination of fermionic matter: the strings of the square lattice on a torus

The transformed meson terms `mestr` of Zohar and Cirac (arXiv:1805.05347, `mes0` and `mestr`,
lines 303–316, Fig. 2e) on the square lattice `LGT.squareTorus L` with the order `h, v, h', v'`
of `LGT.FermionElimination.torusOrder`. Every vertex of the torus is a bulk vertex, so the sign
factors are those of the bulk for straight strings of any length `N ≥ 1`, which may cross the seam,
close (`N = L`) or wind several times around the torus, passing links more than once:

* **to the right** in the row `b` from `x = (a, b)` to `y = (a + N, b)`: the sign factor is
  `ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0} P_{down N}`, `hor j`, `up j`, `down j` the
  left, upper and lower links at `(a + j, b)`;
* **up** in the column `a` from `(a, b)` to `(a, b + N)`: `ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}`,
  `ver j` and `left j` the lower and left links at `(a, b + j)`;
* **to the left** and **down**, with matrices `W` on the links: the sign factors of the strings to
  the right and up between the same vertices.

**The coefficient.** The general transformation of a string
(`LGT.FermionElimination.Setup.globalConj_string`,
`LGT.FermionElimination.Setup.globalConj_reversedString`) needs no injectivity, and only the number
of crossings of sign factors depends on the winding. The sign factor of the link `j` contains one
link of the string, the link before it, which is the link `i` for every `i ≡ j - 1` modulo `L`.
For a string to the right or up the earlier links are those with `i < j`, so there are
`(N - 1) + ∑_{t < N - 1} ⌊t / L⌋` crossings and the coefficient is

`-i^N (-1)^{∑_{t < N - 1} ⌊t / L⌋}`,

the bulk value `-i^N` for `N ≤ L + 1`. For a string to the left or down, which follows the links
backwards, the earlier links are those with `i > j`, so there are `∑_{t < N} ⌊(t + 1) / L⌋`
crossings and the coefficient is

`i^N (-1)^{∑_{t < N} ⌊(t + 1) / L⌋}`,

the bulk value `i^N` for `N < L` and `-i^L` for the closed string `N = L`. The algebra `R` carries
no adjoint, so the strings to the left are not obtained as Hermitian conjugates of those to the
right; with `W = U†` they are the conjugates `ψ_x† U_N† ⋯ U_1† ψ_y`.

The closed strings around the torus, the Wilson loops of the `L` links of a row or a column, have
the coefficient `-i^L` in either direction, unlike the contractible plaquettes with coefficient `1`,
and the sign factor of the links of the loop and the links up from the row (to the left of the
column).

The source draws the square lattice in the bulk and does not discuss periodic boundary conditions
(it mentions the torus only for the topological sectors of line 446); the statements on the torus
are an extension, and those for strings up, to the left and down are extensions of the source as on
the rectangle (line 304). Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`, paragraph "The
torus".

## Main results

* `LGT.FermionElimination.crossings_of_count`,
  `LGT.FermionElimination.crossings_reversed_of_count` — the crossings of a string of any length and
  of the string followed backwards.
* `LGT.FermionElimination.Setup.globalConj_torusWrapMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusWrapVertMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusWrapLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusWrapDownMeson` — the transformed strings of any
  length to the right, up, to the left and down.
* `LGT.FermionElimination.Setup.globalConj_torusMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusVertMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusDownMeson` — the same for the strings of `N < L`
  links, which do not wrap: `mestr` on the torus.
* `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_hor`,
  `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_vert`,
  `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_left`,
  `LGT.FermionElimination.Setup.globalConj_torusWilsonLoop_down` — the transformed Wilson loops
  around the torus.
-/

open Matrix Finset

noncomputable section

namespace LGT

/-- The link to the left of `(a + (j + 1), b)` is the link to the right of `(a + j, b)`. -/
theorem torusLeft_natCast_succ {L : ℕ} (a b : ZMod L) (j : ℕ) :
    torusLeft (a + ((j + 1 : ℕ) : ZMod L), b) = ((a + j, b), false) := by
  push_cast
  rw [← add_assoc, torusLeft_add_one]

/-- The link down from `(a, b + (j + 1))` is the link up from `(a, b + j)`. -/
theorem torusDown_natCast_succ {L : ℕ} (a b : ZMod L) (j : ℕ) :
    torusDown (a, b + ((j + 1 : ℕ) : ZMod L)) = ((a, b + j), true) := by
  push_cast
  rw [← add_assoc, torusDown_add_one]

namespace FermionElimination

/-! ### The crossings -/

variable {L : ℕ} [Fact (1 < L)]

/-- Among `0, …, t - 1` there are `⌊t / L⌋` numbers congruent to `t` modulo `L`. -/
private theorem sum_ite_natCast_eq (t : ℕ) :
    ∑ i ∈ range t, (if (i : ZMod L) = t then 1 else 0) = t / L := by
  rw [← card_filter, filter_congr fun i _ ↦ ZMod.natCast_eq_natCast_iff i t L,
    ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (zero_lt_one.trans Fact.out)]
  simp

/-- **The crossings of a string on the torus**: if the sign factor of the link `j` contains the
link `i` exactly when `i ≡ j - 1` modulo `L`, there are `(N - 1) + ∑_{t < N - 1} ⌊t / L⌋` crossings,
which is `N - 1` for `N ≤ L + 1`. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem crossings_of_count {ι : Type*} [DecidableEq ι] {ℓ : ℕ → ι} {l : ℕ → List ι}
    (h : ∀ i j : ℕ, (l j).count (ℓ i) = if (i : ZMod L) = j - 1 then 1 else 0) (N : ℕ) :
    crossings ℓ l N = N - 1 + ∑ t ∈ range (N - 1), t / L := by
  cases N with
  | zero => simp [crossings]
  | succ N =>
    simp only [crossings, sum_range_succ' _ N, h, Nat.cast_succ, add_sub_cancel_right,
      sum_range_succ, sum_ite_natCast_eq, sum_add_distrib]
    simp [add_comm]

/-- **The crossings of a string on the torus followed backwards**: under the hypothesis of
`LGT.FermionElimination.crossings_of_count` on the links, the step `j` meets the earlier step `i`
when `i ≡ j + 1` modulo `L`, so there are `∑_{t < N} ⌊(t + 1) / L⌋` crossings, none for `N < L`.
Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem crossings_reversed_of_count {ι : Type*} [DecidableEq ι] {ℓ : ℕ → ι} {l : ℕ → List ι}
    (h : ∀ i j : ℕ, (l j).count (ℓ i) = if (i : ZMod L) = j - 1 then 1 else 0) (N : ℕ) :
    crossings (fun j ↦ ℓ (N - (j + 1))) (fun j ↦ l (N - (j + 1))) N =
      ∑ t ∈ range N, (t + 1) / L := by
  refine sum_congr rfl fun j hj ↦ ?_
  have hj := mem_range.mp hj
  rw [← sum_ite_natCast_eq (L := L) (j + 1), sum_range_succ, ite_eq_right (by simp), add_zero]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  rw [h]
  refine if_congr ?_ rfl rfl
  rw [Nat.cast_sub (by omega : i + 1 ≤ N), Nat.cast_sub (by omega : j + 1 ≤ N), sub_sub,
    sub_right_inj]
  push_cast
  rw [add_left_inj]

/-- The horizontal link `i` of a row occurs in the sign factor of the link `j` when `i ≡ j - 1`
modulo `L`: it is the left link at its start. -/
private theorem count_xiLinks_hor (a b : ZMod L) (i j : ℕ) :
    ((torusOrder L).xiLinks ((a + j, b), false)).count ((a + i, b), false) =
      if (i : ZMod L) = j - 1 then 1 else 0 := by
  rw [torusOrder_xiLinks_hor]
  simp only [torusXiHor, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.true_eq_false, and_false, ite_false, and_true, zero_add, add_zero,
    add_sub_assoc, add_right_inj]
  exact if_congr eq_comm rfl rfl

/-- The vertical link `i` of a column occurs in the sign factor of the link `j` when `i ≡ j - 1`
modulo `L`: it is the lower link at its start. -/
private theorem count_xiLinks_vert (a b : ZMod L) (i j : ℕ) :
    ((torusOrder L).xiLinks ((a, b + j), true)).count ((a, b + i), true) =
      if (i : ZMod L) = j - 1 then 1 else 0 := by
  rw [torusOrder_xiLinks_vert]
  simp only [torusXiVert, torusLeft, torusDown, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, true_and, and_true, zero_add,
    add_zero, add_sub_assoc, add_right_inj]
  exact if_congr eq_comm rfl rfl

omit [Fact (1 < L)] in
/-- `⌊t / L⌋ = 0` for `t < N - 1` and `N ≤ L + 1`. -/
private theorem sum_div_eq_zero {N : ℕ} (hN : N ≤ L + 1) : ∑ t ∈ range (N - 1), t / L = 0 :=
  sum_eq_zero fun t ht ↦ Nat.div_eq_of_lt (by have := mem_range.mp ht; omega)

omit [Fact (1 < L)] in
/-- `⌊(t + 1) / L⌋ = 0` for `t < N` and `N < L`. -/
private theorem sum_succ_div_eq_zero {N : ℕ} (hN : N < L) : ∑ t ∈ range N, (t + 1) / L = 0 :=
  sum_eq_zero fun t ht ↦ Nat.div_eq_of_lt (by have := mem_range.mp ht; omega)

/-- `∑_{t < L} ⌊(t + 1) / L⌋ = 1`: only `t = L - 1` contributes. -/
private theorem sum_succ_div_self : ∑ t ∈ range L, (t + 1) / L = 1 := by
  obtain ⟨M, hM⟩ : ∃ M, L = M + 1 := ⟨L - 1, by have := (Fact.out : 1 < L); omega⟩
  conv_lhs => rw [hM, sum_range_succ, ← hM]
  rw [sum_succ_div_eq_zero (by omega), Nat.div_self (by omega)]

/-! ### The sign factors -/

/-- The string of `N` links to the right from `(a, b)`. -/
theorem torusOrder_isHorString (a b : ZMod L) (N : ℕ) :
    (torusOrder L).IsHorString (fun j ↦ torusLeft (a + j, b)) (fun j ↦ torusUp (a + j, b))
      (fun j ↦ torusDown (a + j, b)) (fun j ↦ (a + j, b)) N where
  ends j _ := by
    rw [torusLeft_natCast_succ]
    exact ⟨rfl, by push_cast; rw [add_assoc]⟩
  links j _ := by rw [torusOrder_links, torusLeft_natCast_succ]
  last := ⟨[_, _], by rw [torusOrder_links]; rfl⟩

/-- The string of `N` links up from `(a, b)`. -/
theorem torusOrder_isVertString (a b : ZMod L) (N : ℕ) :
    (torusOrder L).IsVertString (fun j ↦ torusDown (a, b + j)) (fun j ↦ torusRight (a, b + j))
      (fun j ↦ torusLeft (a, b + j)) (fun j ↦ (a, b + j)) N where
  ends j _ := by
    rw [torusDown_natCast_succ]
    exact ⟨rfl, by push_cast; rw [add_assoc]⟩
  links j _ := by rw [torusOrder_links, torusDown_natCast_succ]
  last := ⟨[_, _, _], by rw [torusOrder_links]; rfl⟩

namespace Setup

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (torusOrder L) R)
  {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Strings and loops through links that recur modulo `L` -/

section Sequences

variable {N : ℕ} {z : ℕ → ZMod L × ZMod L} {ℓ : ℕ → (ZMod L × ZMod L) × Bool} {ξ : R}
  (hz : ∀ j < N, (squareTorus L).src (ℓ j) = z j ∧ (squareTorus L).dst (ℓ j) = z (j + 1))
  (hc : ∀ i j : ℕ, ((torusOrder L).xiLinks (ℓ j)).count (ℓ i) =
    if (i : ZMod L) = j - 1 then 1 else 0)
  (hξ : (((List.range N).flatMap fun j ↦ (torusOrder L).xiLinks (ℓ j)).map S.P).prod = ξ)
  {W : _ → Matrix k k R} (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j))
  {ψd ψ : k → R}
  (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
    ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
  {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω)

include hz hc hξ hW hψ hΩ in
private theorem globalConj_wrapString (hN : N ≠ 0) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j ↦ W (ℓ j)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N) * (-1) ^ ∑ t ∈ range (N - 1), t / L) •
        (ξ * ((fun i ↦ ψd i * S.c (z 0)) ⬝ᵥ (((List.range N).map fun j ↦ W (ℓ j)).prod *ᵥ
          fun i ↦ S.c (z N) * ψ i))) * Ω := by
  rw [S.globalConj_string (rev := fun _ ↦ false) hz (fun j _ ↦ hW _) hψ hΩ, crossings_of_count hc,
    hξ, smul_mul_assoc, List.countP_false, Function.const_apply, pow_zero, mul_one, pow_add,
    mul_right_comm, neg_one_pow_pred_mul_neg_I_pow hN]

include hz hc hξ hW hψ hΩ in
private theorem globalConj_wrapReversedString :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j ↦ W (ℓ j)).prod *ᵥ ψ)) * Ω =
      (Complex.I ^ N * (-1) ^ ∑ t ∈ range N, (t + 1) / L) •
        (ξ * ((fun i ↦ ψd i * S.c (z N)) ⬝ᵥ (((List.range N).reverse.map fun j ↦ W (ℓ j)).prod *ᵥ
          fun i ↦ S.c (z 0) * ψ i))) * Ω := by
  rw [S.globalConj_reversedString hz (crossings_reversed_of_count hc N) (fun j _ ↦ hW _) hψ hΩ, hξ,
    smul_mul_assoc]

include hz hc hξ hW hΩ in
private theorem globalConj_wrapLoop (hN : N = L) (hclosed : z N = z 0) :
    S.globalConj (trace ((List.range N).map fun j ↦ W (ℓ j)).prod) * Ω =
      (-(Complex.I ^ N)) • (ξ * trace ((List.range N).map fun j ↦ W (ℓ j)).prod * Ω) := by
  rw [S.globalConj_wilsonLoop (rev := fun _ ↦ false) hz hclosed (fun j _ ↦ hW _) hΩ,
    crossings_of_count hc, hξ, List.countP_false, Function.const_apply, pow_zero, mul_one,
    sum_div_eq_zero (by omega), add_zero,
    neg_one_pow_pred_mul_neg_I_pow (by have := (Fact.out : 1 < L); omega)]

include hz hc hξ hW hΩ in
private theorem globalConj_wrapReversedLoop (hN : N = L) (hclosed : z N = z 0) :
    S.globalConj (trace ((List.range N).reverse.map fun j ↦ W (ℓ j)).prod) * Ω =
      (-(Complex.I ^ N)) • (ξ * trace ((List.range N).reverse.map fun j ↦ W (ℓ j)).prod * Ω) := by
  rw [S.globalConj_reversedWilsonLoop hz hclosed (crossings_reversed_of_count hc N) (fun j _ ↦ hW _)
    hΩ, hξ, hN, sum_succ_div_self, pow_one, mul_neg_one]

end Sequences

omit [Algebra ℂ R] in
/-- The ends and the sign factor of a string to the right. -/
private theorem horString (a b : ZMod L) (N : ℕ) :
    (∀ j < N, (squareTorus L).src ((a + j, b), false) = (a + (j : ZMod L), b) ∧
      (squareTorus L).dst ((a + j, b), false) = (a + ((j + 1 : ℕ) : ZMod L), b)) ∧
    (N ≠ 0 → (((List.range N).flatMap fun j : ℕ ↦
        (torusOrder L).xiLinks ((a + j, b), false)).map S.P).prod =
      xiMeson S.P (fun j ↦ torusLeft (a + j, b)) (fun j ↦ torusUp (a + j, b))
        (fun j ↦ torusDown (a + j, b)) N) := by
  have h := torusOrder_isHorString a b N
  exact ⟨by simpa only [torusLeft_natCast_succ] using h.ends,
    by simpa only [torusLeft_natCast_succ] using h.prod_xiLinks S.parity⟩

omit [Algebra ℂ R] in
/-- The ends and the sign factor of a string up. -/
private theorem vertString (a b : ZMod L) (N : ℕ) :
    (∀ j < N, (squareTorus L).src ((a, b + j), true) = (a, b + (j : ZMod L)) ∧
      (squareTorus L).dst ((a, b + j), true) = (a, b + ((j + 1 : ℕ) : ZMod L))) ∧
    (((List.range N).flatMap fun j : ℕ ↦
        (torusOrder L).xiLinks ((a, b + j), true)).map S.P).prod =
      xiVertMeson S.P (fun j ↦ torusDown (a, b + j)) (fun j ↦ torusLeft (a, b + j)) N := by
  have h := torusOrder_isVertString a b N
  exact ⟨by simpa only [torusDown_natCast_succ] using h.ends,
    by simpa only [torusDown_natCast_succ] using h.prod_xiLinks (P := S.P)⟩

/-! ### Strings of any length -/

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
  obtain ⟨hz, hξ⟩ := S.horString a b N
  simpa only [Nat.cast_zero, add_zero] using
    S.globalConj_wrapString hz (count_xiLinks_hor a b) (hξ hN) hU hψ hΩ hN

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
  obtain ⟨hz, hξ⟩ := S.vertString a b N
  simpa only [Nat.cast_zero, add_zero] using
    S.globalConj_wrapString hz (count_xiLinks_vert a b) hξ hU hψ hΩ hN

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
  obtain ⟨hz, hξ⟩ := S.horString a b N
  simpa only [Nat.cast_zero, add_zero] using
    S.globalConj_wrapReversedString hz (count_xiLinks_hor a b) (hξ hN) hW hψ hΩ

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
  obtain ⟨hz, hξ⟩ := S.vertString a b N
  simpa only [Nat.cast_zero, add_zero] using
    S.globalConj_wrapReversedString hz (count_xiLinks_vert a b) hξ hW hψ hΩ

/-! ### Strings that do not wrap around the torus -/

/-- **`mestr` on the torus.** For the horizontal string of `1 ≤ N < L` links in the row `b` from
`x = (a, b)` to `y = (a + N, b)`, `Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ_𝓜 η_x† U_1 ⋯ U_N η_y Ω` with
`η_x† = ψ_x† c_x`, `η_y = c_y ψ_y` and `ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0}
P_{down N}` (Fig. 2e): `hor j`, `up j` and `down j` the left, upper and lower links at
`(a + j, b)`. Source: arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, Fig. 2e. -/
theorem globalConj_torusMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • (xiMeson S.P (fun j ↦ torusLeft (a + j, b))
          (fun j ↦ torusUp (a + j, b)) (fun j ↦ torusDown (a + j, b)) N *
        ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
          (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ
            fun i ↦ S.c (a + N, b) * ψ i))) * Ω := by
  rw [S.globalConj_torusWrapMeson hN hU hψ hΩ, sum_div_eq_zero (by omega), pow_zero, mul_one]

/-- **The transformed string up on the torus.** For the vertical string of `1 ≤ N < L` links in
the column `a` from `x = (a, b)` to `y = (a, b + N)`,
`Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ η_x† U_1 ⋯ U_N η_y Ω` with
`ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}`: `ver j` and `left j` the lower and left links at
`(a, b + j)`. An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and
`sgnfactors` (lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusVertMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • (xiVertMeson S.P (fun j ↦ torusDown (a, b + j))
          (fun j ↦ torusLeft (a, b + j)) N *
        ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
          (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ
            fun i ↦ S.c (a, b + N) * ψ i))) * Ω := by
  rw [S.globalConj_torusWrapVertMeson hN hU hψ hΩ, sum_div_eq_zero (by omega), pow_zero, mul_one]

/-- **The transformed string to the left on the torus.** For the horizontal string of
`1 ≤ N < L` links in the row `b` from `x = (a + N, b)` to the left to `y = (a, b)`, with matrices
`W` on the links (the adjoint link variables in the source),
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N ξ_𝓜 η_x† W_N ⋯ W_1 η_y Ω`, with `ξ_𝓜` the sign factor of the
string to the right from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_torusMeson`.
An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusLeftMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      Complex.I ^ N • (xiMeson S.P (fun j ↦ torusLeft (a + j, b))
          (fun j ↦ torusUp (a + j, b)) (fun j ↦ torusDown (a + j, b)) N *
        ((fun i ↦ ψd i * S.c (a + N, b)) ⬝ᵥ
          (((List.range N).reverse.map fun j : ℕ ↦ W ((a + j, b), false)).prod *ᵥ
            fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  rw [S.globalConj_torusWrapLeftMeson hN hW hψ hΩ, sum_succ_div_eq_zero hNL, pow_zero, mul_one]

/-- **The transformed string down on the torus.** For the vertical string of `1 ≤ N < L` links in
the column `a` from `x = (a, b + N)` down to `y = (a, b)`, with matrices `W` on the links,
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N ξ η_x† W_N ⋯ W_1 η_y Ω`, with `ξ` the sign factor of the string up
from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_torusVertMeson`. An extension of
the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255),
`mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusDownMeson {a b : ZMod L} {N : ℕ} (hNL : N < L) {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      Complex.I ^ N • (xiVertMeson S.P (fun j ↦ torusDown (a, b + j))
          (fun j ↦ torusLeft (a, b + j)) N *
        ((fun i ↦ ψd i * S.c (a, b + N)) ⬝ᵥ
          (((List.range N).reverse.map fun j : ℕ ↦ W ((a, b + j), true)).prod *ᵥ
            fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  rw [S.globalConj_torusWrapDownMeson hW hψ hΩ, sum_succ_div_eq_zero hNL, pow_zero, mul_one]

/-! ### Wilson loops around the torus -/

omit [Algebra ℂ R] in
/-- The sign factor of the closed string along a row: the two lower links at its ends coincide and
cancel. -/
private theorem xiMeson_self (a b : ZMod L) :
    xiMeson S.P (fun j ↦ torusLeft (a + j, b)) (fun j ↦ torusUp (a + j, b))
        (fun j ↦ torusDown (a + j, b)) L =
      ((List.range L).map fun j : ℕ ↦
        S.P (torusUp (a + j, b)) * S.P (torusLeft (a + j, b))).prod := by
  rw [xiMeson, ZMod.natCast_self, Nat.cast_zero, S.parity.mul_self, mul_one]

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
  obtain ⟨hz, hξ⟩ := S.horString a b L
  exact S.globalConj_wrapLoop hz (count_xiLinks_hor a b)
    ((hξ (by have := (Fact.out : 1 < L); omega)).trans (S.xiMeson_self a b)) hU hΩ rfl (by simp)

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
  obtain ⟨hz, hξ⟩ := S.vertString a b L
  exact S.globalConj_wrapLoop hz (count_xiLinks_vert a b) hξ hU hΩ rfl (by simp)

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
  obtain ⟨hz, hξ⟩ := S.horString a b L
  exact S.globalConj_wrapReversedLoop hz (count_xiLinks_hor a b)
    ((hξ (by have := (Fact.out : 1 < L); omega)).trans (S.xiMeson_self a b)) hW hΩ rfl (by simp)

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
  obtain ⟨hz, hξ⟩ := S.vertString a b L
  exact S.globalConj_wrapReversedLoop hz (count_xiLinks_vert a b) hξ hW hΩ rfl (by simp)

end Setup

end FermionElimination

end LGT

end
