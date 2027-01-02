/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Realization.ExteriorFlux.Residue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordering of the first strong-coupling coefficient of the string tension in the charge

Del Debbio, Panagopoulos, Rossi and Vicari (DPRV), arXiv:hep-th/0111090v3,
`final2.tex` lines 1017–1054, (3.9)–(3.11), give a formula for the coefficient `e₄(N, a)` of the
first relative correction to the tension of a string with the charge of the `a`-th exterior power of
`SU(N)`. They compare the charges two and one in (3.14). Here the coefficients of any two charges
are compared, directly from their formula:

  `(b (N - b) - a (N - a)) / (N - 1)² ≤ e₄(N, b) - e₄(N, a)` if `a (N - a) ≤ b (N - b)`,

for `1 ≤ a, b ≤ N - 1`; in particular `e₄(N, a) < e₄(N, b)` for `1 ≤ a < b ≤ N / 2`. This is algebra
about the coefficient, independent of the validity of a perturbative expansion. All variables are
real; the representation theory uses integers.

The formula is a sum over the two orientations of a plaquette on the string and, in each, over the
two irreducible summands of the product of `Λ^a` with the defining representation: `Λ^{a+1}`, with
the fraction `(N - a) / (N (a + 1))` of the dimension, and its complement, with the energy
denominators `lowerGap` and `upperGap`. The weighted mean of the two Casimir shifts is zero. Hence,
after the contribution `2 / plaquetteGap` of the vacuum is subtracted, `-e₄` is a positive multiple
of a sum of two reciprocals, `1 / (lowerGap · upperGap)` at `a` and at `N - a`.

## Main definitions

* `LGT.YangMills.DPRV.e4`: the coefficient `e₄`.
* `LGT.YangMills.DPRV.response`: the sum of the two reciprocals.

## Main results

* `LGT.YangMills.DPRV.e4_eq_response`: the reduced formula.
* `LGT.YangMills.DPRV.e4_sub_lower`, `LGT.YangMills.DPRV.e4_lt`: the comparison of two charges.
-/

noncomputable section

namespace LGT.YangMills.DPRV

open RepFunctions

/-- The electric energy `2 (n - 1) (n + 1) / n` of one plaquette, four times the Casimir of the
defining representation of `SU(n)`. -/
def plaquetteGap (n : ℝ) : ℝ := 2 * (n - 1) * ((n + 1) / n)

/-- The energy denominator `plaquetteGap n - a (n + 1) / n` of a plaquette with one link on a string
of the charge `a`, if this link then carries the exterior power of the degree `a + 1`. -/
def lowerGap (n a : ℝ) : ℝ := plaquetteGap n - (n + 1) / n * a

/-- The energy denominator `plaquetteGap n + (n - a) / n` of a plaquette with one link on a string
of the charge `a`, if this link then carries the other irreducible summand of the product of the
`a`-th exterior power with the defining representation. -/
def upperGap (n a : ℝ) : ℝ := plaquetteGap n + (n - a) / n

/-- The fraction `(n - a) / (n (a + 1))` of the dimension of `Λ^a ⊗ ℂ^n` that belongs to
`Λ^{a+1}`. -/
def exteriorWeight (n a : ℝ) : ℝ := (n - a) / (n * (a + 1))

/-- The contribution of one orientation of the plaquette: the reciprocals of the two energy
denominators weighted by the fractions of the dimension. The opposite orientation has the charge
`n - a`. -/
def channel (n a : ℝ) : ℝ :=
  exteriorWeight n a / lowerGap n a + (1 - exteriorWeight n a) / upperGap n a

/-- DPRV, arXiv:hep-th/0111090v3, `e4`, (3.10)–(3.11), after dividing
the dimensions by `N binom(N,a)` and inserting the Casimir values. -/
def e4 (n a : ℝ) : ℝ :=
  8 * n ^ 4 / ((n + 1) / n * a * (n - a) / 2) *
    (2 / plaquetteGap n - (channel n a + channel n (n - a)))

/-- The energy of one plaquette is four times the quadratic Casimir `(N² - 1) / (2 N)` of the
defining representation. -/
theorem plaquetteGap_eq (N : ℕ) :
    plaquetteGap N = 4 * fundamentalCasimir (Fin N) := by
  rw [plaquetteGap, fundamentalCasimir, Fintype.card_fin]
  ring

/-- The coefficient `e₄` at integers `N` and `a` in terms of the Casimirs of the `a`-th exterior
power and of the defining representation. -/
theorem e4_eq (N a : ℕ) :
    e4 N a = 8 * (N : ℝ) ^ 4 / exteriorCasimir N a *
      (1 / (2 * fundamentalCasimir (Fin N)) - (channel N a + channel N (N - a : ℝ))) := by
  rw [e4, plaquetteGap_eq, exteriorCasimir]
  ring

variable {n a b : ℝ}

private theorem gap_bounds (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    0 < plaquetteGap n ∧ plaquetteGap n / 2 ≤ lowerGap n a ∧
      lowerGap n a ≤ plaquetteGap n ∧ plaquetteGap n ≤ upperGap n a ∧
      lowerGap n a * upperGap n a ≤ plaquetteGap n ^ 2 := by
  have hn : 0 < n := by linarith
  have hα : 1 ≤ (n + 1) / n := (le_div_iff₀ hn).mpr (by linarith)
  have hd : 0 < plaquetteGap n := by
    unfold plaquetteGap
    have : 0 < n - 1 := by linarith
    positivity
  have hL : plaquetteGap n / 2 ≤ lowerGap n a := by
    unfold lowerGap plaquetteGap
    linarith only [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ (n + 1) / n)]
  have hU : plaquetteGap n ≤ upperGap n a :=
    le_add_of_nonneg_right (div_nonneg (by linarith) hn.le)
  have hl : lowerGap n a ≤ plaquetteGap n - 1 :=
    sub_le_sub_left (one_le_mul_of_one_le_of_one_le hα ha) _
  have hu : upperGap n a ≤ plaquetteGap n + 1 :=
    add_le_add_right ((div_le_one hn).mpr (by linarith)) _
  refine ⟨hd, hL, by linarith only [hl], hU, ?_⟩
  refine (mul_le_mul hl hu (hd.le.trans hU) (by linarith only [hd, hL, hl])).trans ?_
  linarith only

private theorem gaps_pos (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    0 < lowerGap n a ∧ 0 < upperGap n a := by
  obtain ⟨hd, hl, _, hu, _⟩ := gap_bounds ha ha'
  exact ⟨(half_pos hd).trans_le hl, hd.trans_le hu⟩

private theorem two_channels {D x y : ℝ} (hD : 0 < D) (hx : 0 < x)
    (hy : 0 < y) (h : 0 < D - x) :
    y / (x + y) / (D - x) + (1 - y / (x + y)) / (D + y) =
      1 / D + x * y / D * (1 / ((D - x) * (D + y))) := by
  field_simp
  ring

/-- For `1 ≤ a ≤ n - 1` the contribution of one orientation is `1 / plaquetteGap n`, half the
contribution of the vacuum, plus the positive number
`((n + 1) / n) a ((n - a) / n) / plaquetteGap n · 1 / (lowerGap n a · upperGap n a)`. -/
theorem channel_eq (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    channel n a = 1 / plaquetteGap n +
      ((n + 1) / n * a * ((n - a) / n)) / plaquetteGap n *
        (1 / (lowerGap n a * upperGap n a)) := by
  have hn : 0 < n := by linarith
  have ha₀ : 0 < a := by linarith
  have hb : 0 < n - a := by linarith
  have hp : exteriorWeight n a = ((n - a) / n) / ((n + 1) / n * a + (n - a) / n) := by
    unfold exteriorWeight
    field_simp
    ring
  rw [channel, hp]
  exact two_channels (gap_bounds ha ha').1 (by positivity) (by positivity) (gaps_pos ha ha').1

/-- The sum `1 / (lowerGap n a · upperGap n a) + 1 / (lowerGap n (n - a) · upperGap n (n - a))` over
the two orientations. -/
def response (n a : ℝ) : ℝ :=
  1 / (lowerGap n a * upperGap n a) + 1 / (lowerGap n (n - a) * upperGap n (n - a))

/-- For `1 ≤ a ≤ n - 1` the coefficient is `e₄(n, a) = -(16 n³ / plaquetteGap n) · response n a`. -/
theorem e4_eq_response (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    e4 n a = -(16 * n ^ 3 / plaquetteGap n) * response n a := by
  have hn : 0 < n := by linarith
  have ha₀ : 0 < a := by linarith
  have hb : 0 < n - a := by linarith
  have hD := (gap_bounds ha ha').1
  have h₁ : 1 ≤ n - a := by linarith
  have h₂ : n - a ≤ n - 1 := by linarith
  have ⟨h₃, h₄⟩ := gaps_pos ha ha'
  have ⟨h₅, h₆⟩ := gaps_pos h₁ h₂
  rw [e4, channel_eq ha ha', channel_eq h₁ h₂, sub_sub_cancel, response]
  field_simp
  ring

/-- For `1 ≤ a ≤ n - 1` the number `response n a` lies between `2 / plaquetteGap²` and
`4 / plaquetteGap²`. -/
theorem response_mem_Icc (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    response n a ∈ Set.Icc (2 / plaquetteGap n ^ 2) (4 / plaquetteGap n ^ 2) := by
  have h (b : ℝ) (hb : 1 ≤ b) (hb' : b ≤ n - 1) :
      1 / (lowerGap n b * upperGap n b) ∈
        Set.Icc (1 / plaquetteGap n ^ 2) (2 / plaquetteGap n ^ 2) := by
    obtain ⟨hd, hl, _, hu, hp⟩ := gap_bounds hb hb'
    obtain ⟨hl', hu'⟩ := gaps_pos hb hb'
    refine ⟨one_div_le_one_div_of_le (by positivity) hp, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul hl hu hd.le hl'.le]
  have h₁ := h a ha ha'
  have h₂ := h (n - a) (by linarith) (by linarith)
  unfold response
  constructor
  · have hle := add_le_add h₁.1 h₂.1
    rwa [← add_div, one_add_one_eq_two] at hle
  · have hle := add_le_add h₁.2 h₂.2
    rwa [← add_div, show (2 : ℝ) + 2 = 4 by norm_num] at hle

/-- For `1 ≤ a ≤ n - 1` the coefficient satisfies `e₄(n, a) ≤ -4`. -/
theorem neg_e4_ge_four (ha : 1 ≤ a) (ha' : a ≤ n - 1) : 4 ≤ -e4 n a := by
  have hn : 0 < n := by linarith
  have hD := (gap_bounds ha ha').1
  have hle : plaquetteGap n ≤ 2 * n := by
    unfold plaquetteGap
    field_simp
    linarith only
  rw [e4_eq_response ha ha', neg_mul, neg_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (response_mem_Icc ha ha').1 (by positivity))
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ hD.le hle 3]

private def L (n a : ℝ) := lowerGap n a * lowerGap n (n - a)
private def H (n a : ℝ) := upperGap n a * upperGap n (n - a)

private theorem response_mul (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    response n a * L n a * H n a =
      lowerGap n a * upperGap n a + lowerGap n (n - a) * upperGap n (n - a) := by
  have ⟨h₁, h₂⟩ := gaps_pos ha ha'
  have ⟨h₃, h₄⟩ := gaps_pos (n := n) (a := n - a) (by linarith) (by linarith)
  unfold response L H
  field_simp
  ring

private theorem response_compare (ha : 1 ≤ a) (ha' : a ≤ n - 1)
    (hb : 1 ≤ b) (hb' : b ≤ n - 1) (hp : a * (n - a) ≤ b * (n - b)) :
    response n b * L n b ≤ response n a * L n a := by
  have hn : 0 < n := by linarith
  have ⟨_, h₁⟩ := gaps_pos ha ha'
  have ⟨_, h₂⟩ := gaps_pos (n := n) (a := n - a) (by linarith) (by linarith)
  have ⟨h₃, h₄⟩ := gaps_pos hb hb'
  have ⟨h₅, h₆⟩ := gaps_pos (n := n) (a := n - b) (by linarith) (by linarith)
  have hh : H n a ≤ H n b := by
    have h : H n b - H n a = (b * (n - b) - a * (n - a)) / n ^ 2 := by
      unfold H upperGap
      ring
    exact sub_nonneg.mp (h.symm ▸ div_nonneg (sub_nonneg.mpr hp) (sq_nonneg n))
  apply le_of_mul_le_mul_right _ (show 0 < H n a from mul_pos h₁ h₂)
  refine (mul_le_mul_of_nonneg_left hh (by unfold response L; positivity)).trans ?_
  rw [response_mul ha ha', response_mul hb hb', ← sub_nonneg]
  convert mul_nonneg (show 0 ≤ 2 * (n + 1) / n ^ 2 by positivity)
    (sub_nonneg.mpr hp) using 1
  unfold lowerGap upperGap
  ring

/-- **Ordering of the first correction at all charges.** For `1 ≤ a, b ≤ N - 1` with
`a (N - a) ≤ b (N - b)` the difference `e₄(N, b) - e₄(N, a)` of the DPRV coefficients is at least
`(b (N - b) - a (N - a)) / (N - 1)²`. Compare arXiv:hep-th/0111090v3, (3.13)–(3.14), where the
difference is evaluated for `a=1, b=2`. -/
theorem e4_sub_lower (ha : 1 ≤ a) (ha' : a ≤ n - 1)
    (hb : 1 ≤ b) (hb' : b ≤ n - 1) (hp : a * (n - a) ≤ b * (n - b)) :
    (b * (n - b) - a * (n - a)) / (n - 1) ^ 2 ≤ e4 n b - e4 n a := by
  let q := b * (n - b) - a * (n - a)
  let α := (n + 1) / n
  have hq : 0 ≤ q := sub_nonneg.mpr hp
  have hn : 0 < n := by linarith
  have hα : 0 < α := by unfold α; positivity
  have hD := (gap_bounds ha ha').1
  have hL : L n b - L n a = α ^ 2 * q := by
    unfold L lowerGap α q
    ring
  have hmul : -e4 n b * L n b ≤ -e4 n a * L n a := by
    simpa only [e4_eq_response ha ha', e4_eq_response hb hb', neg_mul, neg_neg, mul_assoc]
      using mul_le_mul_of_nonneg_left (response_compare ha ha' hb hb' hp)
        (show 0 ≤ 16 * n ^ 3 / plaquetteGap n by positivity)
  have h : 4 * (α ^ 2 * q) ≤ (e4 n b - e4 n a) * L n a := by
    refine (mul_le_mul_of_nonneg_right (neg_e4_ge_four hb hb') (by positivity)).trans ?_
    rw [← hL]
    linarith only [hmul]
  have ⟨h₁, _, h₂, _⟩ := gap_bounds ha ha'
  have h₃ := (gaps_pos ha ha').1
  have h₄ := (gaps_pos (n := n) (a := n - a) (by linarith) (by linarith)).1
  have hpos : 0 < L n a := mul_pos h₃ h₄
  have hdiff := nonneg_of_mul_nonneg_left (le_trans (by positivity) h) hpos
  have hL' : L n a ≤ plaquetteGap n ^ 2 := by
    rw [sq]
    exact mul_le_mul h₂ (gap_bounds (n := n) (a := n - a) (by linarith) (by linarith)).2.2.1
      h₄.le h₁.le
  have he := h.trans (mul_le_mul_of_nonneg_left hL' hdiff)
  change 4 * (α ^ 2 * q) ≤ _ * (2 * (n - 1) * α) ^ 2 at he
  have hn' : 0 < n - 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * α ^ 2 by positivity)
  change 4 * α ^ 2 * q ≤ _
  linarith only [he]

/-- For `1 ≤ a < b ≤ n / 2` the coefficient increases strictly with the charge:
`e₄(n, a) < e₄(n, b)`. -/
theorem e4_lt (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n / 2) :
    e4 n a < e4 n b := by
  have hp : a * (n - a) < b * (n - b) := by
    linarith only [mul_pos (sub_pos.mpr hab) (show 0 < n - b - a by linarith)]
  have hn : 0 < n - 1 := by linarith
  exact sub_pos.mp ((div_pos (sub_pos.mpr hp) (by positivity)).trans_le
    (e4_sub_lower ha (by linarith) (ha.trans hab.le) (by linarith) hp.le))

end LGT.YangMills.DPRV
