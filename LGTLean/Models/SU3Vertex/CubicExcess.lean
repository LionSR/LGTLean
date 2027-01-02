/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicBasis
import LGTLean.Models.SU3Vertex.CubicDiagonal

/-!
# The cubic operator on a chain of kets as a real matrix with four parameters

The naive kets of a sector of a trivalent `SU(3)` vertex form a chain:
`chainKet σ t a b c d e f i`, for `0 ≤ i ≤ n = min d (min e f)`, has the powers
`a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers `d - i, e - i, f - i` of the
links `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `σ`, where `a b c = 0`. The
cubic operator `X` (`cubicOperator`) acts on it by a three-term formula with coefficients
`chainLower`, `chainDiagonal`, `chainUpper`.

One of `a, b, c` is zero, and one of `d - n, e - n, f - n` is zero. The four remaining numbers
form a term `s : Excess`, so that

  `(a + x) (b + x) (c + x) = A(x)`,   `(d - x) (e - x) (f - x) = B(x)`

with the cubic polynomials `A = s.A`, `B = s.B n`. This is the relation `Excess.IsChain`. The
result of the file is that the matrix of `X` in the kets is `4 C + const`, where
`C = s.cubic n 1 ρ` is the tridiagonal matrix with diagonal `B(j) - A(j) - ρ j` and off-diagonal
entries `B(j)`, `-A(j)`, and `ρ = (t + 1) (w + t + 2)`, `w = 3 n + a + b + c + d` with the
excesses `a, b, c, d` of `s`.

The three-term action is used for the missing-label problem of arXiv:2407.19181v2, lines 687–691.

## Main definitions

* `LGT.SU3Vertex.Excess.rho` — the coefficient `ρ` of the linear term.
* `LGT.SU3Vertex.Excess.IsChain` — the four excesses `s` and the length `n` describe the given
  chain.
* `LGT.SU3Vertex.Excess.offset` — the additive constant.

## Main results

* `LGT.SU3Vertex.Excess.exists_isChain` — every chain with `a b c = 0` has such a description.
* `LGT.SU3Vertex.Excess.IsChain.succ` — the same excesses describe the chain of length `n + 1`
  obtained by raising `d, e, f` by one.
* `LGT.SU3Vertex.Excess.IsChain.lower`, `LGT.SU3Vertex.Excess.IsChain.upper`,
  `LGT.SU3Vertex.Excess.IsChain.diagonal` — the three coefficients of the cubic operator.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- The coefficient `ρ = (t + 1) (w + t + 2)` of the linear term in the diagonal of the real cubic
matrix. -/
def rho (t : ℝ) : ℝ := (t + 1) * (s.w n + t + 2)

/-- The coefficient `ρ` is positive for `t ≥ 0`. -/
theorem rho_pos {t : ℝ} (ht : 0 ≤ t) : 0 < s.rho n t :=
  mul_pos (by linarith) (by linarith [s.w_bound n, Nat.cast_nonneg (α := ℝ) n])

/-- The excesses `s` and the length `n` describe the chain with powers `a + i, b + i, c + i` and
`d - i, e - i, f - i`, `0 ≤ i ≤ n`. The order of the entries in each of the two triples is
arbitrary. -/
structure IsChain (a b c d e f : ℕ) : Prop where
  /-- The chain has `n + 1` kets. -/
  length : chainLength d e f = n
  /-- The chain starts at index zero: one of the three increasing powers vanishes. -/
  first : a * b * c = 0
  /-- The sum of the six powers. -/
  weight : s.w n = a + b + c + (d : ℝ) + e + f
  /-- The product of the increasing powers is `A`. -/
  forward : ∀ x : ℝ, s.A x = (a + x) * (b + x) * (c + x)
  /-- The product of the decreasing powers is `B`. -/
  backward : ∀ x : ℝ, s.B n x = (d - x) * (e - x) * (f - x)

private theorem pair_exists (a b c : ℕ) (h : a * b * c = 0) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = a + (b : ℝ) + c ∧
      ∀ x : ℝ, x * (x + r) * (x + s) = (a + x) * (b + x) * (c + x) := by
  simp only [mul_eq_zero] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨b, c, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩
  · exact ⟨a, c, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩
  · exact ⟨a, b, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩

/-- For natural numbers with `a b c = 0` there are four excesses that describe the chain which
starts at `a, b, c, d, e, f` and has length `min d (min e f)`. -/
theorem exists_isChain {a b c : ℕ} (d e f : ℕ) (h : a * b * c = 0) :
    ∃ s : Excess, s.IsChain (chainLength d e f) a b c d e f := by
  let m := chainLength d e f
  have hd : m ≤ d := by unfold m chainLength; omega
  have he : m ≤ e := by unfold m chainLength; omega
  have hf : m ≤ f := by unfold m chainLength; omega
  have h0 : (d - m) * (e - m) * (f - m) = 0 := by
    simp only [mul_eq_zero, m, chainLength]
    omega
  obtain ⟨u, v, hu, hv, h1, h2⟩ := pair_exists a b c h
  obtain ⟨q, r, hq, hr, h3, h4⟩ := pair_exists (d - m) (e - m) (f - m) h0
  refine ⟨⟨u, v, q, r, hu, hv, hq, hr⟩, rfl, h, ?_, h2, ?_⟩
  · rw [Nat.cast_sub hd, Nat.cast_sub he, Nat.cast_sub hf] at h3
    change 3 * (m : ℝ) + u + v + q + r = _
    linarith
  · intro x
    change ((m : ℝ) - x) * (m - x + q) * (m - x + r) = _
    rw [h4, Nat.cast_sub hd, Nat.cast_sub he, Nat.cast_sub hf]
    ring

variable {s n} {a b c d e f : ℕ} (h : s.IsChain n a b c d e f)

include h in
/-- Raising `d, e, f` by one gives a chain with the same excesses and the length `n + 1`. -/
theorem IsChain.succ : s.IsChain (n + 1) a b c (d + 1) (e + 1) (f + 1) := by
  refine ⟨?_, h.first, ?_, h.forward, ?_⟩
  · rw [← h.length]
    unfold chainLength
    omega
  · have hw := h.weight
    unfold w at hw ⊢
    push_cast
    linarith
  · intro x
    have e' := h.backward (x - 1)
    unfold B at e' ⊢
    push_cast
    linear_combination e'

include h in
/-- The coefficient of the previous ket in the cubic operator, without its sign, is `4 A(i)`. -/
theorem IsChain.lower (i : ℕ) : chainLower a b c i = ((4 * s.A i : ℝ) : ℂ) := by
  rw [h.forward, chainLower]
  push_cast
  rfl

include h in
/-- The coefficient of the next ket in the cubic operator is `4 B(i)`, for `i ≤ n`. -/
theorem IsChain.upper {i : ℕ} (hi : i ≤ n) : chainUpper d e f i = ((4 * s.B n i : ℝ) : ℂ) := by
  have hn := h.length
  unfold chainLength at hn
  rw [h.backward, chainUpper, Nat.cast_sub (show i ≤ d by omega),
    Nat.cast_sub (show i ≤ e by omega), Nat.cast_sub (show i ≤ f by omega)]
  push_cast
  rfl

set_option maxHeartbeats 800000 in
-- Expand the cubic on the six powers both before and after the shift.
private theorem diagonal_shift (t a b c d e f i : ℂ) :
    diagonalCoefficient (a + i) (b + i) (c + i) (d - i) (e - i) (f - i) t =
      diagonalCoefficient a b c d e f t + 4 *
        ((d - i) * (e - i) * (f - i) - (a + i) * (b + i) * (c + i) -
          (t + 1) * (a + b + c + d + e + f + t + 2) * i - (d * e * f - a * b * c)) := by
  unfold diagonalCoefficient
  ring

/-- The constant `c₀` for which the diagonal coefficients of the cubic operator are
`c₀ + 4 (B(i) - A(i) - ρ i)`. It depends on the order of the six powers. -/
def offset (s : Excess) (n t a b c d e f : ℕ) : ℝ :=
  (chainDiagonal t a b c d e f 0).re - 4 * (s.B n 0 - s.A 0)

include h in
/-- The diagonal coefficient of the cubic operator on ket `i ≤ n` is
`s.offset n t a b c d e f + 4 (B(i) - A(i) - ρ i)`, with `ρ = s.rho n t`. -/
theorem IsChain.diagonal (t : ℕ) {i : ℕ} (hi : i ≤ n) :
    chainDiagonal t a b c d e f i =
      ((s.offset n t a b c d e f + 4 * s.diagonalAt n 1 (s.rho n t) i : ℝ) : ℂ) := by
  have hn := h.length
  unfold chainLength at hn
  rw [offset, diagonalAt, rho, h.weight, h.forward, h.forward, h.backward, h.backward]
  push_cast
  rw [chainDiagonal_real, chainDiagonal, chainDiagonal, Nat.cast_sub (show i ≤ d by omega),
    Nat.cast_sub (show i ≤ e by omega), Nat.cast_sub (show i ≤ f by omega)]
  push_cast
  simp only [Nat.sub_zero]
  rw [diagonal_shift]
  ring_nf

end LGT.SU3Vertex.Excess
