/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicBasis
import LGTLean.Models.SU3Vertex.CubicDiagonal

/-!
# The excesses of a chain of naive kets

Take the three powers that increase and subtract their initial minimum.
Do the same for the three powers that decrease. In each triple one value
is now zero. This leaves four excesses. The cubic on the naive kets is,
up to the factor four and an additive scalar, the real cubic determined by
these four numbers, the length of the chain and the baryon number.

We use the three-term action in `CubicSpectrum.lean` for the missing-label
problem of arXiv:2407.19181v2, lines 687–691.
-/

open Matrix ManyBody.ThreeTerm

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ)

/-- The coefficient of the linear potential in the real cubic. -/
def rho (t : ℝ) : ℝ := (t + 1) * (s.w n + t + 2)

theorem rho_pos {t : ℝ} (ht : 0 ≤ t) : 0 < s.rho n t :=
  mul_pos (by linarith) (by linarith [s.w_bound n, Nat.cast_nonneg (α := ℝ) n])

/-- The same four excesses will be used for successive lengths. The order of
the entries in each of the two triples can be arbitrary. -/
structure IsChain (a b c d e f : ℕ) : Prop where
  length : chainLength d e f = n
  first : a * b * c = 0
  weight : s.w n = a + b + c + (d : ℝ) + e + f
  forward : ∀ x : ℝ, s.A x = (a + x) * (b + x) * (c + x)
  backward : ∀ x : ℝ, s.B n x = (d - x) * (e - x) * (f - x)

private theorem pair_exists (a b c : ℕ) (h : a * b * c = 0) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r + s = a + (b : ℝ) + c ∧
      ∀ x : ℝ, x * (x + r) * (x + s) = (a + x) * (b + x) * (c + x) := by
  simp only [mul_eq_zero] at h
  rcases h with (rfl | rfl) | rfl
  · exact ⟨b, c, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩
  · exact ⟨a, c, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩
  · exact ⟨a, b, by positivity, by positivity, by simp, fun x ↦ by push_cast; ring⟩

/-- Every chain starting at the left endpoint has such a description. -/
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
theorem IsChain.lower (i : ℕ) : chainLower a b c i = ((4 * s.A i : ℝ) : ℂ) := by
  rw [h.forward, chainLower]
  push_cast
  rfl

include h in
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

/-- The additive scalar depends on the ordered triples. -/
def offset (s : Excess) (n t a b c d e f : ℕ) : ℝ :=
  (chainDiagonal t a b c d e f 0).re - 4 * (s.B n 0 - s.A 0)

include h in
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
