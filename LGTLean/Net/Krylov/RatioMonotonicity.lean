/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioSlope

/-!
# Inequalities preserved by the ratio map of a four-term recurrence

For coefficients `D : RatioData n`, that is, for positive sequences `X, Y, p, q` with
`X 0 = Y (n+1) = 0`, the ratios `r i = X (i+1) z (i+1) / (Y i z i)` of a positive solution `z` of
the corresponding four-term equations satisfy
`r i = (p i + X i / r (i-1)) / (q i + Y (i+1) r (i+1))`. Normalized ratios `u` and the ratios
`r = D.raw u` differ by the factor `p i / q i`, and the map in terms of `u` is `D.weights.update`.

The file shows that this map takes the inequalities

  `r i ≤ r (i+1)`,  `X (i+1) r (i+1) ≤ X (i+2) r i`,  `Y (i+1) r (i+1) ≤ Y i r i`

(`Shape (· ≤ ·)`, for `i < n`) to the corresponding strict ones, provided that `u i` and `1 / u i`
are at most `16/15` and that every two consecutive rows satisfy polynomial inequalities in their
coefficients (`Regular`). For the increasing direction (`Forward`) these are `p i < p (i+1)`,
`X i p (i+1) ≤ X (i+1) p i`, `X (i+1) < X (i+2)` and two bounds `Slope` on the relative growth of
numerators and denominators; the conditions for the decreasing direction are the same with `X`, `p`
and `Y`, `q` exchanged.

## Main definitions

* `ManyBody.FourTerm.RatioData.Regular`: the conditions on consecutive rows.
* `ManyBody.FourTerm.RatioData.Shape`: the inequalities on the ratios.

## Main results

* `ManyBody.FourTerm.RatioData.Regular.start`: the constant normalized sequence satisfies the
  inequalities.
* `ManyBody.FourTerm.RatioData.Regular.step`: the map preserves them, with strict inequalities.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

/-- The conditions on two consecutive rows, read in one direction. Here `u, U, W` are three
consecutive factors of one kind and `v, V` two consecutive ones of the other kind, listed in the
reading direction; `p, P` and `q, Q` are the remaining coefficients of the two rows. -/
structure Forward (u U W v V p P q Q : ℝ) : Prop where
  /-- The growth conditions for the numerators. -/
  first : Growth u U p P q
  /-- The factors `U`, `W` strictly increase. -/
  larger : U < W
  /-- The bound on the relative growth of the numerators, with the constant `3`. -/
  num : Slope u U p P q U W 3
  /-- The bound on the relative decrease of the denominators, with the constant `5`. -/
  den : Slope V v Q q P U W 5

variable {u U W w v V p P q Q a b c d : ℝ}

/-- If two consecutive rows satisfy the conditions in both directions, the new ratios `r`, `R` at
the two sites satisfy `r < R`, `U R < W r` and `v R < w r`. -/
theorem Forward.advance (h : Forward u U W v V p P q Q)
    (g : Forward V v w U u Q q P p) (h₁ : Admissible u U p q a b) (h₂ : Admissible V v Q P d c) :
    let r := (p + u * a) / (q + v * c)
    let R := (P + U * b) / (Q + V * d)
    r < R ∧ U * R < W * r ∧ v * R < w * r := by
  dsimp only
  obtain ⟨hr, hR⟩ := h.first.rise h₁
  obtain ⟨hs, hS⟩ := g.first.rise h₂
  have hp := hr.trans hR
  have hq := hs.trans hS
  refine ⟨(div_lt_div_iff₀ hq hs).mpr ((mul_lt_mul_of_pos_right hR hs).trans
    (mul_lt_mul_of_pos_left hS hp)), ?_, ?_⟩
  · exact combine_slopes h.first.pos h.larger hr hp hs hq
      (h.first.limit h₁ h.first.pos h.larger h.num)
      (g.first.limit h₂ h.first.pos h.larger h.den)
  · have hh := combine_slopes g.first.pos g.larger hs hq hr hp
      (g.first.limit h₂ g.first.pos g.larger g.num)
      (h.first.limit h₁ g.first.pos g.larger g.den)
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hr hp] at hh
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hs hq]
    rwa [mul_right_comm, mul_right_comm w]

namespace RatioData

variable {n : ℕ} (D : RatioData n)

/-- Every two consecutive rows satisfy the conditions `Forward` in both directions of reading. -/
def Regular : Prop :=
  ∀ i, i < n →
    Forward (D.x i) (D.x (i + 1)) (D.x (i + 2)) (D.y (i + 1)) (D.y (i + 2))
      (D.p i) (D.p (i + 1)) (D.q i) (D.q (i + 1)) ∧
    Forward (D.y (i + 2)) (D.y (i + 1)) (D.y i) (D.x (i + 1)) (D.x i)
      (D.q (i + 1)) (D.q i) (D.p (i + 1)) (D.p i)

/-- The ratios `r` satisfy, for `i < n` and a relation `rel` (`≤` or `<`), `r i` versus `r (i+1)`,
`X (i+1) r (i+1)` versus `X (i+2) r i`, and `Y (i+1) r (i+1)` versus `Y i r i`. -/
def Shape (rel : ℝ → ℝ → Prop) (r : ℕ → ℝ) : Prop :=
  ∀ i, i < n → rel (r i) (r (i + 1)) ∧
    rel (D.x (i + 1) * r (i + 1)) (D.x (i + 2) * r i) ∧
    rel (D.y (i + 1) * r (i + 1)) (D.y i * r i)

variable {D} {r : ℕ → ℝ}

theorem Shape.weak (h : D.Shape (· < ·) r) : D.Shape (· ≤ ·) r :=
  fun i hi ↦ ⟨(h i hi).1.le, (h i hi).2.1.le, (h i hi).2.2.le⟩

/-- The ratios `p i / q i`, which belong to the constant normalized sequence one, satisfy the
strict inequalities. -/
theorem Regular.start (h : D.Regular) : D.Shape (· < ·) (D.raw (D.weights.iterate 0)) := by
  intro i hi
  obtain ⟨ha, hb⟩ := h i hi
  have hh := ha.advance hb (Admissible.zero ha.first.other) (Admissible.zero hb.first.other)
  simpa only [raw, Interaction.iterate, mul_one, mul_zero, add_zero] using hh

/-- The reciprocal ratios at `i - 1` and `i` are admissible inputs for the comparison of the
numerators of two consecutive sites. -/
theorem Shape.prev (h : D.Shape (· ≤ ·) (D.raw r)) (hr : Balanced n r) {i : ℕ} (hi : i ≤ n) :
    Admissible (D.x i) (D.x (i + 1)) (D.p i) (D.q i)
      (D.raw r (i - 1))⁻¹ (D.raw r i)⁻¹ := by
  have hp := D.raw_pos hr hi
  have hq := D.raw_pos hr (show i - 1 ≤ n by omega)
  have h₁ : D.raw r (i - 1) ≤ D.raw r i ∧ D.x i * D.raw r i ≤ D.x (i + 1) * D.raw r (i - 1) := by
    cases i with
    | zero => simp [D.left, (mul_pos (D.xp _ hi) hp).le]
    | succ i =>
      rw [Nat.add_sub_cancel]
      exact ⟨(h i hi).1, (h i hi).2.1⟩
  refine ⟨(inv_pos.mpr hp).le, (inv_le_inv₀ hp hq).mpr h₁.1, ?_, ?_⟩
  · rw [raw, mul_inv_rev, inv_div]
    have h₂ := (hr i hi).2.2
    have hp' := D.pp _ hi
    have hq' := D.qp _ hi
    calc
      _ = D.q i * (r i)⁻¹ := by field_simp
      _ ≤ D.q i * 2 := mul_le_mul_of_nonneg_left (by linarith only [h₂]) hq'.le
      _ = _ := mul_comm _ _
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hq hp]
    exact h₁.2

/-- The ratios at `i + 2` and `i + 1` are admissible inputs for the comparison of the denominators
of two consecutive sites. -/
theorem Shape.next (h : D.Shape (· ≤ ·) (D.raw r)) (hr : Balanced n r) {i : ℕ} (hi : i < n) :
    Admissible (D.y (i + 2)) (D.y (i + 1)) (D.q (i + 1)) (D.p (i + 1))
      (D.raw r (min (i + 2) n)) (D.raw r (i + 1)) := by
  have hp := D.raw_pos hr (show i + 1 ≤ n from hi)
  have h₁ : D.raw r (i + 1) ≤ D.raw r (min (i + 2) n) ∧
      D.y (i + 2) * D.raw r (min (i + 2) n) ≤ D.y (i + 1) * D.raw r (i + 1) := by
    by_cases ht : i + 2 ≤ n
    · rw [min_eq_left ht]
      exact ⟨(h (i + 1) ht).1, (h (i + 1) ht).2.2⟩
    rw [min_eq_right (by omega : n ≤ i + 2), show i + 2 = n + 1 by omega, D.right,
      zero_mul]
    exact ⟨(congrArg (D.raw r) (show i + 1 = n by omega)).le, (mul_pos (D.yp _ hi) hp).le⟩
  refine ⟨hp.le, h₁.1, ?_, h₁.2⟩
  have h₂ := (hr (i + 1) hi).2.1
  have hp' := D.pp (i + 1) hi
  have hq' := D.qp (i + 1) hi
  calc
    _ = D.p (i + 1) * r (i + 1) := by rw [raw]; field_simp
    _ ≤ D.p (i + 1) * 2 := mul_le_mul_of_nonneg_left (by linarith only [h₂]) hp'.le
    _ = _ := mul_comm _ _

/-- If the ratios belonging to `r` satisfy the weak inequalities, and `r` and its reciprocal are at
most `16/15`, the ratios belonging to the updated sequence satisfy the strict inequalities. -/
theorem Regular.step (h : D.Regular) (hr : Balanced n r) (hc : D.Shape (· ≤ ·) (D.raw r)) :
    D.Shape (· < ·) (D.raw (D.weights.update r)) := by
  intro i hi
  obtain ⟨ha, hb⟩ := h i hi
  have hh := ha.advance hb (hc.prev hr hi.le) (hc.next hr hi)
  rw [D.raw_update _ hi.le, D.raw_update _ (show i + 1 ≤ n from hi),
    Nat.add_sub_cancel, min_eq_left hi]
  exact hh

end RatioData

end ManyBody.FourTerm

end
