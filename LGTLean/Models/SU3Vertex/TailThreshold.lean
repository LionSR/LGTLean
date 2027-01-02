/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CircuitValues

/-!
# From the two polynomial tests to tail decay

If the tail were too large, the two upper bounds would both
majorize the squared coupling. The linear combination would then
contradict the strict first lower bound.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

private theorem combine {a b c d L U X Y r : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hl : L < r) (hu : U ≤ r) (hx : r ≤ X)
    (h : X * (a + b) + Y * (c + d) ≤ L * (a + c) + U * (b + d)) : Y < r := by
  by_contra! hy
  linarith only [h, mul_le_mul_of_nonneg_right hx (add_nonneg ha.le hb),
    mul_le_mul_of_nonneg_right hy (add_nonneg hc hd),
    mul_lt_mul_of_pos_right hl (add_pos_of_pos_of_nonneg ha hc),
    mul_le_mul_of_nonneg_right hu (add_nonneg hb hd)]

private theorem cancel_scale {x r : ℝ} (h : 80 * x ^ 2 < 16 * r) : 5 * x ^ 2 < r := by
  linarith only [h]

theorem Checked.threshold {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i) {r : ℝ} (hr : 0 ≤ r)
    (hl : firstBound s (left c z) (right c z) (z 6) < 16 * r)
    (hu : s = true → secondBound (left c z) (right c z) (z 6) ≤ 16 * r)
    (hx : 16 * r ≤ 16 * fullBound c z) :
    5 * (envelope c).value z ^ 2 < r := by
  have hn : 0 < spanSize z := by
    unfold spanSize
    linarith only [hz 4, hz 5]
  have hh := h.bound hz
  simp only [upper_value, lower_value, a_value, b_value, c_value, d_value] at hh
  let U := if s then secondBound (left c z) (right c z) (z 6) else 0
  have hU : U ≤ 16 * r := by
    unfold U
    split
    · exact hu ‹_›
    · positivity
  obtain ⟨ha, hb, hc, hd⟩ := weights_pos s hn (hz 6) (skew_nonneg c hz)
  have hy := combine ha hb hc hd hl hU hx (Y := 80 * (envelope c).value z ^ 2) (by
    unfold U
    rw [ite_mul, zero_mul]
    exact hh)
  exact cancel_scale (x := (envelope c).value z) (r := r) hy

private theorem weak_bound {r σ x : ℝ} (hσ : 0 < σ) (hr : r ≤ σ ^ 2) (hg : 5 * x ^ 2 < r) :
    x ≤ 9 * σ / 20 := by
  by_contra! hn
  have ht := pow_le_pow_left₀ (by positivity) hn.le 2
  linarith only [ht, hg, hr, sq_nonneg σ]

/-- The common bound on column mass, in units of the coupling. -/
theorem Checked.weak {c : Chamber} {s : Bool} (h : Checked c s)
    {z : Fin 7 → ℝ} (hz : ∀ i, 0 ≤ z i)
    {r σ a b u v l : ℝ} (hσ : 0 < σ) (hr : r ≤ σ ^ 2)
    (hx : 16 * r ≤ 16 * fullBound c z)
    (hw : localWindow s (left c z) (right c z) (z 6))
    (hs : separation s (left c z) (right c z) (z 6))
    (hk : strength s (left c z) (right c z) (z 6))
    (he : localContact s (left c z) (right c z) (z 6) r a b u v l) :
    (envelope c).value z ≤ 9 * σ / 20 := by
  exact weak_bound (x := (envelope c).value z) hσ hr (h.threshold hz (Contact.hr he).le
    (local_first hw he) (by rintro rfl; exact local_second hw he hs hk) hx)

end LGT.SU3Vertex.LoopChart.Shooting

end
