/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalEndpoints

/-!
# The untwisted and the twisted trace at the transition

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`).

For groups of large order the energy per plaquette `e(b)` has a corner at `a = λ b`
(`HasCornerSlopes`). At a point `(a, b)` of this line, and for a multiple `c > 0` in a suitable
range, put `p = c (2 a + b - e(b))` and `M = 2 j`. Then for all large `j`, up to the error
`e^{-M / 512}`,

* `e^{-M³ p} tr e^{M S} = q + 1` at the couplings `c a`, `c b` of the Potts matrix `S`;
* the same quantity with some nontrivial twist is `1`.

In particular this holds at three temperatures with one reference energy, which is the hypothesis
for the count of the low levels in `LGTLean/Examples/CriticalLevels.lean`. The bound on `j` can
depend on `c`.

## Main results

* `LGT.AbelianPotts.eventually_twoTraces_at_corner`: the statement above.
* `LGT.AbelianPotts.eventually_threeTraces`: the same at the multiples `u`, `2 u`, `3 u`, with
  `u a = 8 log q`.
-/

open Filter Topology Set

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Nontrivial (Dual G)]
  {a b c l r p lam : ℝ} {e : ℝ → ℝ}

private theorem eventually_trace_error (b q l r : ℝ) :
    ∀ᶠ M : ℕ in atTop, let η := Real.exp (-(M : ℝ) / 256)
      (1 + 6 * b * (1 + 6 * b)) * Real.exp (-(M : ℝ) / 128) ≤ η ∧
      2 * ((M : ℝ) ^ 3 * η) * (r - l) ≤ 1 / 2 ∧ η < 1 ∧
      2 * η + 2 * ((M : ℝ) ^ 3 * η) * (4 * (q + 1)) * (r - l) ≤
        Real.exp (-(M : ℝ) / 512) := by
  have h := eventually_exp_div_le (by norm_num : (0 : ℝ) < 256) (by norm_num : (256 : ℝ) < 512)
  filter_upwards [eventually_exp_const_le (by norm_num : (0 : ℝ) < 128)
      (by norm_num : (128 : ℝ) < 256) (1 + 6 * b * (1 + 6 * b)),
    h (2 * (r - l)) 3, h (2 + 8 * (q + 1) * (r - l)) 3,
    eventually_exp_small (by norm_num : (0 : ℝ) < 512) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with M h₁ h₂ h₃ h₄ hm
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have h3 : 1 ≤ (M : ℝ) ^ 3 := one_le_pow₀ hm'
  exact ⟨h₁, by linarith only [h₂, h₄], Real.exp_lt_one_iff.mpr (by linarith only [hm']),
    by linarith only [h₃, le_mul_of_one_le_left (Real.exp_pos (-(M : ℝ) / 256)).le h3]⟩

/-- Let the energy have a corner at `a = lam b`, let `c > 0` and `l < 0 < r`. Suppose that
`IsLargeOrderFor q p`, that `c a e^l` and `c a e^r` lie in `[4 log q, 4 p log q]`, and that
`1 ≤ c a e^r < c b`. For all large `j`, on the torus of side `M = 2 j`, the untwisted trace at
`c a`, `c b` times `exp (-M³ c (2 a + b - e b))` is within `e^{-M / 512}` of `q + 1`, and that with
some nontrivial twist is within the same distance of `1`. -/
theorem eventually_twoTraces_at_corner (hs : HasCornerSlopes G lam) (hlam : 0 < lam)
    (he : IsBulkEnergy G a e) (ha : 0 < a) (hcrit : a = lam * b) (hc : 0 < c)
    (hl : l < 0) (hr : 0 < r) (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h₁ : 4 * Real.log (Fintype.card G) ≤ c * a * Real.exp l)
    (h₂ : c * a * Real.exp r ≤ p * (4 * Real.log (Fintype.card G)))
    (h₃ : c * a * Real.exp r < c * b) (h₄ : 1 ≤ c * a * Real.exp r) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], TwoTraces G (2 * j) (c * a) (c * b)
      (Real.exp (-(((2 * j : ℕ) : ℝ) ^ 3) * (c * (2 * a + b - e b))))
      (Real.exp (-((2 * j : ℕ) : ℝ) / 512)) := by
  have hb : 0 < b := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (h₄.trans h₃.le)) hc.le
  have hpath := hs.path hlam (by positivity : 0 < c * a)
    (by rw [hcrit, mul_left_comm]) hl hr hp hG h₁ h₂ h₃
  have hP := tendstoUniformly_cellPressure he ha hb.le hc.le
    (L := fun n : ℕ ↦ 2 * (n + 1)) (tendsto_two_mul.comp (tendsto_add_atTop_nat 1))
  have hbound := eventually_boundaries hpath (h₄.trans h₃.le) h₄
    (continuous_electricPressure he ha hb.le hc.le).continuousAt hP.tendsto_at
  obtain ⟨k, hk⟩ := exists_ne (1 : Dual G)
  filter_upwards [hbound, eventually_twoTraces_of_boundaries hp hG (by positivity)
    hl hr h₁ h₂ h₃, tendsto_two_mul.eventually
      (eventually_trace_error (c * b) (Fintype.card G) l r)] with j H h h' inst
  obtain ⟨hη, hsmall, hε, herr⟩ := h'
  have ht := h 1 k (.inr hk) _ _ hη hsmall hε _ (H 1 k (.inr hk))
  rw [electricPressure_zero] at ht
  obtain ⟨hU, γ, k', hn, hD⟩ := ht
  exact ⟨hU.trans herr, γ, k', hn, hD.trans herr⟩

/-- Let the energy have a corner at `a = lam b`, `0 < lam < 4/5`, let `IsLargeOrderFor q 8` and
`log q ≥ 1`, and choose `u` with `u a = 8 log q`. For all large `j` and `k = 1, 2, 3`, on the torus
of side `M = 2 j` at the couplings `k u a`, `k u b`, the nontrivially twisted traces agree up to the
relative error `e^{-M / 64}`, and `TwoTraces` holds with the error `e^{-M / 512}` and the reference
energy `u M² e(b)`, common to the three values of `k`. -/
theorem eventually_threeTraces (hs : HasCornerSlopes G lam) (hlam : 0 < lam)
    (hlam' : lam < 4 / 5) (he : IsBulkEnergy G a e) (ha : 0 < a) (hcrit : a = lam * b)
    (hG : IsLargeOrderFor (Fintype.card G) 8) (hq : 1 ≤ Real.log (Fintype.card G))
    {u : ℝ} (hu : u * a = 8 * Real.log (Fintype.card G)) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      TwistsAgree G (2 * j) (k * (u * a)) (k * (u * b))
        (Real.exp (-((2 * j : ℕ) : ℝ) / 64)) ∧
      TwoTraces G (2 * j) (k * (u * a)) (k * (u * b))
        (Real.exp ((2 * j : ℕ) * (k * (u * (((2 * j : ℕ) : ℝ) ^ 2 * e b) -
          (2 * (u * a) + u * b) * ((2 * j : ℕ) : ℝ) ^ 2))))
        (Real.exp (-((2 * j : ℕ) : ℝ) / 512)) := by
  have hu' : 0 < u := pos_of_mul_pos_left (by rw [hu]; linarith) ha.le
  have hb : 0 < b := pos_of_mul_pos_right (hcrit ▸ ha : 0 < lam * b) hlam.le
  have hsep (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      Separated G (k * (u * a)) (k * (u * b)) := by
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk'
    refine separated_of_large (p := 2 * k) (by linarith) (hG.mono (by linarith))
      (by rw [hu]; ring) ?_
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (by rw [hcrit]; exact mul_lt_of_lt_one_left hb (by linarith)) hu') (by linarith)
  have htrace (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], TwoTraces G (2 * j) (k * u * a) (k * u * b)
        (Real.exp (-(((2 * j : ℕ) : ℝ) ^ 3) * (k * u * (2 * a + b - e b))))
        (Real.exp (-((2 * j : ℕ) : ℝ) / 512)) := by
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk'
    have hlog := zero_lt_one.trans_le hq
    have hlo := le_mul_of_one_le_left hlog.le hk1
    have hhi := mul_le_mul_of_nonneg_right hk3 hlog.le
    refine eventually_twoTraces_at_corner (l := Real.log (3 / 4)) (r := Real.log (5 / 4))
      hs hlam he ha hcrit (by positivity) (Real.log_neg (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num)) (by norm_num) hG ?_ ?_ ?_ ?_
    · rw [Real.exp_log (by norm_num), mul_assoc (k : ℝ), hu]
      linarith only [hlo, hq]
    · rw [Real.exp_log (by norm_num), mul_assoc (k : ℝ), hu]
      linarith only [hhi, hq]
    · rw [Real.exp_log (by norm_num), mul_assoc, hcrit]
      exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    · rw [Real.exp_log (by norm_num), mul_assoc (k : ℝ), hu]
      linarith only [hlo, hq]
  filter_upwards [eventually_twistsAgree_three hsep, htrace 1 le_rfl (by decide),
    htrace 2 (by decide) (by decide), htrace 3 (by decide) le_rfl] with j H h1 h2 h3 inst k hk hk'
  refine ⟨H k hk hk', ?_⟩
  rw [← mul_assoc (k : ℝ), ← mul_assoc (k : ℝ) u b,
    show ((2 * j : ℕ) : ℝ) * (k * (u * (((2 * j : ℕ) : ℝ) ^ 2 * e b) -
        (2 * (u * a) + u * b) * ((2 * j : ℕ) : ℝ) ^ 2)) =
      -(((2 * j : ℕ) : ℝ) ^ 3) * (k * u * (2 * a + b - e b)) by ring]
  interval_cases k
  · exact h1
  · exact h2
  · exact h3

end LGT.AbelianPotts

end
