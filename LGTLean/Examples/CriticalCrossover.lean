/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTwistWidth
import LGTLean.Examples.CriticalLevels
import LGTLean.Net.SpatialTwistLog

/-!
# Quantiles of a finite-volume twist and the physical sector heat traces

On a square of side `L` at inverse temperature `L`, use the probability of a
nonidentity spacetime twist as an order parameter. A crossing at a prescribed
height is unique. Two fixed quantiles of a spatial twist are separated by a
constant times `1/L³`, with explicit upper and lower bounds. The choice `1/(q+1)`
balances the normalized sector heat traces in the ratio `2 : 1 : … : 1` up to
exponentially small errors. This is a one-temperature conclusion.
-/

open Filter Topology Finset ManyBody

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
    {a c w ε b d x y θ : ℝ} {γ : Fin 2 → Dual G} {k : Dual G}

/-- A location window around `c`, with simultaneous control of all nonidentity twists. -/
structure Crossover (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] (a c w ε : ℝ) : Prop where
  positive : 0 < c - w
  radius : 0 < w
  error : 0 ≤ ε
  agree : ∀ b ∈ Set.Icc (c - w) (c + w), TwistsAgree G L a b ε
  below : ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
    twistRatio L γ k a (c - w) ≤ ε
  above : ∀ (γ : Fin 2 → Dual G) (k : Dual G),
    1 - twistRatio L γ k a (c + w) ≤ ε
  increasing : ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
    StrictMonoOn (twistRatio L γ k a) (Set.Ioi 0)
  product : ∀ b ∈ Set.Icc (c - w) (c + w), ∀ d ∈ Set.Icc (c - w) (c + w), b ≤ d →
    ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
      ∀ (γ' : Fin 2 → Dual G) (k' : Dual G),
        max (twistRatio L γ k a b - ε) 0 * max (1 - twistRatio L γ' k' a d - ε) 0 ≤
          (4 * (Fintype.card G : ℝ) ^ 3) ^ 2 * Real.exp (-((d - b) * L ^ 3 / 2))

/-- The unique crossing on the full positive coupling axis lies inside the window. -/
theorem Crossover.quantile (H : Crossover G L a c w ε) (h : γ ≠ 1 ∨ k ≠ 1)
    (hx : ε < x) (hx' : x < 1 - ε) :
    ∃ b ∈ Set.Icc (c - w) (c + w), twistRatio L γ k a b = x ∧
      ∀ d : ℝ, 0 < d → twistRatio L γ k a d = x → d = b := by
  have hc : Continuous (twistRatio L γ k a) :=
    continuous_iff_continuousAt.mpr fun b ↦
      (analytic_twistRatio L γ k a b (Set.mem_univ _)).continuousAt
  obtain ⟨b, hb, hbx⟩ := intermediate_value_Icc (f := twistRatio L γ k a)
    (by linarith [H.radius] : c - w ≤ c + w) hc.continuousOn
    (show x ∈ Set.Icc _ _ from ⟨(H.below γ k h).trans hx.le, by linarith [H.above γ k]⟩)
  exact ⟨b, hb, hbx, fun d hd hdx ↦ (H.increasing γ k h).injOn hd
    (H.positive.trans_le hb.1) (hdx.trans hbx.symm)⟩

/-- **Width between fixed quantiles of a spatial twist.** For instance take
`x = 1/4`, `y = 3/4`, `θ = 1/8` once the error is at most `1/8`. -/
theorem Crossover.width (H : Crossover G L a c w ε) (h : γ ≠ 1)
    (ht : 0 < θ) (hx : ε + θ ≤ x) (hxy : x < y) (hy : y ≤ 1 - ε - θ) :
    ∃ b ∈ Set.Icc (c - w) (c + w), ∃ d ∈ Set.Icc (c - w) (c + w),
      twistRatio L γ 1 a b = x ∧ twistRatio L γ 1 a d = y ∧ b < d ∧
      (Real.log y - Real.log x) / 2 ≤ (d - b) * L ^ 3 ∧
      (d - b) * L ^ 3 ≤ 4 * Real.log (4 * (Fintype.card G : ℝ) ^ 3 / θ) := by
  have h' : γ ≠ 1 ∨ (1 : Dual G) ≠ 1 := .inl h
  obtain ⟨b, hb, hbx, -⟩ := H.quantile h' (x := x) (by linarith) (by linarith)
  obtain ⟨d, hd, hdy, -⟩ := H.quantile h' (x := y) (by linarith) (by linarith)
  have hbd : b < d := by
    by_contra! hdb
    have := (H.increasing γ 1 h').monotoneOn (H.positive.trans_le hd.1)
      (H.positive.trans_le hb.1) hdb
    linarith
  refine ⟨b, hb, d, hd, hbx, hdy, hbd, ?_, ?_⟩
  · have hl := log_twistRatio_sub_le L γ a b d
    rw [hbx, hdy, abs_of_pos (sub_pos.mpr hbd)] at hl
    linarith
  have hp := H.product b hb d hd hbd.le γ 1 h' γ 1
  rw [hbx, hdy] at hp
  have hh := (mul_le_mul (le_max_of_le_left (show θ ≤ x - ε by linarith))
    (le_max_of_le_left (show θ ≤ 1 - y - ε by linarith)) ht.le (le_max_right _ _)).trans hp
  have hl := Real.log_le_log (mul_pos ht ht) hh
  have hq : 0 < 4 * (Fintype.card G : ℝ) ^ 3 := by positivity
  rw [Real.log_mul ht.ne' ht.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
  rw [Real.log_div hq.ne' ht.ne']
  linarith

/-- At height `1/(q+1)` the one-temperature trace test holds with zero error
when normalized by `(q+1)/U`. This normalization may depend on the temperature. -/
theorem twoTraces_of_quantile (h : γ ≠ 1 ∨ k ≠ 1)
    (hb : twistRatio L γ k a b = 1 / (Fintype.card G + 1 : ℝ)) :
    TwoTraces G L a b ((Fintype.card G + 1 : ℝ) / spinTrace G L a b) 0 := by
  have hU : 0 < spinTrace G L a b := trace_exp_pottsMatrix_pos _ _ _ _
  refine ⟨by rw [div_mul_cancel₀ _ hU.ne', sub_self, abs_zero], γ, k, h, ?_⟩
  change twistedTrace L γ k a b / spinTrace G L a b = _ at hb
  rw [div_mul_eq_mul_div, mul_div_assoc, hb, mul_one_div, div_self (by positivity), sub_self,
    abs_zero]

/-- **The physical eigenvalue sums at the balanced crossing.** One and the same
positive factor normalizes the actual Boltzmann sums in every flux sector. -/
theorem Crossover.balanced (H : Crossover G L a c w ε) (h : γ ≠ 1 ∨ k ≠ 1)
    (hq : 1 < Fintype.card G) (he : ε < 1 / (Fintype.card G + 1 : ℝ)) :
    ∃ b ∈ Set.Icc (c - w) (c + w), twistRatio L γ k a b = 1 / (Fintype.card G + 1 : ℝ) ∧
      ∃ z : ℝ, 0 < z ∧ ∀ η : Dual G × Dual G,
        ∃ (J : Finset ((Fin 2 → ZMod L) → Dual G)) (ψ : J → TorusState G L L) (E : J → ℝ),
          FluxSpectrum L η a b ψ E ∧
          |z * ∑ i, Real.exp (-(L : ℝ) * E i) - ↑(if η = 1 then 2 else 1 : ℕ)| ≤
            ε * (Fintype.card G + 1) := by
  have hq' : 1 < (Fintype.card G : ℝ) := by exact_mod_cast hq
  have hx : 1 / (Fintype.card G + 1 : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨b, hb, hbx, -⟩ := H.quantile h he (by linarith)
  have hU : 0 < spinTrace G L a b := trace_exp_pottsMatrix_pos _ _ _ _
  let z := (Fintype.card G + 1 : ℝ) / spinTrace G L a b
  have hz : 0 < z := by unfold z; positivity
  refine ⟨b, hb, hbx, z * Real.exp (L * ((2 * a + b) * L ^ 2)), by positivity, fun η ↦ ?_⟩
  obtain ⟨J, ψ, E, hψ, hsum⟩ := exists_fluxSpectrum (L := L) η a b
  refine ⟨J, ψ, E, hψ, ?_⟩
  have hs := (twoTraces_of_quantile h hbx).sector (H.agree b hb) hz.le H.error η
  specialize hsum 1
  simp only [one_mul] at hsum
  rw [← hsum, zero_add, add_zero] at hs
  rw [mul_assoc, mul_sum]
  convert hs using 4
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

end LGT.AbelianPotts

end
