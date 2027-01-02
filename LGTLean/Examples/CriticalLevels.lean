/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFluxTrace
import LGTLean.Net.OrderedPottsLevels

/-!
# The low levels at the transition from two traces

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`).

At the transition one expects `q² + 1` levels near the ground-state energy: one in each of the
`q²` electric flux sectors, as in the phase with topological order, and one more in the sector of
zero flux. This file derives this from estimates of two numbers. `TwoTraces G L a b z ε` says
that, with a factor `z`, the untwisted trace is `q + 1` and one trace with a nontrivial twist is
`1`, up to `ε`. `TwistsAgree G L a b τ` says that all traces with nontrivial twists differ by at
most `τ` times the untwisted one.

If both hold at the inverse temperatures `1`, `2`, `3`, in units of the side `L`, with one
reference energy `E₀`, then the sector `γ` has exactly `2` (for `γ = 1`) or `1` (otherwise)
energies near `E₀`, and all its others are at least `E₀ + g`. The traces of the sectors are
averages of twisted traces over the twist in time, and three temperatures suffice to count the
levels.

The estimate `TwoTraces` is a hypothesis here. At the transition of groups of large order it is
proved in `LGTLean/Examples/CriticalThermalTraces.lean`.

## Main definitions

* `LGT.AbelianPotts.TwoTraces`.

## Main results

* `LGT.AbelianPotts.exists_critical_levels_of_two_traces`, `LGT.AbelianPotts.TwoTraces.sector`.
-/

open Filter Finset Matrix ManyBody

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime AbelianFields TwistedPotts PottsTrace GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b ε τ z : ℝ}

/-- After multiplication by `z`, the untwisted trace is within `ε` of `q + 1`, and the trace with
some nontrivial twist is within `ε` of `1`. -/
def TwoTraces (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b z ε : ℝ) : Prop :=
  |z * spinTrace G L a b - (Fintype.card G + 1 : ℝ)| ≤ ε ∧
  ∃ (η : Fin 2 → Dual G) (l : Dual G), (η ≠ 1 ∨ l ≠ 1) ∧
    |z * twistedTrace L η l a b - 1| ≤ ε

/-- If `TwoTraces G L a b z ε` and `TwistsAgree G L a b τ` hold, `z, τ ≥ 0`, then the trace in the
flux sector `γ`, `q⁻¹ ∑_k twistedTrace L (spaceTwists γ) k a b` with `spaceTwists γ = (γ₂, γ₁⁻¹)`,
multiplied by `z`, is within `ε + τ (q + 1 + ε)` of `2` if `γ = 1`, and of `1` otherwise. -/
theorem TwoTraces.sector (h : TwoTraces G L a b z ε) (H : TwistsAgree G L a b τ)
    (hz : 0 ≤ z) (hτ : 0 ≤ τ) (γ : Dual G × Dual G) :
    |z * ((Fintype.card G : ℝ)⁻¹ * ∑ k, twistedTrace L (spaceTwists γ) k a b) -
      ↑(if γ = 1 then 2 else 1 : ℕ)| ≤ ε + τ * (Fintype.card G + 1 + ε) := by
  obtain ⟨hU, η, l, hl, hD⟩ := h
  let q := (Fintype.card G : ℝ)
  let t := fun k : Dual G ↦ 1 + if γ = 1 ∧ k = 1 then q else 0
  have hq : 0 < q := by unfold q; positivity
  have ht : q⁻¹ * ∑ k, t k = ↑(if γ = 1 then 2 else 1 : ℕ) := by
    by_cases hγ : γ = 1
    · simp [t, hγ, sum_add_distrib, ← show q = (Fintype.card G : ℝ) from rfl]
      field_simp
      ring
    · simp [t, hγ, ← show q = (Fintype.card G : ℝ) from rfl, hq.ne']
  have hu : z * spinTrace G L a b ≤ q + 1 + ε := by
    simpa [q, add_comm] using sub_le_iff_le_add.mp (abs_le.mp hU).2
  have key (k : Dual G) :
      |z * twistedTrace L (spaceTwists γ) k a b - t k| ≤ ε + τ * (q + 1 + ε) := by
    by_cases h₁ : γ = 1 ∧ k = 1
    · have hγ : spaceTwists γ = 1 := by
        rw [h₁.1]; funext i; fin_cases i <;> simp [spaceTwists]
      rw [hγ, show t k = 1 + q by simp [t, h₁], h₁.2, twistedTrace_one, add_comm 1 q]
      exact hU.trans (le_add_of_nonneg_right
        (mul_nonneg hτ (by have := (abs_nonneg _).trans hU; positivity)))
    have hn : spaceTwists γ ≠ 1 ∨ k ≠ 1 := by
      by_contra! h₂
      exact h₁ ⟨Prod.ext (by simpa [spaceTwists] using congrFun h₂.1 1)
        (by simpa [spaceTwists] using congrFun h₂.1 0), h₂.2⟩
    rw [show t k = 1 by simp [t, h₁], add_comm ε]
    refine (abs_sub_le _ (z * twistedTrace L η l a b) _).trans (add_le_add ?_ hD)
    rw [← mul_sub, abs_mul, abs_of_nonneg hz]
    refine (mul_le_mul_of_nonneg_left (H _ _ _ _ hn hl) hz).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu hτ
  rw [← ht, mul_left_comm, ← mul_sub, mul_sum, ← sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hq)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun k _ ↦ key k))) (inv_pos.mpr hq).le).trans_eq ?_
  rw [sum_const, card_univ, card_dual, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hq.ne' _

/-- The numbers of levels, `2` in the trivial sector and `1` in the others, add up to `q² + 1`. -/
theorem sum_sector_counts (G : Type*) [CommGroup G] [Fintype G] :
    ∑ γ : Dual G × Dual G, (if γ = 1 then 2 else 1 : ℕ) = Fintype.card G ^ 2 + 1 := by
  have he (γ : Dual G × Dual G) :
      (if γ = 1 then 2 else 1 : ℕ) = 1 + if γ = 1 then 1 else 0 := by split <;> simp
  simp [he, sum_add_distrib, sq]

/-- **The low levels from two traces.** Suppose that `TwistsAgree` with error `τ` and `TwoTraces`
with error `ε` and the common reference energy `E₀` hold at the couplings `k a`, `k b` for
`k = 1, 2, 3`. Let `δ ≥ ε + τ (q + 1 + ε)`, `δ ≤ 1/100` and `16 δ ≤ e^{-L g}`. Then every flux
sector `γ` has an orthogonal eigenbasis in which exactly `2` energies, if `γ = 1`, or `1`,
otherwise, are within `2 √(8 δ) / L` of `E₀`, and all others are at least `E₀ + g`. -/
theorem exists_critical_levels_of_two_traces
    (H : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → TwistsAgree G L (k * a) (k * b) τ)
    {E₀ g δ : ℝ} (hT : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      TwoTraces G L (k * a) (k * b) (Real.exp (L * (k * (E₀ - (2 * a + b) * L ^ 2)))) ε)
    (hτ : 0 ≤ τ) (hd : ε + τ * (Fintype.card G + 1 + ε) ≤ δ) (hδ : δ ≤ 1 / 100)
    (hg : 16 * δ ≤ Real.exp (-(L : ℝ) * g)) (γ : Dual G × Dual G) :
    ∃ (J : Finset ((Fin 2 → ZMod L) → Dual G)) (ψ : J → TorusState G L L)
      (E : J → ℝ) (S : Finset J), FluxSpectrum L γ a b ψ E ∧
        S.card = (if γ = 1 then 2 else 1) ∧
        (∀ i ∈ S, |E i - E₀| ≤ 2 * Real.sqrt (8 * δ) / L) ∧
        ∀ i ∉ S, E₀ + g ≤ E i := by
  classical
  obtain ⟨J, ψ, E, hψ, hsum⟩ := exists_fluxSpectrum (L := L) γ a b
  let y (i : J) := Real.exp (L * (E₀ - E i))
  have hs (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      |∑ i, y i ^ k - ↑(if γ = 1 then 2 else 1 : ℕ)| ≤ δ := by
    have hc := ((hT k hk hk').sector (H k hk hk') (Real.exp_pos _).le hτ γ).trans hd
    rw [← hsum, mul_sum] at hc
    convert hc using 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold y
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨S, hS, hin, hout⟩ := TraceSpectrum.exists_card_eq_of_powerSums
    (y := y) (fun _ ↦ (Real.exp_pos _).le) hδ hs
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨J, ψ, E, S, hψ, hS, ?_, ?_⟩
  · intro i hi
    have hr : Real.sqrt (8 * δ) ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hu := abs_le_of_abs_one_sub_exp hr
      ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (hin i hi)))
    rw [le_div_iff₀ hL, mul_comm, abs_sub_comm]
    rwa [abs_mul, abs_of_pos hL] at hu
  · intro i hi
    have hu := Real.exp_le_exp.mp ((hout i hi).trans hg)
    apply le_of_mul_le_mul_left _ hL
    linarith only [hu]

/-- If `Separated G (k a) (k b)` holds for `k = 1, 2, 3`, then on all large tori of even side `2 ℓ`
the nontrivially twisted traces agree at the three couplings, up to the relative error
`e^{-2 ℓ / 64}`. The couplings may lie on the transition line. -/
theorem eventually_twistsAgree_three
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → Separated G (k * a) (k * b)) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      TwistsAgree G (2 * ℓ) (k * a) (k * b) (Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64)) := by
  filter_upwards [h 1 le_rfl (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) le_rfl] with ℓ h₁ h₂ h₃ inst k hk hk'
  interval_cases k
  · exact h₁.2
  · exact h₂.2
  · exact h₃.2

end LGT.AbelianPotts

end
