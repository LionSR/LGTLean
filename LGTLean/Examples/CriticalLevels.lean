/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFluxTrace
import LGTLean.Net.OrderedPottsLevels

/-!
# Reduction of the critical level count to two scalar traces

The same energy reference must normalize the untwisted trace and one nontrivial
twist at all three temperatures. This module does not prove that normalization.
The comparison between the remaining twists is available unconditionally at the
large-order transition from `exists_two_phases_and_separation`.
-/

open Filter Finset Matrix ManyBody

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime AbelianFields TwistedPotts PottsTrace GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b ε τ z : ℝ}

/-- Two scalar targets, with a common normalization and an arbitrary nontrivial twist. -/
def TwoTraces (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b z ε : ℝ) : Prop :=
  |z * spinTrace G L a b - (Fintype.card G + 1 : ℝ)| ≤ ε ∧
  ∃ (η : Fin 2 → Dual G) (l : Dual G), (η ≠ 1 ∨ l ≠ 1) ∧
    |z * twistedTrace L η l a b - 1| ≤ ε

/-- Each physical sector is a time average. Only one contains the untwisted term. -/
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


/-- The expected sector multiplicities add up to `q² + 1`. -/
theorem sum_sector_counts (G : Type*) [CommGroup G] [Fintype G] :
    ∑ γ : Dual G × Dual G, (if γ = 1 then 2 else 1 : ℕ) = Fintype.card G ^ 2 + 1 := by
  have he (γ : Dual G × Dual G) :
      (if γ = 1 then 2 else 1 : ℕ) = 1 + if γ = 1 then 1 else 0 := by split <;> simp
  simp [he, sum_add_distrib, sq]

/-- **Conditional critical spectrum.** A complete basis in each flux sector, with
two levels near `E₀` in the trivial sector, one in every other sector, and all
remaining energies at least `E₀ + g`. See `eventually_threeTraces` in
`CriticalThermalTraces` for the estimates at coexistence on even tori. -/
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

/-- The twist input at all three temperatures follows from separation, also when
the couplings lie exactly on the transition ray. -/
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
