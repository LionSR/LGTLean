/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StringResonance
import LGTLean.Reduction.PairChainOscillation

/-!
# The time in which a string breaks, for a finite gauge group with one colour

The setting is that of `LGTLean/Examples/StringResonance.lean`: a finite gauge group with one colour
of staggered fermions on an open chain with an odd number `L ≥ 3` of links.

* `LGT.FiniteGroupFermion.exists_string_oscillation`: at a mass `M ≈ L a / 2` the bare string breaks
  and forms again, with the probabilities `sin² (Ω τ)` and `cos² (Ω τ)` at all times, up to an error
  of the second order in the hopping, and

  `θ₀ (θ₀ / (5 M))^{L - 1} / (2 L) ≤ Ω ≤ M (7 θ / M)^L`.

**The frequency is known up to a factor `C^L`**, for `θ₀` and `θ` of the same order: each link
contributes a factor `θ / M`, and not `θ / a`. So the time in which the string breaks is
`exp (L log (M / θ))` up to such a factor, for the same Hamiltonian, the same initial state and the
same observable. The bound `LGT.FiniteGroupFermion.overlap_sq_le` has no logarithm.

**Not covered**: all that is not covered in `LGTLean/Examples/StringResonance.lean`, among it more
colours. The constants `5` and `7` are not optimal.
-/

open Finset Matrix

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody GaugeSystem Digital FermionFock Colour Schwinger PairChain

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  [Unique n] {L : ℕ} (D : G →* Matrix n n ℂ) (χ : Fin (L + 1) → G →* ℂˣ)

/-- **At the resonance the bare string breaks and forms again**, and the frequency is bounded from
both sides. Let `D` be a nontrivial unitary representation with one colour of a finite group,
`L ≥ 3` odd, and `0 < θ₀ ≤ |t_e| ≤ θ ≤ a / 20`. There are a mass `M` with
`|2 M - L a| ≤ 40 θ² / a` and a frequency `Ω` with

`θ₀ (θ₀ / (5 M))^{L - 1} / (2 L) ≤ Ω ≤ M (7 θ / M)^L`

such that at every time `τ` the probability of the broken string is `sin² (Ω τ)` up to
`288 θ² / a²`, and that of the bare string is `cos² (Ω τ)` up to `576 θ² / a²`. -/
theorem exists_string_oscillation (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hD1 : ∃ g, D g ≠ 1)
    (hL : L % 2 = 1) (hL3 : 3 ≤ L) {a θ₀ θ : ℝ} (ha : 0 < a) (hθ₀ : 0 < θ₀) {t : Fin L → ℂ}
    (ht₀ : ∀ e, θ₀ ≤ ‖t e‖) (ht : ∀ e, ‖t e‖ ≤ θ) (hθ : θ ≤ a / 20) :
    ∃ M Ω : ℝ, |2 * M - L * a| ≤ 40 * θ ^ 2 / a ∧
      θ₀ * (θ₀ / (5 * M)) ^ (L - 1) / (2 * L) ≤ Ω ∧ Ω ≤ M * (7 * θ / M) ^ L ∧ ∀ τ : ℝ,
        |‖star (brokenString G n L) ⬝ᵥ NormedSpace.exp ((τ : ℂ) •
          (-Complex.I • chainQuenchHamiltonian D χ (chainStaggering _) a M t)) *ᵥ bareString D L‖ ^
              2 -
            Real.sin (Ω * τ) ^ 2| ≤ 288 * (θ / a) ^ 2 ∧
        |‖star (bareString (n := n) D L) ⬝ᵥ NormedSpace.exp ((τ : ℂ) •
          (-Complex.I • chainQuenchHamiltonian D χ (chainStaggering _) a M t)) *ᵥ bareString D L‖ ^
              2 -
            Real.cos (Ω * τ) ^ 2| ≤ 576 * (θ / a) ^ 2 := by
  have ht0 : ∀ e, t e ≠ 0 := fun e ↦ norm_pos_iff.1 (hθ₀.trans_le (ht₀ e))
  have hc := exists_colourChar_ne_one D hD1
  obtain ⟨M, Ω, h1, h2, h3, h4⟩ := exists_oscillation hL hL3 (isFluxEnergy_pairFluxEnergy D ha hc)
    ha hθ₀ ht₀ ht hθ
  refine ⟨M, Ω, h1, h2, h3, fun τ ↦ ⟨?_, ?_⟩⟩
  · have h5 := amplitude_pairState D χ hD a M ht0 ((τ : ℂ) * -Complex.I) (pathConf hL 0)
      (pathConf hL L)
    rw [pathConf_val hL (Nat.zero_le _), pathConf_val hL le_rfl, pairState_path_zero,
      pairState_path_last D hL, star_smul, smul_dotProduct, mul_smul, mul_smul] at h5
    have h6 := (h4 τ).1
    rw [← h5, norm_smul, norm_star, norm_prod, prod_eq_one fun e _ ↦ ?_, one_mul] at h6
    · exact h6
    · rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ht0 e))]
  · have h5 := amplitude_pairState D χ hD a M ht0 ((τ : ℂ) * -Complex.I) (pathConf hL 0)
      (pathConf hL 0)
    rw [pathConf_val hL (Nat.zero_le _), pairState_path_zero, mul_smul, mul_smul] at h5
    rw [h5]
    exact (h4 τ).2

end FiniteGroupFermion

end LGT

end
