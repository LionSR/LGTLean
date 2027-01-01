/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.StrongCoupling
import LGTLean.States.GroundStateMPS.Schwinger

/-!
# Matrix product states for the Schwinger model at strong coupling

`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_le_exp_log_pow` approximates the ground state of the
untruncated lattice Schwinger model by a gauge-invariant matrix product state whose bond dimension
is quasi-polynomial in the length and the inverse accuracy, for a given gap `Δ`. At strong coupling
the gap is proved (`LGT.Schwinger.exists_isGappedGroundStateOn_strongCoupling`): if
`g² > 120 e κ`, `κ` a bound of the hopping amplitudes, it is at least `g²/2 - 12 e κ` for every
length of the chain, among the states with the static charges of the zero-flux configuration of
least mass energy. The two statements together have no hypothesis on the ground state or the gap
(`LGT.GroundStateMPS.exists_isOpenMPS_schwinger_strongCoupling`). The masses may vanish.

The theorem is the library's own. Matrix product states for the ground state of the Schwinger model:
Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765.

## Main results

* `LGT.GroundStateMPS.exists_isOpenMPS_schwinger_strongCoupling` — **gauge-invariant matrix product
  states for the ground state of the untruncated Schwinger model at strong coupling**.
-/

open scoped lp

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail TNLean.MPS.AreaLaw FluxMatter
open Schwinger (gaussSector)

/-- **The ground state of the untruncated Schwinger model at strong coupling is a matrix product
state up to small errors, with no hypothesis on the gap.** Let

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`

act on all square-summable functions of the occupations of the `L + 1` sites of an open chain and
the integer fluxes of its `L` links, let `|t_l| ≤ κ` and `g² > 120 e κ`, and let the occupations
`s_v ∈ {0, 1}` have the least mass energy: `m_v ≤ 0` where `s_v = 1` and `m_v ≥ 0` where `s_v = 0`,
as for staggered fermions, with the masses zero allowed. Among the states that satisfy Gauss' law
`n_v = x_v - x_{v-1} + s_v` there is a unique ground state `Ω`, with a gap of at least
`g²/2 - 12 e κ`, and there is a constant `C` that depends only on `g`, `κ` and a bound `M` of
the masses, such that for every length `L` and accuracy `0 < ε ≤ 1` a normalized matrix product
state `Ψ` of bond dimension at most `exp(C log³(24 (L + 1) / ε))` satisfies `‖Ψ - Ω‖ ≤ ε`, Gauss'
law, and `Ψ = 0` for `|x_l| ≥ 2Λ₀`. -/
theorem exists_isOpenMPS_schwinger_strongCoupling {g κ : ℝ} (hκ0 : 0 < κ)
    (hsmall : 120 * Real.exp 1 * κ < g ^ 2) (M : ℝ) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ) (s : Fin (L + 1) → Bool),
      (∀ v, |m v| ≤ M) → (∀ v, 0 ≤ excitationMass s m v) → (∀ l, ‖t l‖ ≤ κ) →
      ∃ (Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)) (E₀ : ℝ),
        (Schwinger.hopData g m t).IsGappedGroundStateOn (gaussSector (occNum s)) Ω E₀
          (g ^ 2 / 2 - 12 * Real.exp 1 * κ) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          ∃ (Λ₀ D : ℕ) (Ψ : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)),
            (D : ℝ) ≤ Real.exp (C * Real.log (24 * (L + 1) / ε) ^ 3) ∧ ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧
            (∀ c ∉ gaussSector (occNum s), Ψ c = 0) ∧
            (∀ c l, 2 * (Λ₀ : ℤ) ≤ |c.2 l| → Ψ c = 0) ∧
            IsOpenMPS (L + 1) (2 * (4 * Λ₀ - 1)) D (fun c ↦ Ψ (chainConfig L Λ₀ c)) := by
  have he : 0 < Real.exp 1 * κ := by positivity
  have hg : g ≠ 0 := by
    rintro rfl
    norm_num at hsmall
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_isOpenMPS_schwinger_le_exp_log_pow hg hκ0
    (Δ := g ^ 2 / 2 - 12 * Real.exp 1 * κ) (by linarith) M 0
  refine ⟨C, hC0, fun L m t s hM hs hκ ↦ ?_⟩
  obtain ⟨Ω, hΩ⟩ := Schwinger.exists_isGappedGroundStateOn_strongCoupling hg hκ0.le hκ hs hsmall
  refine ⟨Ω, _, hΩ, fun ε hε hε1 ↦ hC L m t _ Ω _ ε hM hκ ⟨(s, 0), fun v ↦ ?_, fun l ↦ ?_⟩ hΩ hε
    hε1⟩
  · rw [gaussCharge, Lattice.divergence_zero, zero_add]
  · simp

end GroundStateMPS

end LGT
