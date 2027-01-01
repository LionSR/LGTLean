/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredSU2StrongCoupling
import LGTLean.States.GroundStateMPS.SU2StrongCoupling

/-!
# The ground state of `SU(2)` lattice gauge theory in 1+1 dimensions as a matrix product state

The Kogut–Susskind Hamiltonian with the gauge group `SU(2)` and one staggered fermion with two
colours at every vertex of the open chain `0, …, L`,

`H = (g²/2) Σ_l j_l (j_l + 1) + M Σ_v (-1)^v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`,

without truncation of the spins `j_l`. At strong coupling, `|t_l| ≤ t₀` with
`160 √2 e t₀ < min(M, 3 g²/8)`, there is a unique ground state `Ω` over all static charges, `Ω` is
gauge invariant, and for every accuracy `0 < ε ≤ 1` a gauge-invariant matrix product state with the
spins `j_l < 2Λ₀`, `Λ₀ = O(log x)`, and with the bond dimension `x^{C log log x}`,
`x = 24 (L + 1) / ε`, is within the distance `ε` of `Ω`. The constant `C` depends on `g²`, `M` and
`t₀` only (`LGT.StaggeredSU2.exists_isOpenMPS_groundState`).

The general theorem, for arbitrary masses `|m_v| ≥ M`, is
`LGT.GroundStateMPS.exists_isOpenMPS_su2_strongCoupling`; it is the library's own. A numerical study
of the ground state and the spectrum of this model with matrix product states is that of
M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen and S. Kühn, arXiv:1707.06434.
-/

open Matrix ManyBody TNLean.MPS.AreaLaw
open scoped lp

noncomputable section

namespace LGT

namespace StaggeredSU2

open SU2Lattice SU2Lattice.Untruncated SU2Irreps GroundStateMPS

/-- **The ground state of `SU(2)` lattice gauge theory with staggered fermions in 1+1 dimensions at
strong coupling is a gauge-invariant matrix product state up to small errors.** Let `g² > 0`,
`M > 0`, `t₀ > 0` and `160 √2 e t₀ < min(M, 3 g²/8)`. There is a constant `C` such that for every
length `L` and all hopping amplitudes `|t_l| ≤ t₀` the theory with the staggered mass `(-1)^v M` and
all spins on the links has a gauge-invariant ground state `Ω`, unique over all static charges, with
a gap of at least `min(M, 3 g²/8) - 32 √2 e t₀`; and for every `0 < ε ≤ 1` there is a normalized
gauge-invariant matrix product state `Ψ` with `‖Ψ - Ω‖ ≤ ε`, with the spins `j_l < 2Λ₀`,
`Λ₀ ≤ C log x`, and of bond dimension at most `x^{C log log x}`, where `x = 24 (L + 1) / ε`. -/
theorem exists_isOpenMPS_groundState {g2 M t₀ : ℝ} (hg : 0 < g2) (hM : 0 < M) (ht₀ : 0 < t₀)
    (hsmall : 160 * √2 * Real.exp 1 * t₀ < min M (3 * g2 / 8)) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (t : Fin L → ℂ), (∀ l, ‖t l‖ ≤ t₀) →
      ∃ Ω : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        IsGappedGroundStateIn (configBasis _ _)
          (chainHamiltonian doublet det_doublet g2 (chainMass M) t) Set.univ
          (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀) Ω ∧
        (∀ g, extendL2 (configBasis _ _) (chainGauge doublet det_doublet L g) Ω = Ω) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (Λ₀ D : ℕ) (Ψ : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
          (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)),
          (Λ₀ : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) ∧
          (D : ℝ) ≤ Real.exp
            (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) ∧
          ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x l, 4 * Λ₀ ≤ (x.2 l).1 → Ψ x = 0) ∧
          (∀ g, extendL2 (configBasis _ _) (chainGauge doublet det_doublet L g) Ψ = Ψ) ∧
          IsOpenMPS (L + 1) (spinDim Λ₀) D fun c ↦ Ψ (spinConfig L Λ₀ c) := by
  obtain ⟨C, hC0, hC⟩ := exists_isOpenMPS_su2_strongCoupling (D := doublet) (hD := det_doublet)
    conjTranspose_mul_su2Hom hg hM ht₀ hsmall
  refine ⟨C, hC0, fun L t ht ↦ hC L (chainMass M) t (fun v ↦ ?_) ht⟩
  rw [chainMass, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact le_abs_self M

end StaggeredSU2

end LGT
