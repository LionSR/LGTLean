/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.CoherentFlow
import LGTLean.Net.SpectralFlow.Localization

/-!
# A common local unitary for the whole observable algebra

The product formula for a flow admits a partner using only terms inside `K`. Along a
common subsequence the restricted walks converge to a unitary on `K`. The bound holds
simultaneously for all distances and all observables. Consequently it respects products,
adjoints and the unit exactly, including for a noncommuting family of tests.

This belongs with spectral flow in QICLean once the net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M : ℝ} {g : Geometry V D m}
  {H : ℝ → Matrix (Config X) (Config X) ℂ} {F U : Matrix (Config X) (Config X) ℂ}

/-- **Simultaneous local implementation.** A single unitary supported on `K` implements
the forward transformation up to an error proportional to the omitted weight. -/
theorem IsTransport.exists_restriction (hU : IsTransport p s H F U)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms (matrixNet X) g M (H t))
    (hF : HasTerms (matrixNet X) g M F) (K : Finset V) :
    ∃ W ∈ supportedOperators X K, W ∈ unitary (Matrix (Config X) (Config X) ℂ) ∧
      ∀ ρ, g.IsDistance ρ → ∀ S : Finset V, (∀ x ∈ S, ρ x = 0) →
        ∀ O ∈ supportedOperators X S,
          ‖W * O * star W - U * O * star U‖ ≤
            Real.exp (2 * generatorStrength s D m M) * (2 * ‖O‖) *
              (generatorStrength s D m M *
                ∑ x ∈ Kᶜ, weight ρ (rate p s D m M) (kernelExponent p) x) := by
  obtain ⟨W, he, hW⟩ := hU.exists_regionalFlow hp hs hD hM hH hT hF
  refine ⟨W K, hW.mem K, hW.isUnitary K, fun ρ hρ S hS O hO ↦ ?_⟩
  have hw := hρ.isShellWeight (Matrix (Config X) (Config X) ℂ) hp hs hD hM
  have ho := hasTail_of_mem hw.nonneg (fun x hx ↦ by
    simp [weight, hS x hx, Real.zero_rpow (kernelExponent_pos hp).ne']) (mem_matrixNet_region.2 hO)
  simpa only [univ_inter, he] using (hW.transfer hw univ K (by positivity) ho).2.2

end ManyBody.SpectralFlow

end
