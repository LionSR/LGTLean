/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxCutoff
import LGTLean.Models.Schwinger.Cutoff

/-!
# The time evolution of the lattice Schwinger model with a flux cutoff

On the open chain of `L` links with hopping amplitude `x`, the lattice Schwinger model with links
truncated to flux at most `k + r` (`LGT.Schwinger.cutoffHamiltonian`) approximates the evolution of
the model with unbounded flux: for a state of flux at most `k`,
`‖e^{-iTH} ψ - e^{-iTH_K} ψ‖ ≤ (√L (|x||T|)^{r+1}/(r+1)! + L (|x||T|)^{r+2}/(r+2)!) ‖ψ‖`
for every electric energy `f` and all masses `m`. No Gauss law is imposed; on the states selected by
the Gauss law the truncated model is exact as soon as the cutoff contains every flux that occurs
there (`LGT.Schwinger.cutoffHamiltonian_comp_embed`).

Source: Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
`thm:truncate_ham`, lines 954–971, for the method; Zohar and Burrello, arXiv:1409.3085v2, lines
569–573, for the truncated link.

## Main results

* `LGT.Schwinger.evolution_cutoffHamiltonian`.
-/

open ManyBody
open scoped lp Nat

noncomputable section

namespace LGT

namespace Schwinger

variable {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* ℂˣ) (u : Λ) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {L : ℕ} (bg : Fin (L + 1) → ℤ) (x : ℝ) (f : Λ → ℝ) (m : Fin (L + 1) → ℝ)

/-- The Hamiltonian of the lattice Schwinger model in the form of
`LGTLean/Models/FluxMatter/Leakage.lean`. -/
theorem hamiltonian_eq_hermitianHamiltonian :
    hamiltonian χ u hc bg (x : ℂ) (fun l ↦ (f l : ℂ)) (fun v ↦ (m v : ℂ)) =
      FluxMatter.hermitianHamiltonian χ u hc (chain L) bg (P := Empty) (fun p ↦ p.elim)
        (fun p ↦ p.elim) (fun _ ↦ f) m fun _ ↦ (x : ℂ) := by
  rw [hamiltonian, FluxMatter.hermitianHamiltonian, FluxMatter.hamiltonian_eq,
    FluxMatter.hamiltonian_eq]
  simp [show ∀ y : ℝ, star (y : ℂ) = y from Complex.conj_ofReal]

/-- The Hamiltonian with truncated links in the form of
`LGTLean/Models/FluxMatter/FluxCutoff.lean`. -/
theorem cutoffHamiltonian_eq_hermitianCutoffHamiltonian (K : Set Λ) [DecidablePred (· ∈ K)] :
    cutoffHamiltonian χ u hc K bg (x : ℂ) (fun l ↦ (f l : ℂ)) (fun v ↦ (m v : ℂ)) =
      FluxMatter.hermitianCutoffHamiltonian χ u hc (chain L) bg (P := Empty) (fun p ↦ p.elim)
        (fun p ↦ p.elim) (fun _ ↦ f) m (fun _ ↦ (x : ℂ)) K := by
  rw [cutoffHamiltonian, FluxMatter.hermitianCutoffHamiltonian, FluxMatter.cutoffHamiltonian_eq,
    FluxMatter.cutoffHamiltonian_eq]
  simp [show ∀ y : ℝ, star (y : ℂ) = y from Complex.conj_ofReal]

/-- **The lattice Schwinger model with a flux cutoff approximates the model with unbounded flux.**
Let `η` be a function of the flux that changes by at most one when the flux changes by `±u`, such as
the absolute value of an integer flux, and let `U`, `U'` be the unitary groups of the model and of
the model with the links truncated to `η l ≤ k + r`. For a state `ψ` with `η l_e ≤ k` on every link
and all times `T`
`‖U(T) ψ - U'(T) ψ‖ ≤ (√L (|x||T|)^{r+1}/(r+1)! + L (|x||T|)^{r+2}/(r+2)!) ‖ψ‖`. -/
theorem evolution_cutoffHamiltonian {η : Λ → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1)
    (hη' : ∀ l, η (l - u) ≤ η l + 1) {k r : ℕ}
    {U U' : UnitaryFlow ℓ²(FluxMatter.Config Λ (Fin (L + 1)) (Fin L), ℂ)}
    (hU : IsGeneratedBy (FluxMatter.configBasis Λ (Fin (L + 1)) (Fin L)) U
      (hamiltonian χ u hc bg (x : ℂ) (fun l ↦ (f l : ℂ)) fun v ↦ (m v : ℂ)))
    (hU' : IsGeneratedBy (FluxMatter.configBasis Λ (Fin (L + 1)) (Fin L)) U'
      (cutoffHamiltonian χ u hc {l | η l ≤ k + r} bg (x : ℂ) (fun l ↦ (f l : ℂ))
        fun v ↦ (m v : ℂ)))
    {ψ : ℓ²(FluxMatter.Config Λ (Fin (L + 1)) (Fin L), ℂ)}
    (hψ : ∀ e, ψ ∈ cutoffSpace fun q ↦ η (q.2 e) ≤ k) (T : ℝ) :
    ‖U T ψ - U' T ψ‖ ≤ (√L * ((|x| * |T|) ^ (r + 1) / (r + 1)!) +
      L * ((|x| * |T|) ^ (r + 2) / (r + 2)!)) * ‖ψ‖ := by
  rw [hamiltonian_eq_hermitianHamiltonian] at hU
  rw [cutoffHamiltonian_eq_hermitianCutoffHamiltonian] at hU'
  simpa using FluxMatter.evolution_cutoffHamiltonian χ u hc (chain L) bg _ _ _ m _ hη hη'
    (fun p ↦ p.elim) (fun e ↦ (Fin.castSucc_lt_succ (i := e)).ne) (abs_nonneg x)
    (fun e ↦ by simp) hU hU' hψ T

end Schwinger

end LGT

end
