/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochDifference
import LGTLean.Reduction.BlochRepresentative

/-!
# The difference of Bloch matrices at two momenta in the limit of large tori

Let `t` be a matrix indexed by `(ℤ/L)^D × Q` that is invariant under the translations of `(ℤ/L)^D`.
Its Bloch matrix is the `Q × Q` matrix `blochMatrix t k`, with the entries
`∑_z e^{-ik·z} t (z, q) (0, q')` at the momenta of the torus, those with `e^{i L k_μ} = 1`
(`IsTorusMomentum L k`).

For tori of periods `P i → ∞` let `N k` be the limit of `blochMatrix (t i) k' - v i` for torus
momenta `k' → k` (`IsHoppingLimit`, `LGTLean/Reduction/BlochRepresentative.lean`), and let `S` be a
continuous family of matrices. `ControlsDifference R B x y` says that `|Q|` times the differences of
the real parts of the entries of `R x` and `R y` are at most `B · waveDifference x y`
(`LGTLean/Reduction/BlochDifference.lean`). If this bound holds on every torus for the differences
of the Bloch matrices and `S`, it holds for `N - S` at all real momenta: one approximates both
momenta by torus momenta.
-/

open Matrix Filter

noncomputable section

namespace LGT

open scoped Topology

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- If `blochMatrix (t i) k - v i - S k` satisfies `ControlsDifference` with the constant `B` at all
pairs of torus momenta, then so does `N k - S k` at all pairs of real momenta, for the limit `N` of
the Bloch matrices and continuous `S`. -/
theorem IsHoppingLimit.controls_difference {I : Type*} {l : Filter I} [l.NeBot]
    {P : I → ℕ} [∀ i, NeZero (P i)]
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {v : I → ℝ} {N : (Fin D → ℂ) → Matrix Q Q ℂ}
    (h : IsHoppingLimit l P t v N) (hP : Tendsto P l atTop) {B : ℝ}
    {S : (Fin D → ℝ) → Matrix Q Q ℂ} (hS : Continuous S)
    (hc : ∀ i (x y : Fin D → ℝ), IsTorusMomentum (P i) (fun μ ↦ x μ) →
      IsTorusMomentum (P i) (fun μ ↦ y μ) → ControlsDifference
        (fun k ↦ blochMatrix (t i) (fun μ ↦ k μ) - (v i : ℂ) • 1 - S k) B x y)
    (x y : Fin D → ℝ) :
    ControlsDifference (fun k ↦ N (fun μ ↦ k μ) - S k) B x y := by
  obtain ⟨u, hu, hu'⟩ := exists_tendsto_isTorusMomentum hP x
  obtain ⟨w, hw, hw'⟩ := exists_tendsto_isTorusMomentum hP y
  intro p q
  have hf : Continuous fun A : Matrix Q Q ℂ ↦ (A p q).re := by fun_prop
  have h₁ := (hf.tendsto _).comp ((h hu hu').sub ((hS.tendsto _).comp hu'))
  have h₂ := (hf.tendsto _).comp ((h hw hw').sub ((hS.tendsto _).comp hw'))
  have h₃ := (continuous_waveDifference.tendsto _).comp (hu'.prodMk_nhds hw')
  exact le_of_tendsto_of_tendsto' ((h₁.sub h₂).abs.const_mul (Fintype.card Q : ℝ))
    (h₃.const_mul B) fun i ↦ hc i _ _ (hu i) (hw i) p q

end LGT

end
