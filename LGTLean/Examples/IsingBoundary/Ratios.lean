/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Terminals
import LGTLean.Examples.IsingGaugeDualEnergies
import LGTLean.Examples.IsingBoundary.TorusVariance

/-!
# Griffiths comparisons with a fixed extra source

The lower bounds for the axial moment ratios can be taken from the
reference law without the extra source. Both the ratio and the walk
bounds pass to pointwise limits with the terminals held fixed.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {V E J : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq J] [Fintype J]

local notation "𝕊" => V → ZMod 2
local notation "𝕁" => J → ZMod 2

/-- An inequality with a reference moment g, which need not have
the extra source used in h. -/
def HasRatios (h g : 𝕁 → ℝ) : Prop :=
  (∀ u, 0 ≤ h u) ∧ ∀ u v, h u * g v ≤ h (u + v)

omit [DecidableEq J] in
theorem terminal_ratios {src dst : E → V} {t : E → ℝ}
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1) (e : J ↪ V) (b : 𝕊) :
    HasRatios (fun u ↦ mean src dst t (chi (push univ e u + b)))
      (fun v ↦ mean src dst t (chi (push univ e v))) := by
  classical
  refine ⟨fun _ ↦ mean_nonneg ht ht' (GroupElement.isPositive_chi _), fun u v ↦ ?_⟩
  dsimp only
  rw [push_add, add_right_comm]
  have he : chi (push univ e u + b + push univ e v) =
      fun σ ↦ chi (push univ e u + b) σ * chi (push univ e v) σ :=
    funext (chi_add _ _)
  rw [he]
  exact coupledMean_mul_coupledMean_le ht ht'
    (GroupElement.isPositive_chi _) (GroupElement.isPositive_chi _)

omit [DecidableEq J] [Fintype J] in
theorem HasRatios.of_tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {h g : 𝕁 → ℝ} {a b : I → 𝕁 → ℝ}
    (ha : ∀ u, Tendsto (fun i ↦ a i u) l (nhds (h u)))
    (hb : ∀ u, Tendsto (fun i ↦ b i u) l (nhds (g u)))
    (hc : ∀ᶠ i in l, HasRatios (a i) (b i)) : HasRatios h g := by
  refine ⟨fun u ↦ ge_of_tendsto (ha u) (hc.mono fun _ hi ↦ hi.1 u), fun u v ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((ha u).mul (hb v)) (ha (u + v))
    (hc.mono fun _ hi ↦ hi.2 u v)

variable {L : ℕ}

theorem HasRatios.axis {h g : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {m : ℝ}
    (hG : HasRatios h g) (hm : 0 ≤ m)
    (hp : ∀ (x : Fin 2 → ZMod L) (μ : Fin 2) (j : ZMod L),
       m ≤ g (pairCharge x (x + Pi.single μ j))) : AxisBound h m := by
  intro x μ j u
  rw [← mul_pow, mul_comm m]
  exact pow_le_pow_left₀ (mul_nonneg (hG.1 _) hm)
    ((mul_le_mul_of_nonneg_left (hp x μ j) (hG.1 u)).trans (hG.2 _ _)) _

end LGT.Ising.Boundary
