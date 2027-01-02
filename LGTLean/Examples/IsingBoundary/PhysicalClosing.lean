/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriticalClosing
import LGTLean.Examples.IsingBoundary.PhysicalFirst

/-!
# The first physical spacing at criticality

We use the same sharp coupling as the topological-order test. The
first spacing within the physical sector with trivial charges and
trivial winding exists and has a universal polynomial lower bound.
Its convergence to zero at criticality is deduced from the external
magnetization theorem stated in Residual.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b d g : ℝ}

/-- All sizes L ≥ 2 are included. Only the upper limit invokes
vanishing of the residual magnetization. -/
theorem exists_sharp_untwisted_closing :
    ∃ l c : ℝ, 0 < l ∧ 0 < c ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
      (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∃ d : ℝ, c * (2 * |β|) / (L : ℝ) ^ 38 ≤ d ∧
        HasFirstGap (chargeClass L 1 1)
          (couplings (L := L) a (2 * |β| : ℝ)).interaction.hamiltonian d) ∧
      (a = l * |β| → VanishingAtOnset (2 * |β|) →
        ∀ d : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L → HasFirstGap (chargeClass L 1 1)
          (couplings (L := L) a (2 * |β| : ℝ)).interaction.hamiltonian (d L)) →
           Tendsto d atTop (𝓝 0)) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_even_closing
  obtain ⟨c, hc, hc'⟩ := exists_uniform_first
  refine ⟨l, c, hl, hc, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, ?_, ?_⟩⟩
  · intro L _ hL
    exact hc' L hL a _ ha.le (mul_pos two_pos (abs_pos.mpr hβ.ne))
  intro he hon d hd
  refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with L hl'
    have : NeZero L := ⟨by omega⟩
    exact hy.trans_le (hd L hl').1
  filter_upwards [eventually_ge_atTop 2, (h ha hβ).2 he hon y hy] with L hl' hn
  have : NeZero L := ⟨by omega⟩
  have hb : 0 < 2 * |β| := mul_pos two_pos (abs_pos.mpr hβ.ne)
  exact lt_of_not_ge fun h' ↦ hn ((first_iff_even hb hl' (hd L hl') y).mpr h')

end LGT.Z2
