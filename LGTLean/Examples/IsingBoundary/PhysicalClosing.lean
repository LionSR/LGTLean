/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriticalClosing
import LGTLean.Examples.IsingBoundary.PhysicalFirst

/-!
# The first excitation energy at the transition of the gauge theory

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector.
`HasFirstGap (chargeClass L 1 1) H d` says that `d` is the distance of the two lowest energies of
`H` in this sector, counted with multiplicity.

`HasTopologicalOrder a b` says that the ℤ₂ gauge theory with electric coupling `a` and magnetic
coupling `b` has on the `L × L` torus four lowest levels, one in each winding sector, with
exponentially small splittings and a gap above them that is uniform in `L`. For `a > 0` and
`b = 2|β| > 0` it holds if and only if `a < ℓ |β|`, for a number `ℓ > 0`.

For all `a > 0` and `L ≥ 2` this distance exists and is at least `c b/L³⁸`, `b = 2|β|`, with a
universal constant `c > 0`. At the transition `a = ℓ |β|` it tends to zero as `L → ∞`, under the
hypothesis `VanishingAtOnset b`: in the dual transverse-field Ising model on `(ℤ/L)²` the residual
magnetization, the limit of the magnetization per site as first `L → ∞` and then the longitudinal
field decreases to zero, exists and vanishes at the infimum of the couplings `a` for which it is
positive. This is a result of the literature and is not proved here.

## Main results

* `LGT.Z2.exists_sharp_untwisted_closing`: the lower bound and the closing at the transition.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b d g : ℝ}

/-- **The first excitation energy at the transition.** There are `ℓ, c > 0` such that for `a > 0`
and `β < 0`, with `b = 2|β|`:

* the gauge theory has topological order at `(a, b)` if and only if `a < ℓ |β|`;
* for every `L ≥ 2` the distance of the two lowest energies in the untwisted sector exists and is at
  least `c b/L³⁸`;
* if `a = ℓ |β|` and the residual magnetization vanishes at its onset, this distance tends to zero
  as `L → ∞`. -/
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
