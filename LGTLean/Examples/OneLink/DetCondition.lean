/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.CriticalLine

/-!
# When the `SU(N)` and `U(N)` limits agree for every `h`

For `A = e^μ C`, `B = e^{-μ} C⁻¹`, `C` with positive eigenvalues, the `SU(N)` one-link integral of
arXiv:2008.00773 depends on `ν = μ + N⁻¹ log det C` only (`LGT.OneLink.sunSeriesDiag`), and the
`U(N)` integral on none of them. If `ν` does not depend on `N`, the large-`N` limit is
`LGT.OneLink.freeEnergy h ν` (`LGT.OneLink.tendsto_log_sunSeriesDiag`), and

* if `ν ≠ 0`, the limits for the two groups differ for every `h ≥ 1`
  (`LGT.OneLink.freeEnergy_lt_of_one_le`);
* the limits agree for all `h > 0` if and only if `ν = 0`
  (`LGT.OneLink.forall_freeEnergy_eq_iff`), that is `det A = det B`.

This replaces, for these `A` and `B`, the condition `Re A = Re B` of the source's Introduction and
Summary, which is not necessary (`LGT.OneLink.tendsto_log_sunSeriesDiag_alt`).
-/

open Filter

open scoped Topology

namespace LGT.OneLink

variable {h : ℝ}

/-- The large-`N` limit for `A = e^μ C`, `B = e^{-μ} C⁻¹` if `ν = μ + N⁻¹ log det C` is constant. -/
theorem tendsto_log_sunSeriesDiag (hh : 0 < h) {μ ν : ℝ} (c : (N : ℕ) → Fin N → ℝ)
    (hν : ∀ᶠ N : ℕ in atTop, μ + (∑ i, Real.log (c N i)) / N = ν) :
    Tendsto (fun N : ℕ ↦ Real.log (sunSeriesDiag N h μ (c N)) / (N : ℝ) ^ 2) atTop
      (𝓝 (freeEnergy h ν)) := by
  refine (tendsto_log_sunSeries hh ν).congr' ?_
  filter_upwards [hν] with N hN
  rw [sunSeriesDiag, hN]

/-- For `h ≥ 1` there is no `U(N)` regime at `ν ≠ 0`. -/
theorem freeEnergy_lt_of_one_le (h1 : 1 ≤ h) {ν : ℝ} (hν : ν ≠ 0) :
    freeEnergy h 0 < freeEnergy h ν := by
  refine freeEnergy_lt_of_lt (one_pos.trans_le h1) ?_
  rw [muC, ite_eq_right (not_lt.mpr h1)]
  exact abs_pos.mpr hν

/-- **The two limits agree for all `h > 0` exactly if `ν = 0`.** -/
theorem forall_freeEnergy_eq_iff (ν : ℝ) :
    (∀ h > 0, freeEnergy h ν = freeEnergy h 0) ↔ ν = 0 := by
  constructor
  · intro H
    by_contra hν
    exact (freeEnergy_lt_of_one_le le_rfl hν).ne' (H 1 one_pos)
  · rintro rfl _ _
    rfl

end LGT.OneLink
