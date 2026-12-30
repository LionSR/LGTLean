/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNClock
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The clock and shift relation with a lowering shift operator

Emonts, Bañuls, Cirac and Zohar use on each link of a `ℤ_N` gauge theory the operators
`Q |q⟩ = e^{iδq} |q⟩` and `P |q⟩ = |q - 1⟩`, `δ = 2π/N`.

**Local fix (phase of the clock and shift relation):** the source prints `P† Q P = e^{iδQ}`, to be
read as `P† Q P = e^{iδ} Q`. For the operators above the phase is `e^{-iδ}`. The printed phase holds
for `P |q⟩ = |q + 1⟩`. See `docs/paper-gaps/ebcz20_clock_shift.tex`.

Here `Q` and `P` are the operators `LGT.ZNClock.clock` and `LGT.ZNClock.shift`, which are called `P`
and `Q` in the source of that file, and `c g₀` is `e^{iδ}`.

Source: arXiv:2008.00882 (`main.tex`), lines 229–234 (the relation), lines 260–266 (the operators).

## Main results

* `LGT.ClockShift.conj_shift` — `P† Q P = e^{-iδ} Q`.
* `LGT.ClockShift.conj_shift_ne` — `P† Q P ≠ e^{iδ} Q` for `N ≥ 3`.
-/

namespace LGT

namespace ClockShift

open ZNClock

variable (N : ℕ) {G : Type*} [Group G] (c : G →* ℂˣ) (hcN : c ^ N = 1) (g₀ : G)

/-- **`P⁻¹ Q P = e^{-iδ} Q`** for `Q |q⟩ = e^{iδq} |q⟩` and `P |q⟩ = |q - 1⟩`; `Pinv` is the inverse
of `P`, which is its adjoint. Source, corrected: arXiv:2008.00882, lines 229–234. -/
theorem conj_shift {Pinv : Module.End ℂ (ZMod N →₀ ℂ)} (hP : Pinv * shift N = 1) :
    Pinv * clock N c hcN g₀ * shift N = ((c g₀ : ℂ))⁻¹ • clock N c hcN g₀ := by
  have h : clock N c hcN g₀ * shift N = (c g₀ : ℂ)⁻¹ • (shift N * clock N c hcN g₀) := by
    have h1 := congrArg (clock N c hcN g₀ * ·) (clockInv_mul_shift_mul_clock N c hcN g₀)
    simp only [← mul_assoc, clock_mul_clockInv, one_mul] at h1
    rw [h1, mul_smul_comm, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, hP, one_mul]

/-- **The printed phase is wrong for `N ≥ 3`**: `P⁻¹ Q P ≠ e^{iδ} Q`. Source, refuted:
arXiv:2008.00882, lines 229–234. -/
theorem conj_shift_ne {Pinv : Module.End ℂ (ZMod N →₀ ℂ)} (hP : Pinv * shift N = 1)
    (hc : IsPrimitiveRoot (c g₀ : ℂ) N) (hN : 3 ≤ N) :
    Pinv * clock N c hcN g₀ * shift N ≠ (c g₀ : ℂ) • clock N c hcN g₀ := by
  rw [conj_shift N c hcN g₀ hP]
  intro h
  have h1 := congrArg (· * clockInv N c hcN g₀) h
  simp only [smul_mul_assoc, clock_mul_clockInv] at h1
  have h2 := DFunLike.congr_fun (LinearMap.congr_fun h1 (Finsupp.single 0 1)) 0
  simp only [LinearMap.smul_apply, one_apply_eq_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h2
  have h3 : (c g₀ : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← inv_mul_cancel₀ (Units.ne_zero (c g₀)), h2]
  exact absurd (Nat.le_of_dvd two_pos (hc.dvd_of_pow_eq_one 2 h3)) (by lia)

end ClockShift

end LGT
