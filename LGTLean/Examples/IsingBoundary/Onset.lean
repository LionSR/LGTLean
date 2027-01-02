/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.IsingBoundary.CriticalClosing

/-!
# The onset of the residual magnetization is the transition of the gauge theory

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. This model is dual to the ℤ₂ lattice gauge theory with electric coupling `a` and
magnetic coupling `b`.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

`HasTopologicalOrder a b` says that the ℤ₂ gauge theory with electric coupling `a` and magnetic
coupling `b` has on the `L × L` torus four lowest levels, one in each winding sector, with
exponentially small splittings and a gap above them that is uniform in `L`. For `a > 0` and
`b = 2|β| > 0` it holds if and only if `a < ℓ |β|`, for a number `ℓ > 0`.

Residual order (`ResidualOrder a b`) is a lower bound on the magnetization per site in a small
longitudinal field `u > 0` that is uniform in `u` and holds on arbitrarily large squares of odd
width.

The finite criterion excludes residual order. Conversely, if it fails at `(a, β)`, then there is
residual order at the couplings `(ρ a, −2β/ρ)` for every `ρ > 1`; here long-range order on even
squares is used, and a comparison of energies passes to odd squares. Hence the infimum of the
couplings `a ≥ 0` with residual order is `ℓ |β|`, the threshold for topological order. Nothing is
assumed about the existence of limits `L → ∞`, and nothing is said about residual order at the
threshold.

If the residual magnetization exists as an iterated limit (`IsResidualMagnetization`), then it
follows that the infimum of the couplings with positive residual magnetization is the same number.

## Main results

* `LGT.Ising.Boundary.residual_of_failure`: residual order slightly above a failure of the
  criterion.
* `LGT.Ising.Boundary.exists_sharp_residual`: the threshold for residual order.
* `LGT.Ising.Boundary.exists_sharp_magnetization`: the threshold for the residual magnetization.
-/

open Filter Topology Matrix

noncomputable section

namespace LGT.Ising.Boundary
open GroupElement Z2 FieldResponse

variable {a b β ρ : ℝ}

/-- Let `a > 0` and `β < 0`, and suppose that the finite criterion fails at `(a, β)`. Then for every
`ρ > 1` there is residual order at the bond coupling `ρ a` and the transverse field `−2β/ρ`. -/
theorem residual_of_failure (ha : 0 < a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (hρ : 1 < ρ) :
    ResidualOrder (ρ * a) (-(2 * (β / ρ))) := by
  obtain ⟨c, hc, L₀, hL⟩ := exists_torus_order ha hβ hno hρ
  have hρ' : 0 < ρ := by linarith
  have hb : 0 < -(2 * (β / ρ)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos hβ hρ'))
  refine residual_of_order (mul_pos hρ' ha).le hb hc ?_
  rw [frequently_atTop]
  intro n
  let L := 2 * (n + L₀ + 1)
  have he : Even L := ⟨n + L₀ + 1, by unfold L; omega⟩
  refine ⟨L, by unfold L; omega, ?_⟩
  intro _
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) (ρ * a) (-(2 * (β / ρ)))).eigenvalues
  refine ⟨i, hi, spin_lower (a := ρ * a) (b := -(2 * (β / ρ))) (i := i) ?_⟩
  intro p q
  refine ge_of_tendsto (tendsto_thermalPair hb hi p q) ?_
  filter_upwards [hL L he (by unfold L; omega), eventually_gt_atTop 0] with T ht hT
  refine ge_of_tendsto (tendsto_timePair _ _ hT p q) ?_
  filter_upwards [ht] with m hm
  exact hm _ (time_eq hT m) _ _ rfl

variable {l : ℝ}

/-- Suppose that the finite criterion at `(a, β)` implies `a < l |β|`, for all `a > 0` and `β < 0`.
Then there is residual order at the bond coupling `a` and the transverse field `2|β|` whenever
`a > l |β|`. -/
theorem residual_above (hc : ∀ {a β : ℝ}, 0 < a → β < 0 →
    HasFiniteCriterion a β → a < l * |β|) (ha : 0 < a) (hβ : β < 0)
    (hlt : l * |β| < a) : ResidualOrder a (2 * |β|) := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 1, l * |r * β| * r < a := by
    have H : Continuous fun r : ℝ ↦ l * |r * β| * r := by fun_prop
    exact ((H.tendsto 1).eventually_lt_const (by simpa using hlt)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, hr, h⟩ := (hs.and self_mem_nhdsWithin).exists
  change 1 < r at h
  have hr' : 0 < r := by linarith
  have han := div_pos ha hr'
  have hbn := mul_neg_of_pos_of_neg hr' hβ
  have hno : ¬ HasFiniteCriterion (a / r) (r * β) :=
    fun hu ↦ ((lt_div_iff₀ hr').mpr hr).not_ge (hc han hbn hu).le
  have hres := residual_of_failure han hbn hno h
  rw [mul_div_cancel₀ _ hr'.ne', mul_div_cancel_left₀ _ hr'.ne'] at hres
  rwa [abs_of_neg hβ, mul_neg]

private theorem onset_eq {S : Set ℝ} {a : ℝ} (h₁ : ∀ x ∈ S, a ≤ x)
    (h₂ : ∀ x, a < x → x ∈ S) : sInf S = a := by
  have hn : S.Nonempty := ⟨a + 1, h₂ _ (lt_add_one a)⟩
  refine le_antisymm ?_ (le_csInf hn h₁)
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := exists_between h
  exact hx'.not_ge (csInf_le ⟨a, h₁⟩ (h₂ x hx))

/-- **The onset of residual order.** There is `ℓ > 0` such that for every `β < 0` and the transverse
field `b = 2|β|`: for `a > 0` the gauge theory has topological order if and only if `a < ℓ |β|`;
there is no residual order for `0 ≤ a < ℓ |β|`; there is residual order for `a > ℓ |β|`; and `ℓ |β|`
is the infimum of the couplings `a ≥ 0` with residual order. -/
theorem exists_sharp_residual : ∃ l : ℝ, 0 < l ∧ ∀ {β : ℝ}, β < 0 →
    (∀ a > 0, HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (∀ a ≥ 0, a < l * |β| → ¬ ResidualOrder a (2 * |β|)) ∧
    (∀ a, l * |β| < a → ResidualOrder a (2 * |β|)) ∧
    sInf {a | 0 ≤ a ∧ ResidualOrder a (2 * |β|)} = l * |β| := by
  obtain ⟨l, hl, h⟩ := sharp_criterion_iff
  refine ⟨l, hl, fun {β} hβ ↦ ?_⟩
  have hp := mul_pos hl (abs_pos.mpr hβ.ne)
  have hlo (a : ℝ) (ha : 0 ≤ a) (hlt : a < l * |β|) : ¬ ResidualOrder a (2 * |β|) := by
    refine no_residual_of_criterion ha hβ ?_ (by rw [abs_of_neg hβ, mul_neg])
    rcases ha.eq_or_lt with h₀ | h₀
    · subst a
      exact hasFiniteCriterion_of_le le_rfl hβ (by linarith)
    exact (h h₀ hβ).2.mpr hlt
  have hhi (a : ℝ) (hlt : l * |β| < a) : ResidualOrder a (2 * |β|) :=
    residual_above (fun hx hy ↦ (h hx hy).2.mp) (hp.trans hlt) hβ hlt
  exact ⟨fun _ ha ↦ (h ha hβ).1, hlo, hhi,
    onset_eq (fun a ha ↦ le_of_not_gt fun hlt ↦ hlo a ha.1 hlt ha.2)
      (fun a hlt ↦ ⟨(hp.trans hlt).le, hhi a hlt⟩)⟩

/-- There is `ℓ > 0` such that for every `β < 0`, for `a > 0` the gauge theory has topological order
at `(a, 2|β|)` if and only if `a < ℓ |β|`, and such that, if the residual magnetization `M a` exists
for all `a ≥ 0`, then the infimum of `{a ≥ 0 | M a > 0}` is `ℓ |β|`. The value of `M` at this point
is not determined. The order of limits is the one in arXiv:1405.6946v2, equation (3), with periodic
squares as in arXiv:0901.0328v2, equation (6.1). -/
theorem exists_sharp_magnetization : ∃ l : ℝ, 0 < l ∧ ∀ {β : ℝ}, β < 0 →
    (∀ a > 0, HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    ∀ M : ℝ → ℝ, (∀ a ≥ 0, IsResidualMagnetization a (2 * |β|) (M a)) →
      sInf {a | 0 ≤ a ∧ 0 < M a} = l * |β| := by
  obtain ⟨l, hl, h⟩ := exists_sharp_residual
  refine ⟨l, hl, fun {β} hβ ↦ ⟨(h hβ).1, fun M hm ↦ ?_⟩⟩
  have hs : {a | 0 ≤ a ∧ 0 < M a} = {a | 0 ≤ a ∧ ResidualOrder a (2 * |β|)} := by
    ext a
    exact and_congr_right fun ha ↦
      ((hm a ha).order_iff (mul_pos two_pos (abs_pos.mpr hβ.ne))).symm
  rw [hs]
  exact (h hβ).2.2.2

end LGT.Ising.Boundary
