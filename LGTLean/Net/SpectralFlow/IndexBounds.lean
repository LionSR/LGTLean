/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Adaptive
import LGTLean.Net.SpectralFlow.Localization

/-!
# Propagation constants as functions of the filter index

The generator strength is independent of the filter index. The remaining cost of
summing the tail over all sites is at most polynomial of degree `m + 1` in the index.
All bounds are uniform in the number of sites, the local dimension and the band rank.

This belongs with the spectral flow estimates in QICLean once the interface settles.
-/

open SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {s D M : ℝ} {p : ℕ}

/-- Coefficient of the polynomial bounding the total weight incident on a site. -/
def massScale (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := D * (2 * scaleCost (rateBase s D m M / 2) m)

theorem massScale_nonneg (s : ℝ) (hD : 0 ≤ D) (m : ℕ) (M : ℝ) :
    0 ≤ massScale s D m M :=
  mul_nonneg hD (mul_nonneg (by norm_num) (scaleCost_nonneg ..))

theorem weightMass_le (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    weightMass D m (rate p s D m M / 2) (kernelExponent p) ≤
      massScale s D m M * p ^ (m + 1) := by
  rw [rate, div_right_comm, weightMass, massScale, mul_assoc D]
  exact mul_le_mul_of_nonneg_left (tsum_scale_le hp (half_pos (rateBase_pos hs D m hM)) m) hD

variable {V n : Type*} [Fintype V] [Fintype n] [DecidableEq n]
  {m : ℕ} {g : Geometry V D m} {ρ : V → ℕ}
  {ℬ : LocalNet ℂ V (Matrix n n ℂ)} {H : ℝ → Matrix n n ℂ} {F U O X : Matrix n n ℂ}

/-- **Almost exponential locality at a prescribed separation.** At distance `d` choose
the transport with index `adaptiveIndex d`. The same transport works for every pair of
operators obeying this separation. This assertion permits changing the transport when
changing the scale. -/
theorem IsTransport.norm_lie_le_adaptive {d : ℝ} (hU : IsTransport (adaptiveIndex d) s H F U)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian) (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasTerms ℬ g M (H t))
    (hF : HasTerms ℬ g M F) (hρ : g.IsDistance ρ) {R Z : Finset V}
    (hρR : ∀ x ∈ R, ρ x = 0) (hd : 0 ≤ d) (hρZ : ∀ x ∈ Z, d ≤ ρ x)
    (hO : O ∈ ℬ.region R) (hX : X ∈ ℬ.region Z) :
    ‖⁅X, star U * O * U⁆‖ ≤ 2 * Real.exp (2 * generatorStrength s D m M) * Z.card *
      Real.exp (-(2 * adaptiveRate (rateBase s D m M) * nearLinear d)) * ‖O‖ * ‖X‖ := by
  refine (hU.norm_lie_le (adaptiveIndex_pos d) hs hD hM hH hT hF hρ hρR hd hρZ hO hX).trans ?_
  gcongr _ * Real.exp (-?_) * ‖O‖ * ‖X‖
  exact nearLinear_le_adaptive (rateBase_pos hs D m hM) hd

end ManyBody.SpectralFlow

end
