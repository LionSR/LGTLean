/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Adaptive
import LGTLean.Net.SpectralFlow.Localization

/-!
# Locality of spectral flow with an index adapted to the distance

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. For Hermitian
matrices `H t`, a direction `F`, a filter index `p` and a bandwidth `s`, `IsTransport p s H F U`
says that the unitary `U` is a limit, along uniform subdivisions of `[0, 1]` with mesh tending to
zero, of the ordered products of the exponentials `exp (i δ K_t)`. Here
`K_t = generator p s (H t) F` is the filtered generator of the spectral flow. Assume that `H t` for
`0 ≤ t < 1` and `F` are sums of terms of range one and norm at most `M`, one for each site
(`HasTerms`), and let `s > 0`.

The decay of the transported observables involves the filter index `p` through the rate `κ / p`,
`κ = rateBase s D m M`, and the exponent `p / (p + 1)`. We show:

* For `p ≥ 1`, the sum over all sites of the weights with the rate `κ / (2 p)` is at most
  `massScale s D m M * p ^ (m + 1)`, polynomial in `p`.
* Let `d ≥ 0` and `p = adaptiveIndex d = ⌊log (1 + d)⌋ + 1`. For `O` in the algebra of `R` and `X`
  in the algebra of a region `Z` at distance at least `d` from `R`,

      ‖[X, U* O U]‖ ≤ 2 e^{2 J} |Z| exp (-2 κ' d / (1 + log (1 + d))) ‖O‖ ‖X‖,

  with `J = generatorStrength s D m M` and `κ' = adaptiveRate κ`. The constants do not depend on the
  number of sites, on the local dimensions or on the number of levels of a band.

The transport `U` in the second statement depends on `d` through the filter index.

## Main definitions

* `ManyBody.SpectralFlow.massScale`: the constant in the first bound.

## Main results

* `ManyBody.SpectralFlow.weightMass_le`: the first bound.
* `ManyBody.SpectralFlow.IsTransport.norm_lie_le_adaptive`: the second bound.
-/

open SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {s D M : ℝ} {p : ℕ}

/-- The coefficient of `p ^ (m + 1)` in the bound for the sum of the weights over all sites. -/
def massScale (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ := D * (2 * scaleCost (rateBase s D m M / 2) m)

theorem massScale_nonneg (s : ℝ) (hD : 0 ≤ D) (m : ℕ) (M : ℝ) :
    0 ≤ massScale s D m M :=
  mul_nonneg hD (mul_nonneg (by norm_num) (scaleCost_nonneg ..))

/-- For `p ≥ 1`, `s > 0` and `D, M ≥ 0`, the bound `weightMass` for the sum over all sites of the
weights with the rate `rate p s D m M / 2` and the exponent `p / (p + 1)` is at most
`massScale s D m M * p ^ (m + 1)`. -/
theorem weightMass_le (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    weightMass D m (rate p s D m M / 2) (kernelExponent p) ≤
      massScale s D m M * p ^ (m + 1) := by
  rw [rate, div_right_comm, weightMass, massScale, mul_assoc D]
  exact mul_le_mul_of_nonneg_left (tsum_scale_le hp (half_pos (rateBase_pos hs D m hM)) m) hD

variable {V n : Type*} [Fintype V] [Fintype n] [DecidableEq n]
  {m : ℕ} {g : Geometry V D m} {ρ : V → ℕ}
  {ℬ : LocalNet ℂ V (Matrix n n ℂ)} {H : ℝ → Matrix n n ℂ} {F U O X : Matrix n n ℂ}

/-- **Almost exponential locality at a given distance.** Let `U` be a transport with the filter
index `adaptiveIndex d`, along Hermitian `H t` in the direction `F`, where `F` and the `H t`,
`0 ≤ t < 1`, are sums of terms of range one and norm at most `M`. Let the distance coordinate `ρ`
vanish on `R` and be at least `d ≥ 0` on `Z`. For `O` in the algebra of `R` and `X` in the algebra
of `Z`, the norm of `[X, U* O U]` is at most
`2 e^{2 J} |Z| exp (-2 κ' d / (1 + log (1 + d))) ‖O‖ ‖X‖`, with `J = generatorStrength s D m M` and
`κ' = adaptiveRate (rateBase s D m M)`. -/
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
