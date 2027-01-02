/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveReadout
import LGTLean.Net.SpectralFlow.DyadicPacking

/-!
# The fidelity of short-range correlated states with a band

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`ClustersAt (linkGeometry L) x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all
contractions `A`, `B` supported in regions at distance more than `d`, where the distance
`linkGeometry L` of two links is the sum of the two cyclic distances of their base points.

Let `HasUniformCodeBounds W g M` and `L ≥ 2`, and let the unit vector `x` have no correlations
beyond distance `d` (`ClustersAt (linkGeometry L) x d 0`). Then for every unit vector `y ∈ W`

    |⟨x, y⟩| ^ 2 ≤ |G| ^ 2 exp (-L / (80 (d + Δ))),    Δ = depthOffset (g / 4) M L.

The number `Δ` is of order `(log L) ^ 2`, with constants depending only on `g` and `M`. Conversely,
if `|⟨x, y⟩| ^ 2 ≥ ε > 0`, then `L ≤ 80 log (|G| ^ 2 / ε) (d + Δ)`. For a state prepared from a
product state by a unitary circuit of depth `t` with gates of diameter at most `s` this holds with
`d = 2 t s`.

The bound uses the hierarchy of separations of `ManyBody.SpectralFlow.exists_dyadic_scale`, with the
filter index `⌊log (1 + L)⌋ + 1` for the spectral flow.

## Main definitions

* `LGT.AbelianFields.depthOffset`: the number `Δ`.

## Main results

* `LGT.AbelianFields.HasUniformCodeBounds.fidelity`: the upper bound on the overlap.
* `LGT.AbelianFields.HasUniformCodeBounds.correlation_length`: the necessary correlation range.
* `LGT.AbelianFields.HasUniformCodeBounds.circuit_depth`: the necessary depth of a circuit.
-/

open ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M ε : ℝ} {d : ℕ}
  {x y : EuclideanSpace ℂ (TorusLink L L → G)}

/-- The number `Δ`, of order `(log L) ^ 2`, that is added to the correlation range in the bound of
the overlap. -/
def depthOffset (s M : ℝ) (L : ℕ) : ℝ :=
  packingOffset (torusScale s M) (rateBase s 8 2 M / 2) 3 L

theorem depthOffset_pos (hs : 0 < s) (hM : 0 ≤ M) (L : ℕ) : 0 < depthOffset s M L :=
  packingOffset_pos (torusScale_nonneg hs hM) (half_pos (rateBase_pos hs 8 2 hM)) _ _

omit [NeZero L] in
/-- Let `r, ε > 0`. If `ε ≤ q exp (-L / (80 (d + r)))`, then `L ≤ 80 log (q / ε) (d + r)`. -/
theorem range_of_fidelity {q r : ℝ} (hd : 0 < r) (hε : 0 < ε)
    (he : ε ≤ q * Real.exp (-(L / (80 * ((d : ℝ) + r))))) :
    (L : ℝ) ≤ 80 * Real.log (q / ε) * (d + r) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm ε,
    ← le_div_iff₀ hε] at he
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

namespace HasUniformCodeBounds

/-- **An upper bound on the overlap.** Let `HasUniformCodeBounds W g M` and `L ≥ 2`. If the unit
vector `x` has no correlations beyond distance `d`, then
`|⟨x, y⟩| ^ 2 ≤ |G| ^ 2 exp (-L / (80 (d + depthOffset (g / 4) M L)))` for every unit vector
`y ∈ W`. -/
theorem fidelity (h : HasUniformCodeBounds W g M) (hL : 2 ≤ L)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hc : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d 0) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 *
      Real.exp (-(L / (80 * (d + depthOffset (g / 4) M L)))) := by
  have hp := adaptiveIndex_pos L
  have hA := (costs_le hp h.scale_pos h.coupling_nonneg).1
  have ha := half_pos (rateBase_pos h.scale_pos 8 2 h.coupling_nonneg)
  obtain ⟨l, r, h1, h2, h3⟩ := exists_dyadic_scale
    (torusScale_nonneg h.scale_pos h.coupling_nonneg) ha hL hA d
  refine le_trans ((h.code _ hp).dyadic x hx d 0 hc l r h1 ?_ y hy hy')
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  intro n hn
  rw [zero_add, rate, div_right_comm]
  exact h2 n hn

/-- **The necessary correlation range.** Let `HasUniformCodeBounds W g M` and `L ≥ 2`. If the unit
vector `x` has no correlations beyond distance `d`, and `|⟨x, y⟩| ^ 2 ≥ ε > 0` for a unit vector
`y ∈ W`, then `L ≤ 80 log (|G| ^ 2 / ε) (d + depthOffset (g / 4) M L)`. -/
theorem correlation_length (h : HasUniformCodeBounds W g M) (hL : 2 ≤ L)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hc : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d 0)
    (hε : 0 < ε) (he : ε ≤ ‖⟪x, y⟫_ℂ‖ ^ 2) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / ε) *
      (d + depthOffset (g / 4) M L) := by
  exact range_of_fidelity (depthOffset_pos h.scale_pos h.coupling_nonneg L) hε
    (he.trans (h.fidelity hL hx hy hy' hc))

/-- **The necessary depth.** Let `HasUniformCodeBounds W g M` and `L ≥ 2`. Let the unit vector `x`
be prepared from a product vector by a unitary circuit of depth at most `t`, whose gates have
positive cost and diameter at most `s`. If `|⟨x, y⟩| ^ 2 ≥ ε > 0` for a unit vector `y ∈ W`, then
`L ≤ 80 log (|G| ^ 2 / ε) (2 t s + depthOffset (g / 4) M L)`. -/
theorem circuit_depth {G : Type} [Fintype G] [DecidableEq G]
    {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
    {x y : EuclideanSpace ℂ (TorusLink L L → G)} (h : HasUniformCodeBounds W g M) (hL : 2 ≤ L)
    {Γ : QuantumCircuit.Geometry (TorusLink L L)} [Finite Γ.Cell] (hpos : ∀ b, 0 < Γ.cost b)
    {s t : ℕ} (hd : CellDiameterLE (linkGeometry L) Γ s)
    (hp : QuantumCircuit.IsPreparedInDepth (X := fun _ ↦ G) Γ t x.ofLp)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hε : 0 < ε) (he : ε ≤ ‖⟪x, y⟫_ℂ‖ ^ 2) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / ε) *
      (2 * (t : ℝ) * s + depthOffset (g / 4) M L) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    h.correlation_length hL hx hy hy' (clustersAt_of_prepared hd hpos hp hx) hε he

end HasUniformCodeBounds

end LGT.AbelianFields

end
