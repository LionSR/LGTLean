/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveReadout
import LGTLean.Net.SpectralFlow.DyadicPacking

/-!
# Almost exponential fidelity obstruction for finite-depth preparation

Take the inverse transport once, with filter index of order `log L`. In the resulting
state on the unperturbed system use a dyadic hierarchy of separated parallel logical
loops. For input correlation range `d`, the squared overlap with any code state is at
most `q² exp(-L/(80 (d + 3 + C (1+log(1+L))^2)))`. The constants are independent of
`L` and the state. At fixed fidelity this gives a linear lower bound up to an explicit
additive quadratic logarithm.
-/

open ManyBody.SpectralFlow SpectralFilter
open scoped InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g s M ε : ℝ} {d : ℕ}
  {x y : EuclideanSpace ℂ (TorusLink L L → G)}

/-- The explicit additive correction to the range of correlations. -/
def depthOffset (s M : ℝ) (L : ℕ) : ℝ :=
  packingOffset (torusScale s M) (rateBase s 8 2 M / 2) 3 L

theorem depthOffset_pos (hs : 0 < s) (hM : 0 ≤ M) (L : ℕ) : 0 < depthOffset s M L :=
  packingOffset_pos (torusScale_nonneg hs hM) (half_pos (rateBase_pos hs 8 2 hM)) _ _

omit [NeZero L] in
/-- Convert an upper bound on the fidelity into a lower bound on the range.
The threshold can be any positive real number. -/
theorem range_of_fidelity {q r : ℝ} (hd : 0 < r) (hε : 0 < ε)
    (he : ε ≤ q * Real.exp (-(L / (80 * ((d : ℝ) + r))))) :
    (L : ℝ) ≤ 80 * Real.log (q / ε) * (d + r) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm ε,
    ← le_div_iff₀ hε] at he
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

namespace HasUniformCodeBounds

/-- **Dyadic amplification for exact finite correlation range.** This is a bound on
the entire band, uniform over its normalized superpositions. -/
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

/-- **Necessary range at any positive fidelity**, with an explicit additive correction. -/
theorem correlation_length (h : HasUniformCodeBounds W g M) (hL : 2 ≤ L)
    (hx : ‖x‖ = 1) (hy : y ∈ W) (hy' : ‖y‖ = 1)
    (hc : ClustersAt (X := fun _ ↦ G) (linkGeometry L) x d 0)
    (hε : 0 < ε) (he : ε ≤ ‖⟪x, y⟫_ℂ‖ ^ 2) :
    (L : ℝ) ≤ 80 * Real.log ((Fintype.card G : ℝ) ^ 2 / ε) *
      (d + depthOffset (g / 4) M L) := by
  exact range_of_fidelity (depthOffset_pos h.scale_pos h.coupling_nonneg L) hε
    (he.trans (h.fidelity hL hx hy hy' hc))

/-- **Circuit diameter times depth** from any product input, in the QICLean model.
There is no assumption on the shape of each gate cell beyond its diameter. -/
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
