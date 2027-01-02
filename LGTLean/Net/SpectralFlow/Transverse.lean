/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Cones
import LGTLean.Net.Crossing.LocalTests

/-!
# A bounded pinning radius for transverse symmetries

Two distance coordinates control a crossing if their sum bounds the
distance to its centre. The radius depends on the gap, strength and
geometry alone. It is independent of the length of the symmetry operators
and of the filter index.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Crossing

/-- Radius ensuring accuracy 1/32 for each cone approximation. -/
def coneRadius (s D : ℝ) (m : ℕ) (M : ℝ) : ℕ :=
  ⌈(Real.log (1 + 32 * coneAmplitude s D m M) / (rateBase s D m M / 8)) ^ 2⌉₊

private theorem radius_estimate {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {r : ℕ}
    (hr : ⌈(Real.log (1 + 32 * C) / a) ^ 2⌉₊ ≤ r) :
    C * Real.exp (-(a * (r : ℝ) ^ kernelExponent 1)) ≤ 1 / 32 := by
  have ht := (Nat.le_ceil _).trans (Nat.cast_le.2 hr : (⌈_⌉₊ : ℝ) ≤ r)
  have he : Real.log (1 + 32 * C) / a ≤ Real.sqrt r := Real.le_sqrt_of_sq_le ht
  rw [div_le_iff₀ ha, mul_comm _ a] at he
  have h := Real.exp_le_exp.2 he
  rw [Real.exp_log (by positivity), Real.sqrt_eq_rpow] at h
  rw [show kernelExponent 1 = 1 / 2 by norm_num [kernelExponent],
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}
  {R B : Matrix (Config X) (Config X) ℂ} {o : V} {r : ℕ}

theorem HasTwoTails.cone_at_radius (h : HasTwoTails X ρ p s D m M A)
    (g : Geometry V D m) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hr : coneRadius s D m M ≤ r) (o : V) :
    ∃ Y ∈ supportedOperators X (g.cone o ρ r), ‖Y‖ ≤ 1 ∧ ‖A - Y‖ ≤ 1 / 32 := by
  obtain ⟨Y, hY, hn, he⟩ := h.cone g hs hD hM o r
  have ha := rateBase_pos hs D m hM
  exact ⟨Y, hY, hn, he.trans (radius_estimate (by positivity) (coneAmplitude_nonneg _ hD _ _) hr)⟩

/-- Local obstruction at the intersection of dressed symmetries. -/
theorem crosses_ball {σ : V → ℕ}
    (hA : HasTwoTails X ρ p s D m M A) (hB : HasTwoTails X σ p s D m M B)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hr : coneRadius s D m M ≤ r)
    (ha : A ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (hb : B ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (h1 : Commute R A) (h2 : Commute R B)
    (hz : ∃ z : ℂ, 1 ≤ ‖1 - z‖ ∧ A * B = z • (B * A))
    (hc : ∀ x, g.dist o x ≤ ρ x + σ x) : Crosses X R (g.ball o r) A B :=
  ⟨ha, hb, h1, h2, hz, _, _, g.cone_inter_subset hc r,
    hA.cone_at_radius g hs hD hM hr _, hB.cone_at_radius g hs hD hM hr _⟩

end ManyBody.SpectralFlow

end
