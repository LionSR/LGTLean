/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Cones
import LGTLean.Net.Crossing.LocalTests

/-!
# Two transported symmetries that cross at a point

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let `A` and `B` be unitaries with `A B = z B A`
and `|1 - z| ≥ 1`, which commute with a matrix `R`, typically the projection onto a low-energy
subspace. Suppose that `A` has the two tails of `HasTwoTails` in a function `ρ` and `B` has them in
`σ`, as for observables transported from two lines, and that `dist o x ≤ ρ x + σ x` for all sites
`x`.

Then for every `r ≥ coneRadius s D m M` the unitaries `A` and `B` are within `1 / 32` of
contractions supported in sets that intersect only inside the ball of radius `r` about `o`. This is
the property `ManyBody.Crossing.Crosses X R (ball o r) A B`. The radius `coneRadius` depends only on
the growth constants `D`, `m`, the bandwidth `s` and the bound `M` on the terms, not on the filter
index or on the lengths of the lines.

## Main definitions

* `ManyBody.SpectralFlow.coneRadius`: the radius.

## Main results

* `ManyBody.SpectralFlow.crosses_ball`: the statement above.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Crossing

/-- A radius from which the approximation of `HasTwoTails.cone` has an error at most `1 / 32`. -/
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

/-- For `r ≥ coneRadius s D m M`, a contraction with the two tails in `ρ` is within `1 / 32` of a
contraction supported in the cone of `ρ` at `o` with radius `r`. -/
theorem HasTwoTails.cone_at_radius (h : HasTwoTails X ρ p s D m M A)
    (g : Geometry V D m) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hr : coneRadius s D m M ≤ r) (o : V) :
    ∃ Y ∈ supportedOperators X (g.cone o ρ r), ‖Y‖ ≤ 1 ∧ ‖A - Y‖ ≤ 1 / 32 := by
  obtain ⟨Y, hY, hn, he⟩ := h.cone g hs hD hM o r
  have ha := rateBase_pos hs D m hM
  exact ⟨Y, hY, hn, he.trans (radius_estimate (by positivity) (coneAmplitude_nonneg _ hD _ _) hr)⟩

/-- **Two transported symmetries crossing at `o`.** Let the unitaries `A`, `B` commute with `R` and
satisfy `A B = z B A` with `|1 - z| ≥ 1`. Let `A` have the two tails in `ρ` and `B` in `σ`, where
`dist o x ≤ ρ x + σ x` for all `x`. For `r ≥ coneRadius s D m M` both are within `1 / 32` of
contractions whose supports intersect only in the ball of radius `r` about `o`. -/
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
