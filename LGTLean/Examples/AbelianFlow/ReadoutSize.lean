/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Rectangles
import LGTLean.Net.SpectralFlow.DecoderLowerBound

/-!
# The number of links needed to read the state of a band

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`HasDecoder X (G × G) W K ε` means that operators supported in `K` define an isometry that maps
every unit vector of `W` to a state of a register of dimension `|G| ^ 2` times one fixed residual
state, up to an error `ε` in norm.

Let `HasUniformCodeBounds W g M`, `p ≥ 1` and `ε > 0`.

* Upper bound: `W` has a decoder with error `ε` on at most `readoutBudget p g M ε L` links. This
  number is of order `L (log L) ^ (1 + 1 / p)` for fixed `ε`. It can be chosen to avoid any set `R`
  of lost links with `4 |R| ≤ L` and `C |R| / L ≤ ε / 2`, where `C = recoveryPrefactor p g M`.
* Lower bound: if `G` has at least two elements, every decoder on a set `K` of links with error `ε`
  satisfies `(1 - 2 ε ^ 2) L ≤ codePrefactor p (g / 4) M · |K|`. This is a bound linear in `L` if
  `ε < 1 / √2`.

The statements concern the number of links that a decoder acts on, not the number of gates needed to
implement it.

## Main definitions

* `LGT.AbelianFields.recoveryPrefactor`, `LGT.AbelianFields.readoutBudget`: the constant `C` and the
  number of links in the upper bound.

## Main results

* `LGT.AbelianFields.HasUniformCodeBounds.readout_size`: both bounds.
-/

open Finset ManyBody ManyBody.SpectralFlow SpectralFilter

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {g M ε : ℝ} {p : ℕ}

/-- One plus the constant `recoveryCost` in the error of the decoders on thin crosses, for the
filter index `p`. -/
def recoveryPrefactor (p : ℕ) (g M : ℝ) :=
  1 + recoveryCost (decoderCost (g / 4) M) (rate p (g / 4) 8 2 M) (kernelExponent p)

/-- The bound `4 L (2 r - 1)` for the number of links of a thick cross, with a radius `r ≥ 1` for
which the error of the decoder is at most `ε / 2`. -/
def readoutBudget (p : ℕ) (g M ε : ℝ) (L : ℕ) :=
  4 * L * (2 * max 1 (requiredBuffer (recoveryPrefactor p g M) (rate p (g / 4) 8 2 M / 2)
    (kernelExponent p) (ε / 2) L) - 1)

/-- **Upper and lower bounds on the support of a decoder.** Let `HasUniformCodeBounds W g M`, `G`
nontrivial, `p ≥ 1` and `ε > 0`. For every set `R` of links with `4 |R| ≤ L` and
`recoveryPrefactor p g M · |R| / L ≤ ε / 2` there is a set `K` of at most `readoutBudget p g M ε L`
links, disjoint from `R`, on which `W` has a decoder with the error `ε`. Conversely, every set `K`
of links on which `W` has a decoder with the error `ε` satisfies
`(1 - 2 ε ^ 2) L ≤ codePrefactor p (g / 4) M · |K|`. -/
theorem HasUniformCodeBounds.readout_size [Nontrivial G] (h : HasUniformCodeBounds W g M)
    (hp : 1 ≤ p) (hε : 0 < ε) :
    (∀ R : Finset (TorusLink L L), 4 * R.card ≤ L →
      recoveryPrefactor p g M * (R.card / (L : ℝ)) ≤ ε / 2 →
      ∃ K : Finset (TorusLink L L), Disjoint K R ∧ K.card ≤ readoutBudget p g M ε L ∧
        HasDecoder (fun _ ↦ G) (G × G) W K ε) ∧
    ∀ K : Finset (TorusLink L L), HasDecoder (fun _ ↦ G) (G × G) W K ε →
      (1 - 2 * ε ^ 2) * L ≤ codePrefactor p (g / 4) M * K.card := by
  constructor
  · intro R hR hbudget
    let a := rate p (g / 4) 8 2 M
    let α := kernelExponent p
    let A := decoderCost (g / 4) M
    let B := recoveryPrefactor p g M
    let r := max 1 (requiredBuffer B (a / 2) α (ε / 2) L)
    have hs : 0 < g / 4 := by have := h.gap_pos; positivity
    have ha : 0 < a := rate_pos hp hs _ _ h.coupling_nonneg
    have hα : 0 < α := kernelExponent_pos hp
    have hA := decoderCost_nonneg hs h.coupling_nonneg
    have hC : 0 ≤ recoveryCost A a α :=
      mul_nonneg (mul_nonneg (by norm_num) hA)
        (weightMass_pos (by norm_num) 2 (half_pos ha) hα).le
    have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hC
    obtain ⟨u, hu⟩ := (h.decoder p hp).avoiding (R := R) hA ha hα (t := 1) le_rfl
      (by simpa using hR)
    refine ⟨thickCross (u, u) r \ R, sdiff_disjoint, (card_le_card sdiff_subset).trans
      (card_thickCross_le _ r), (hu r (le_max_left ..)).mono (Subset.refl _) ?_ ?_⟩
    · exact mul_nonneg hC (by positivity)
    have h1 := (requiredBuffer_le_iff hB (half_pos ha) hα (half_pos hε) L r).1 (le_max_right ..)
    have h2 : (R.card / (L : ℝ)) * Real.exp (-(a / 2 * ((1 : ℕ) : ℝ) ^ α)) ≤
        R.card / (L : ℝ) :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    have h3 : recoveryCost A a α ≤ B := le_add_of_nonneg_left zero_le_one
    refine le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) ?_
    rw [mul_add, ← mul_assoc]
    exact (add_le_add h1 ((mul_le_mul_of_nonneg_left h2 hB.le).trans hbudget)).trans_eq
      (add_halves ε)
  · intro K hK
    have h1 := hK.lower_bound ((h.code p hp).linear K)
    rw [div_mul_eq_mul_div] at h1
    exact (le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos L))).1 h1

end LGT.AbelianFields

end
