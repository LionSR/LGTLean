/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DressedCrossing

/-!
# States that are products across many balls have small overlap with a band

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`. A vector `u` is pinned on a set `D` of links (`Pinned X D u`) if
`P u = u` for a projection `P` supported in `D` such that, for every operator `A` supported in `S`,
`P A P = Y P` with some `Y` supported in `S \ D`. This holds if `u` is a product of a vector on `D`
and one on the complement.

Let `I` be a set of links, `r ≥ testRadius (g / 4) M`, and let the unit vector `u` be pinned on the
ball of radius `r` about every link of `I`. Let `C = packingCost (g / 4) M r`. If `C L x ≤ |I|` with
`x ≥ 0`, then for every unit vector `v ∈ W`

    |⟨u, v⟩| ^ 2 ≤ C' exp (-γ x / (1 + log (1 + x))),    γ = -2 log (127 / 128),

with `C' = |G| ^ 2 e^γ`. If the balls belong to a positive fraction of the `2 L ^ 2` links, `x` is
proportional to `L`. Conversely, if `|⟨u, v⟩| ^ 2 ≥ F > 0`, then
`|I| < purityBudget |G| (g / 4) M r F * L`, a bound linear in `L`. Nothing is assumed about `u`
outside the balls.

## Main definitions

* `LGT.AbelianFields.crossingRate`, `LGT.AbelianFields.crossingPrefactor`,
  `LGT.AbelianFields.crossingLoss`: the constants `γ`, `C'` and the bound.
* `LGT.AbelianFields.purityBudget`: the coefficient of `L` in the converse.

## Main results

* `LGT.AbelianFields.HasDressedCode.purity`: the upper bound on the overlap.
* `LGT.AbelianFields.HasDressedCode.few_pure`: the converse.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality Crossing

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M s x : ℝ} {p r n t : ℕ} {I : Finset (TorusLink L L)}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- The constant `-log ((127 / 128) ^ 2)`. -/
def crossingRate : ℝ := -Real.log (survival ^ 2)

theorem crossingRate_pos : 0 < crossingRate := by
  have h := survival_pos
  exact neg_pos.2 (Real.log_neg (by positivity) (by nlinarith [survival_lt_one]))

/-- The constant `q ^ 2 exp (crossingRate)`. The exponential accounts for rounding the number of
balls. -/
def crossingPrefactor (q : ℕ) := (q : ℝ) ^ 2 * Real.exp crossingRate

theorem crossingPrefactor_pos {q : ℕ} (hq : 0 < q) : 0 < crossingPrefactor q := by
  unfold crossingPrefactor
  positivity

/-- The bound `crossingPrefactor q * exp (-crossingRate * x / (1 + log (1 + x)))` of the squared
overlap, where `q = |G|`, and `x` is the number of available links divided by `packingCost · L`. -/
def crossingLoss (q : ℕ) (x : ℝ) :=
  crossingPrefactor q * Real.exp (-(crossingRate * nearLinear x))

private theorem round_tests (q : ℕ) (x : ℝ) :
    (q : ℝ) ^ 2 * (survival ^ 2) ^ ⌊nearLinear x⌋₊ ≤ crossingLoss q x := by
  rw [crossingLoss, crossingPrefactor, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs := survival_pos
  rw [← Real.exp_log (by positivity : 0 < survival ^ 2), ← Real.exp_natCast_mul,
    Real.exp_le_exp, ← neg_neg (Real.log _), ← crossingRate]
  linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (nearLinear x)) crossingRate_pos]

private theorem test_count_le (hx : 0 ≤ x) :
    (adaptiveIndex x : ℝ) * ⌊nearLinear x⌋₊ ≤ x := by
  have h := mul_le_mul (adaptiveIndex_le hx) (Nat.floor_le (nearLinear_nonneg hx))
    (by positivity) (logScale_pos hx).le
  exact h.trans_eq (by rw [nearLinear, mul_div_cancel₀ _ (logScale_pos hx).ne'])

private theorem packed {K L l : ℕ} (hx : 0 ≤ x) (hc : (K : ℝ) * L * x ≤ l) :
    ⌊nearLinear x⌋₊ * (K * adaptiveIndex x * L) ≤ l := by
  have h := mul_le_mul_of_nonneg_left (test_count_le hx)
    (show 0 ≤ (K : ℝ) * L by positivity)
  have he : (⌊nearLinear x⌋₊ : ℝ) * ((K : ℝ) * adaptiveIndex x * L) ≤ l :=
    (le_of_eq (by ring)).trans (h.trans hc)
  exact_mod_cast he

/-- A number `B` such that a state pinned on the balls about `B L` links has squared overlap less
than `F` with every state of the band. -/
def purityBudget (q : ℕ) (s M : ℝ) (r : ℕ) (F : ℝ) :=
  packingCost s M r * adaptiveBuffer (crossingPrefactor q) crossingRate (F / 2)

variable [Nontrivial G] {u v : EuclideanSpace ℂ (TorusLink L L → G)} {F : ℝ}

/-- **Overlap of a state pinned on many balls.** Let `G` be nontrivial,
`HasDressedCode W a b J h g M`, `r ≥ testRadius (g / 4) M`, `x ≥ 0` and
`packingCost (g / 4) M r * L * x ≤ |I|`. If the unit vector `u` is pinned on the ball of radius `r`
about every link of `I`, then `|⟨u, v⟩| ^ 2 ≤ crossingLoss |G| x` for every unit vector `v ∈ W`. -/
theorem HasDressedCode.purity (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hx : 0 ≤ x)
    (hc : (packingCost (g / 4) M r : ℝ) * L * x ≤ I.card)
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (ht : ∀ o ∈ I, Pinned (fun _ ↦ G) ((linkGeometry L).ball o r) u.ofLp) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ crossingLoss (Fintype.card G) x := by
  apply le_trans _ (round_tests (Fintype.card G) x)
  exact H.pinned (n := ⌊nearLinear x⌋₊) (x := x) (u := u) (v := v) hr I
    (test_count_le hx) (packed (K := packingCost (g / 4) M r) (L := L) (l := I.card) hx hc)
    hu hv hv' ht

/-- Let `G` be nontrivial, `HasDressedCode W a b J h g M` and `r ≥ testRadius (g / 4) M`. If the
unit vector `u` is pinned on the ball of radius `r` about every link of `I`, and
`|⟨u, v⟩| ^ 2 ≥ F > 0` for some unit vector `v ∈ W`, then
`|I| < purityBudget |G| (g / 4) M r F * L`. -/
theorem HasDressedCode.few_pure (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (hF : 0 < F) (he : F ≤ ‖⟪u, v⟫_ℂ‖ ^ 2)
    (ht : ∀ o ∈ I, Pinned (fun _ ↦ G) ((linkGeometry L).ball o r) u.ofLp) :
    I.card < purityBudget (Fintype.card G) (g / 4) M r F * L := by
  let q := Fintype.card G
  let k := adaptiveBuffer (crossingPrefactor q) crossingRate (F / 2)
  by_contra! hc
  have hc' : (packingCost (g / 4) M r : ℝ) * L * k ≤ I.card := by
    rw [mul_right_comm]
    exact_mod_cast hc
  have h := he.trans (H.purity hr (Nat.cast_nonneg k) hc' hu hv hv' ht)
  have h' : crossingLoss q k ≤ F / 2 :=
    adaptiveBuffer_spec (crossingPrefactor_pos Fintype.card_pos) crossingRate_pos
      (half_pos hF) le_rfl
  exact (half_lt_self hF).not_ge (h.trans h')

end LGT.AbelianFields

end
