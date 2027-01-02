/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DressedCrossing

/-!
# Near-exponential suppression from many locally pure blocks

If the state factors across the boundary of each of a positive density
of fixed-radius balls, its squared overlap with any state of the band is
at most a constant times exp(-c L / (1 + log(1+L))). At any fixed positive
overlap only O(L) such centres are possible.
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

/-- Decay rate in the number of selected tests. -/
def crossingRate : ℝ := -Real.log (survival ^ 2)

theorem crossingRate_pos : 0 < crossingRate := by
  have h := survival_pos
  exact neg_pos.2 (Real.log_neg (by positivity) (by nlinarith [survival_lt_one]))

/-- Rounding the test count down loses at most one factor. -/
def crossingPrefactor (q : ℕ) := (q : ℝ) ^ 2 * Real.exp crossingRate

theorem crossingPrefactor_pos {q : ℕ} (hq : 0 < q) : 0 < crossingPrefactor q := by
  unfold crossingPrefactor
  positivity

/-- Bound on squared fidelity at x units of available area divided by the side length.
One unit costs `packingCost` times the side length in candidate centres. -/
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

/-- Number of side lengths of candidate centres which already forces
overlap strictly below F. The radius used in the test is independent of F. -/
def purityBudget (q : ℕ) (s M : ℝ) (r : ℕ) (F : ℝ) :=
  packingCost s M r * adaptiveBuffer (crossingPrefactor q) crossingRate (F / 2)

variable [Nontrivial G] {u v : EuclideanSpace ℂ (TorusLink L L → G)} {F : ℝ}

/-- **Purity versus overlap for an arbitrary mask of centres.** The input
may have arbitrary correlations on the remaining sites. -/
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

/-- At fixed squared fidelity only linearly many centres may be locally pure. -/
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
