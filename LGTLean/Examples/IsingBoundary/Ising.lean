/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Poincare
import LGTLean.Examples.IsingBoundary.Switching

/-!
# Poincaré comparison for the terminal spin correlations of an Ising graph

The extra source b is fixed and need not be supported on the terminals.
There is no restriction on the number of other vertices. Zero couplings are allowed.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]
local notation "𝕊" => V → ZMod 2

variable {src dst : E → V} {P : Finset V} {t : E → ℝ} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem Supported.translate {a : 𝕊} (ha : Supported P a) (u : 𝕊) :
    Supported P (u + a) ↔ Supported P u := by
  refine ⟨fun h₁ ↦ ?_, fun h₁ ↦ h₁.add ha⟩
  simpa only [cancel_pair] using h₁.add ha

open Classical in
/-- The moment of the spin product with sources u+b. It is zeroed
outside P, where the boundary comparison does not call for any data. -/
def terminalMoment (src dst : E → V) (t : E → ℝ) (P : Finset V) (b u : 𝕊) : ℝ :=
  if Supported P u then loopSum src dst t (u + b) / loopSum src dst t 0 else 0

open Classical in
private def switchedWeight (src dst : E → V) (t : E → ℝ) (P : Finset V)
    (b : 𝕊) (D : Finset E) (u : 𝕊) : ℝ :=
  if Supported P (bdry src dst D) ∧ Supported P u then
    pairWeight src dst t D (u + b) / (loopSum src dst t 0) ^ 2
  else 0

omit [DecidableEq E] in
theorem terminalMoment_nonneg (ht : ∀ e, 0 ≤ t e) (b u : 𝕊) :
    0 ≤ terminalMoment src dst t P b u := by
  classical
  unfold terminalMoment
  split_ifs
  · exact div_nonneg (loopSum_nonneg ht _) (loopSum_zero_pos ht).le
  exact le_rfl

omit [DecidableEq E] in
theorem terminalMoment_support {a b u : 𝕊}
    (hne : terminalMoment src dst t P b u * terminalMoment src dst t P b (u + a) ≠ 0) :
    Supported P a := by
  have hu : Supported P u := by
    by_contra hn
    simp [terminalMoment, hn] at hne
  have hv : Supported P (u + a) := by
    by_contra hn
    simp [terminalMoment, hn] at hne
  exact (hu.translate a).mp (add_comm u a ▸ hv)

private theorem switchedWeight_total (b a u : 𝕊) :
    (∑ D ∈ layer src dst a, switchedWeight src dst t P b D u) =
      terminalMoment src dst t P b u * terminalMoment src dst t P b (u + a) := by
  by_cases ha : Supported P a
  · by_cases hu : Supported P u
    · have he (D : Finset E) (hd : D ∈ layer src dst a) :
          switchedWeight src dst t P b D u =
            pairWeight src dst t D (u + b) / (loopSum src dst t 0) ^ 2 := by
        simp [switchedWeight, (mem_filter.mp hd).2, ha, hu]
      rw [sum_congr rfl he, ← sum_div, layer, sum_pairWeight]
      simp only [terminalMoment, hu, hu.add ha, ↓reduceIte]
      rw [div_mul_div_comm, sq, add_right_comm u b a]
    simp [terminalMoment, switchedWeight, hu]
  rw [not_not.mp (mt terminalMoment_support ha)]
  exact sum_eq_zero fun D hd ↦ by simp [switchedWeight, (mem_filter.mp hd).2, ha]

private theorem ising_histories (ht : ∀ e, 0 ≤ t e) (b : 𝕊) :
    Histories src dst P (switchedWeight src dst t P b) (terminalMoment src dst t P b) := by
  classical
  refine ⟨?_, terminalMoment_nonneg ht b, fun _ _ ↦ terminalMoment_support,
    switchedWeight_total b, ?_⟩
  · intro D u
    unfold switchedWeight
    split_ifs
    · exact div_nonneg (pairWeight_nonneg ht _ _) (sq_nonneg _)
    exact le_rfl
  · intro D a ha haP u
    simp only [switchedWeight, haP.translate, add_right_comm u a b, ha.invariant]

omit [DecidableEq E] in
theorem terminal_weighted (ht : ∀ e, 0 ≤ t e) (P : Finset V) (b : 𝕊) (f : 𝕊 → X) :
    spread (terminalMoment src dst t P b) f ≤
      4 * weightedPairs P (terminalMoment src dst t P b) f := by
  classical
  exact (ising_histories ht b).weighted f

omit [DecidableEq E] in
/-- **The endpoint estimate.** The sum
uses the smaller of the two weights for each ordered pair move. -/
theorem terminal_poincare (ht : ∀ e, 0 ≤ t e) (P : Finset V) (b : 𝕊) (f : 𝕊 → X) :
    spread (terminalMoment src dst t P b) f ≤
      12 * (#P : ℝ) * mass (terminalMoment src dst t P b) *
        pairEnergy P (terminalMoment src dst t P b) f := by
  classical
  exact (ising_histories ht b).poincare f

end LGT.Ising.Boundary
