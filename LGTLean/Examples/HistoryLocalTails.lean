/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTwistWindow
import LGTLean.Net.StableRate

/-!
# Exponential tails of open paths and of chains of bad cells on large tori

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`).

Away from the transition one of two kinds of long connections is rare. Let `M ≤ 2 ℓ` and `ℓ ≥ 32`.

* If histories of flat density at most `1/4` are improbable, then from any given point an open
  path reaches the distance `longPath M = 4 (⌊M / 64⌋ + 1) + 4` with a probability at most
  `3 localError q M`.
* If histories of flat density at least `3/4` are improbable, then from any given cell a chain of
  bad cells (unit cells of space-time in which some required bonds are closed) reaches the
  distance `longChain M = 4 (⌊M / 64⌋ + 1)` with a probability at most `localError q M`.

Here `localError q M = (1 + 3000 q³) e^{-M / 64}` depends on the distance and not on the side
`2 ℓ` of the torus. In the proof one phase of cells is a sea whose holes are enclosed by contours
of at most `2 ℓ / 32` faces. A long connection at a given point needs a contour of at least order
`M` faces near that point.

## Main definitions

* `LGT.HistoryCells.localError`, `LGT.HistoryCells.longPath`, `LGT.HistoryCells.longChain`.

## Main results

* `LGT.HistoryCells.MeshControl.open_bound`, `LGT.HistoryCells.MeshControl.bad_bound`.
-/

open Filter Topology Finset LGT.Clusters LGT.ContourField LGT.DecisionTree

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts BadChains HomogeneousClusters

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r M : ℕ}
    [NeZero ℓ] [NeZero r] {a b x w : ℝ} {e : ℝ → ℝ}

/-- The error `(1 + 3000 q³) e^{-M / 64}` at the distance scale `M`, for a group of order `q`. -/
def localError (q M : ℕ) : ℝ :=
  (1 + 4 * (q : ℝ) ^ 3 * 750) * Real.exp (-(M : ℝ) / 64)

theorem localError_pos (q M : ℕ) : 0 < localError q M := by unfold localError; positivity

/-- The distance `4 (⌊M / 64⌋ + 1) + 4` in the estimate for open paths. -/
def longPath (M : ℕ) := 4 * (M / 64 + 1) + 4

/-- The distance `4 (⌊M / 64⌋ + 1)` in the estimate for chains of bad cells. -/
def longChain (M : ℕ) := 4 * (M / 64 + 1)

private theorem near_error (M : ℕ) :
    (1 / 24000 : ℝ) ^ (M / 64 + 1) ≤ Real.exp (-(M : ℝ) / 64) := by
  have h : (1 / 24000 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9])
  refine (pow_le_pow_left₀ (by norm_num) h _).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have h' : (M : ℝ) ≤ 64 * ((M / 64 : ℕ) + (1 : ℝ)) := by
    exact_mod_cast (by omega : M ≤ 64 * (M / 64 + 1))
  push_cast
  linarith

private theorem local_chain_le
    {A D : Data G ℓ r → Set (TorusSite 3 (2 * ℓ))}
    (h : IsTwoPhase (law G ℓ r x w) A D spoiled)
    (hd : eventWeight (law G ℓ r x w) {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (D ω)} ≤
      Real.exp (-((2 * ℓ : ℝ) ^ 2)))
    (hsize : 32 ≤ ℓ) (hM : M ≤ 2 * ℓ)
    (he : mixedBound (Fintype.card G) (2 * ℓ) (2 * ℓ / 32) ≤ Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64))
    (z : TorusSite 3 (2 * ℓ)) (P : Set (Data G ℓ r))
    (hp : ∀ ω : Data G ℓ r, jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 → ω ∈ P →
      z ∉ A ω ∧ ∃ z', Relation.ReflTransGen
        (fun u v ↦ u ∉ A ω ∧ v ∉ A ω ∧ ∃ t i j, InSquare t i j u ∧ InSquare t i j v) z z' ∧
          ∃ i, longChain M ≤ (z' i - z i).valMinAbs.natAbs) :
    4 * (Fintype.card G : ℝ) ^ 3 * eventWeight (law G ℓ r x w) P ≤
      localError (Fintype.card G) M := by
  classical
  let J := 2 * ℓ / 32
  have hJ : J ≤ ℓ := by unfold J; omega
  have hL : (2 * ℓ : ℝ) ≤ 4000 * (J : ℝ) ^ 2 := by
    have hu : 2 * ℓ ≤ 64 * J := by unfold J; omega
    exact_mod_cast hu.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) J] :
      64 * J ≤ 4000 * J ^ 2)
  have hs := not_sea_le_window h (by unfold J; omega : 1 ≤ J) hJ hL (ε := 0) (by simpa using hd)
  rw [zero_add] at hs
  have hn := h.near_le spoiled_bounds.1 spoiled_bounds.2.1 z (M / 64 + 1)
  rw [spoiled_bounds.2.2] at hn
  have hprob := (eventWeight_union_le h.nonneg _ _).trans (add_le_add hs hn)
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hprob) (by positivity)) ?_
  · refine sum_le_sum fun ω _ ↦ ?_
    by_cases hz : law G ℓ r x w ω = 0
    · simp [Set.indicator_apply, hz]
    have hj : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 := fun h ↦ hz (by rw [law, h, zero_div])
    by_cases hm : ω ∈ P
    · rw [Set.indicator_of_mem hm]
      refine (Set.indicator_of_mem ?_ _).symm.le
      by_cases hy : IsSea J (A ω)
      · obtain ⟨γ, hγ, hm, ha⟩ := hy.exists_contour_of_square_chain (Nat.mul_le_mul_left 2 hJ)
          (m := M / 64 + 1) (hp ω hj hm)
        exact .inr ⟨γ, connected_of_mem_contours hγ, subset_boundary hγ, hm, ha⟩
      exact .inl hy
    rw [Set.indicator_of_notMem hm]
    exact Set.indicator_nonneg (fun ω _ ↦ h.nonneg ω) ω
  · rw [mul_add, localError, add_mul, one_mul, mul_assoc _ 750]
    refine add_le_add (he.trans (Real.exp_le_exp.mpr ?_))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (near_error M) (by norm_num))
        (by positivity))
    gcongr

open scoped Classical in
/-- Let `r` satisfy the comparison `MeshControl`, `ℓ ≥ 32`, `M ≤ 2 ℓ` and
`mixedBound q (2 ℓ) (2 ℓ / 32) ≤ e^{-2 ℓ / 64}`. If the histories of flat density at most `1/4` have
at most the fraction `e^{-(2 ℓ)²}` of the weight, then an open path from a given point reaches the
distance `longPath M` with a probability at most `3 localError q M`. -/
theorem MeshControl.open_bound (hm : MeshControl G ℓ r a b) (ha : 0 < a) (hb : 0 < b)
    (hsize : 32 ≤ ℓ) (hM : M ≤ 2 * ℓ)
    (he : mixedBound (Fintype.card G) (2 * ℓ) (2 * ℓ / 32) ≤ Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64))
    (ht : let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
          let w := meshCoupling r b
          ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then tilted x w g else 0) ≤
            Real.exp (-((2 * ℓ : ℝ) ^ 2)) * ∑ g : Site ℓ r → G, tilted x w g) :
    TorusOpenBound (Dual G) (2 * ℓ) r (Fintype.card G) a b (longPath M)
      (3 * localError (Fintype.card G) M) := by
  classical
  intro y
  let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
  let w := Real.exp ((r : ℝ)⁻¹ * meshCoupling r b / 4)
  have hr := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos r)
  have hx : 0 < x := by unfold x; positivity
  have hw := meshWeight_one_le r hb
  have hd := wild_le hx ht hw
  have hq : (0 : ℝ) < 4 * (Fintype.card G : ℝ) ^ 3 := by positivity
  have hchain (z) : eventWeight (law G ℓ r x w) (chained calmSet (longChain M) z) ≤
      localError (Fintype.card G) M / (4 * (Fintype.card G : ℝ) ^ 3) := by
    rw [le_div_iff₀ hq, mul_comm]
    refine local_chain_le hm.1 hd hsize hM he z _ ?_
    rintro ω _ ⟨hz, z', hc, hi⟩
    refine ⟨hz, z', Relation.ReflTransGen.mono ?_ _ _ hc, hi⟩
    rintro u v ⟨hu, hv, i, h | h⟩
    · exact ⟨hu, hv, u, i, i, .inl rfl, .inr (.inl h)⟩
    · exact ⟨hu, hv, v, i, i, .inr (.inl h), .inl rfl⟩
  have hh := historyProb_le hx.le hw (NeZero.pos r) (n := longPath M)
    (m := longChain M) (by unfold longPath longChain; omega)
    (Nat.mul_le_mul_right _ (by unfold longPath longChain; omega)) hchain y
  refine (hm.2 (fun O ↦ if Reach ends O (far (dist r) y (longPath M)) y then 1 else 0)
    (fun _ ↦ by split <;> norm_num)).trans ((mul_le_mul_of_nonneg_left hh hq.le).trans_eq ?_)
  rw [mul_left_comm, mul_div_cancel₀ _ hq.ne']

open scoped Classical in
/-- Let `r` satisfy the comparison `MeshControl`, `ℓ ≥ 32`, `M ≤ 2 ℓ` and
`mixedBound q (2 ℓ) (2 ℓ / 32) ≤ e^{-2 ℓ / 64}`. If the histories of flat density at least `3/4`
have at most the fraction `e^{-(2 ℓ)²}` of the weight, then a chain of bad cells from a given cell
reaches the distance `longChain M` with a probability at most `localError q M`. -/
theorem MeshControl.bad_bound (hm : MeshControl G ℓ r a b) (ha : 0 < a) (hb : 0 < b)
    (hsize : 32 ≤ ℓ) (hM : M ≤ 2 * ℓ)
    (he : mixedBound (Fintype.card G) (2 * ℓ) (2 * ℓ / 32) ≤ Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64))
    (ht : let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
          let w := meshCoupling r b
          ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then tilted x w g else 0) ≤
            Real.exp (-((2 * ℓ : ℝ) ^ 2)) * ∑ g : Site ℓ r → G, tilted x w g) :
    TorusBadBound (Dual G) (odds (Fintype.card G) a b r : TBond ℓ r → ℝ)
      (longChain M) (localError (Fintype.card G) M) := by
  classical
  intro y
  have hr := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos r)
  have hx : 0 < (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  have hd := calm_le hx ht (meshWeight_one_le _ hb)
  let P := fun O : Finset (TBond ℓ r) ↦ FarBad (IsBadCell r) CellAdj cellDist y (longChain M) O
  refine (hm.2 (fun O ↦ if P O then 1 else 0) (fun _ ↦ by split <;> norm_num)).trans ?_
  rw [historyMean_event]
  exact local_chain_le hm.1.symm hd hsize hM he (toCube y) _ fun _ hj hz ↦
    chain_of_farBad hj (by unfold longChain; omega) hz

end LGT.HistoryCells

end
