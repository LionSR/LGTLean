/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryWindow
import LGTLean.Examples.CriticalTwists

/-!
# Twisted traces at a distance `O(1/L)` from the transition

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`).

The quotient `twistedTrace / spinTrace` is the limit `r → ∞` of the probability that `O` admits a
spin configuration, constant on the bonds of `O` up to the twists. For a nontrivial twist this
forces a long chain of bad cells, that is, of unit cells of space-time in which some required
bonds are closed. If it fails, `O` has a long open path. The space-time cells fall into two
phases, calm cells (flat plaquettes) and wild ones, with a small probability to belong to neither.
A set of cells is a sea with cutoff `K` if its complement is enclosed by contours with at most `K`
faces (`IsSea`). A calm sea excludes long open paths, and a wild sea excludes long chains of bad
cells.

Let `e(b)` be the energy per plaquette (`IsBulkEnergy`). Below an interval of slope at least `3/4`
of `e` the calm cells are improbable, and so the quotient is small. Above an interval of slope at
most `1/4` it is close to `1`. Both errors are `mixedBound q (2 ℓ) K`, and the lengths of the
intervals may be of order `1 / ℓ`. The coupling is assumed to satisfy `MeshControl G ℓ r a b` for
all large `r`: the two phases have the properties `IsTwoPhase`, and the mean of any nonnegative
function of `O` is at most `4 q³` times its mean in the representation by histories.

## Main results

* `LGT.HistoryCells.ratio_limit`: the quotient as a limit of probabilities.
* `LGT.HistoryCells.IsBulkEnergy.twist_le`: the quotient is small below the transition.
* `LGT.HistoryCells.IsBulkEnergy.one_sub_twist_le`: it is close to `1` above.
-/

open Filter Topology Finset LGT.Clusters LGT.ContourField LGT.DecisionTree

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts BadChains HomogeneousClusters

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r K : ℕ}
    [NeZero ℓ] [NeZero r] {a b c B : ℝ} {e : ℝ → ℝ}

open scoped Classical in
/-- Let `A ω`, `D ω` be the two phases of a random configuration `ω` (`IsTwoPhase`), `1 ≤ K ≤ ℓ` and
`2 ℓ ≤ 4000 K²`. If `D` contains at least three quarters of the cells with a probability at most
`ε + e^{-(2 ℓ)²}`, then `A` fails to be a sea with cutoff `K` with a probability at most `ε` plus
the stated error, which is the one in `mixedBound`. -/
theorem not_sea_le_window {x w ε : ℝ}
    {A D : Data G ℓ r → Set (TorusSite 3 (2 * ℓ))}
    (h : IsTwoPhase (law G ℓ r x w) A D spoiled) (h1 : 1 ≤ K) (hK : K ≤ ℓ)
    (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (hd : eventWeight (law G ℓ r x w) {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (D ω)} ≤
      ε + Real.exp (-((2 * ℓ : ℝ) ^ 2))) :
    eventWeight (law G ℓ r x w) {ω | ¬ IsSea K (A ω)} ≤
      ε + ((1 / 4) ^ (2 * ℓ) ^ 3 + 2 * (6 * ((2 * ℓ : ℕ) : ℝ) ^ 3 *
        (13122 * spoiled) ^ (K + 1) + Real.exp (-(((2 * ℓ : ℕ) : ℝ) ^ 3 / (4000 * K ^ 2))))) := by
  classical
  have H := h.not_sea_le_sq spoiled_bounds.1 spoiled_bounds.2.1 h1 (Nat.mul_le_mul_left 2 hK)
  have he : Real.exp (-((2 * ℓ : ℝ) ^ 2)) ≤
      Real.exp (-(((2 * ℓ : ℕ) : ℝ) ^ 3 / (4000 * K ^ 2))) := by
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr h1
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg (2 * (ℓ : ℝ)))]
  have hv := spoiled_bounds.1
  refine H.trans ?_
  linarith only [hd, he, (show 0 ≤ 6 * ((2 * ℓ : ℕ) : ℝ) ^ 3 *
      (13122 * spoiled) ^ (K + 1) by positivity)]

open scoped Classical in
private theorem historyMean_le_sea {x w ε : ℝ}
    {A D : Data G ℓ r → Set (TorusSite 3 (2 * ℓ))}
    (h : IsTwoPhase (law G ℓ r x w) A D spoiled) (h1 : 1 ≤ K) (hK : K ≤ ℓ)
    (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (hd : eventWeight (law G ℓ r x w) {ω | 3 * (2 * ℓ) ^ 3 ≤ 4 * Set.ncard (D ω)} ≤
      ε + Real.exp (-((2 * ℓ : ℝ) ^ 2)))
    (P : Finset (TBond ℓ r) → Prop)
    (hp : ∀ ω : Data G ℓ r, jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 →
      P (openBonds ω.2.1 ω.2.2) → ¬ IsSea K (A ω)) :
    historyMean G ℓ r x w (fun O ↦ if P O then 1 else 0) ≤
      ε + ((1 / 4) ^ (2 * ℓ) ^ 3 + 2 * (6 * ((2 * ℓ : ℕ) : ℝ) ^ 3 *
        (13122 * spoiled) ^ (K + 1) + Real.exp (-(((2 * ℓ : ℕ) : ℝ) ^ 3 / (4000 * K ^ 2))))) := by
  classical
  refine le_trans ?_ (not_sea_le_window h h1 hK hL hd)
  rw [historyMean_event]
  refine sum_le_sum fun ω _ ↦ ?_
  by_cases hz : law G ℓ r x w ω = 0
  · simp [Set.indicator_apply, hz]
  have hj : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 := fun h ↦ hz (by rw [law, h, zero_div])
  by_cases hm : P (openBonds ω.2.1 ω.2.2)
  · rw [Set.indicator_of_mem (show ω ∈ {ω | P (openBonds ω.2.1 ω.2.2)} from hm),
      Set.indicator_of_mem (hp ω hj hm)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | P (openBonds ω.2.1 ω.2.2)} from hm)]
    exact Set.indicator_nonneg (fun ω _ ↦ h.nonneg ω) ω

/-- For `b > 0` the weight `exp (meshCoupling r b / (4 r))` of a flat plaquette in one time step is
at least `1`. -/
theorem meshWeight_one_le (r : ℕ) [NeZero r] (hb : 0 < b) :
    1 ≤ Real.exp ((r : ℝ)⁻¹ * meshCoupling r b / 4) := by
  have hl : 0 ≤ Real.log (1 + b / r) := Real.log_nonneg (by simp [div_nonneg hb.le])
  rw [Real.one_le_exp_iff]
  unfold meshCoupling
  positivity

omit [DecidableEq G] in
private theorem prob_compl (ha : 0 < a) (hb : 0 < b) (P : Finset (TBond ℓ r) → Prop) :
    SpaceTime.prob (Dual G) (Fintype.card G) a b r (fun O ↦ ¬ P O) =
      1 - SpaceTime.prob (Dual G) (Fintype.card G) a b r P := by
  classical
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  unfold SpaceTime.prob
  convert mean_not (clusterWeight_pos (G := Dual G) (S := ends)
    (odds_pos (by positivity : 0 < (Fintype.card G : ℝ)) ha hb hr) ∅) P using 2
  funext O
  by_cases h : P O <;> simp [h]

/-- For `b > 0`, `twistedTrace (2 ℓ) γ k a b / spinTrace G (2 ℓ) a b` is the limit, as the number
`r` of time steps per unit tends to infinity, of the probability that the set of open bonds admits a
spin configuration with the twists `γ` and `k`. The first coupling is called `ha` here. -/
theorem ratio_limit {γ : Fin 2 → Dual G} {k : Dual G} (ha : ℝ) (hb : 0 < b) :
    Tendsto (fun r : ℕ ↦ if h : r = 0 then 0 else
        let _ : NeZero r := ⟨h⟩
        SpaceTime.prob (M := 2 * ℓ) (T := 2 * ℓ * r) (Dual G) (Fintype.card G) ha b r
          (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty)) atTop
      (𝓝 (twistedTrace (2 * ℓ) γ k ha b / spinTrace G (2 * ℓ) ha b)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := tendsto_prob_twist (M := 2 * ℓ) γ k hb ha
  rw [card_dual] at h
  exact h.congr fun m ↦ by simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.cast_add, Nat.cast_one]

open scoped Classical in
private theorem MeshControl.prob_le (hm : MeshControl G ℓ r a b)
    (P : Finset (TBond ℓ r) → Prop) {C : ℝ}
    (h : historyMean G ℓ r ((r : ℝ)⁻¹ * (a / Fintype.card G))
      (Real.exp ((r : ℝ)⁻¹ * meshCoupling r b / 4)) (fun O ↦ if P O then 1 else 0) ≤ C) :
    SpaceTime.prob (Dual G) (Fintype.card G) a b r P ≤ 4 * (Fintype.card G : ℝ) ^ 3 * C :=
  (hm.2 (fun O ↦ if P O then 1 else 0) (fun O ↦ by split <;> norm_num)).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

open scoped Classical in
/-- Let `r` satisfy the comparison `MeshControl`, let the twist be nontrivial, `1 ≤ K`,
`4 (K + 1) ≤ ℓ` and `2 ℓ ≤ 4000 K²`. If the histories of flat density at least `3/4` have at most
the fraction `ε + e^{-(2 ℓ)²}` of the weight, then the open bonds allow a spin configuration with
this twist with a probability at most `4 q³ ε + mixedBound q (2 ℓ) K`. -/
theorem MeshControl.compatible_le (hm : MeshControl G ℓ r a b) (ha : 0 < a) (hb : 0 < b)
    (h1 : 1 ≤ K) (hK : 4 * (K + 1) ≤ ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    {γ : Fin 2 → Dual G} {k : Dual G} (h : γ ≠ 1 ∨ k ≠ 1) {ε : ℝ}
    (ht : let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
          let w := meshCoupling r b
          ∑ g : Site ℓ r → G, (if 3 / 4 ≤ flatDensity g then tilted x w g else 0) ≤
            (ε + Real.exp (-((2 * ℓ : ℝ) ^ 2))) * ∑ g : Site ℓ r → G, tilted x w g) :
    SpaceTime.prob (M := 2 * ℓ) (T := 2 * ℓ * r) (Dual G) (Fintype.card G) a b r
      (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty) ≤
      4 * (Fintype.card G : ℝ) ^ 3 * ε + mixedBound (Fintype.card G) (2 * ℓ) K := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : 0 < (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  have hd := calm_le hx ht (meshWeight_one_le _ hb)
  let P := fun O : Finset (TBond ℓ r) ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
  have H := historyMean_le_sea hm.1.symm h1 (by omega) hL hd P fun _ hj hP ↦
    not_wild_sea_of_long (K := K) (by omega)
      (exists_farBad_of_slitSpins (m := 4 * (K + 1)) h (by omega) hP) hj
  exact (hm.prob_le P H).trans_eq (mul_add _ _ _)

open scoped Classical in
/-- Let `r` satisfy the comparison `MeshControl`, `1 ≤ K`, `2 (4 (K + 1) + 4) < 2 ℓ` and
`2 ℓ ≤ 4000 K²`. If the histories of flat density at most `1/4` have at most the fraction
`ε + e^{-(2 ℓ)²}` of the weight, then, for any twist, the open bonds allow no spin configuration
with this twist with a probability at most `4 q³ ε + mixedBound q (2 ℓ) K`. -/
theorem MeshControl.incompatible_le (hm : MeshControl G ℓ r a b) (ha : 0 < a) (hb : 0 < b)
    (h1 : 1 ≤ K) (hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (γ : Fin 2 → Dual G) (k : Dual G) {ε : ℝ}
    (ht : let x := (r : ℝ)⁻¹ * (a / Fintype.card G)
          let w := meshCoupling r b
          ∑ g : Site ℓ r → G, (if flatDensity g ≤ 1 / 4 then tilted x w g else 0) ≤
            (ε + Real.exp (-((2 * ℓ : ℝ) ^ 2))) * ∑ g : Site ℓ r → G, tilted x w g) :
    1 - SpaceTime.prob (M := 2 * ℓ) (T := 2 * ℓ * r) (Dual G) (Fintype.card G) a b r
      (fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty) ≤
      4 * (Fintype.card G : ℝ) ^ 3 * ε + mixedBound (Fintype.card G) (2 * ℓ) K := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : 0 < (r : ℝ)⁻¹ * (a / Fintype.card G) := by positivity
  have hd := wild_le hx ht (meshWeight_one_le _ hb)
  let P := fun O : Finset (TBond ℓ r) ↦ ¬ (slitSpins γ (fun _ ↦ k) O).Nonempty
  have H := historyMean_le_sea hm.1 h1 (by omega) hL hd P fun ω _ hP ↦ by
    apply not_calm_sea_of_long (by omega : K ≤ ℓ)
    by_contra! hshort
    exact hP (slitSpins_nonempty_of_short _ _ hn hshort)
  rw [← prob_compl ha hb]
  exact (hm.prob_le P H).trans_eq (mul_add _ _ _)

open scoped Classical in
/-- **Nontrivial twists are suppressed below the transition.** Let `b < c` in `[0, B]` with
`e c - e b ≥ (3/4) (c - b)` and `32 (B + log q + 1) ≤ (c - b) 2 ℓ`, and let
`b - (c - b) / 2 < u < b`, `u > 0`, be a coupling at which `MeshControl` holds for all large `r`.
For `1 ≤ K`, `4 (K + 1) ≤ ℓ`, `2 ℓ ≤ 4000 K²` and a nontrivial twist, the twisted trace at `u` is at
most `mixedBound q (2 ℓ) K` times the untwisted one. -/
theorem IsBulkEnergy.twist_le (he : IsBulkEnergy G a e) (ha : 0 < a)
    (hb : b ∈ Set.Icc 0 B) (hc : c ∈ Set.Icc 0 B) (hbc : b < c)
    (hs : 3 / 4 * (c - b) ≤ e c - e b)
    (hd : 32 * (B + Real.log (Fintype.card G) + 1) ≤ (c - b) * (2 * ℓ))
    {u : ℝ} (hu : 0 < u) (hu' : u ∈ Set.Ioo (b - (c - b) / 2) b)
    (hm : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a u)
    (h1 : 1 ≤ K) (hK : 4 * (K + 1) ≤ ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    {γ : Fin 2 → Dual G} {k : Dual G} (h : γ ≠ 1 ∨ k ≠ 1) :
    twistedTrace (2 * ℓ) γ k a u / spinTrace G (2 * ℓ) a u ≤
      mixedBound (Fintype.card G) (2 * ℓ) K := by
  refine le_of_tendsto (ratio_limit (ℓ := ℓ) (γ := γ) (k := k) a hu) ?_
  have hmesh := (tendsto_meshCoupling u).eventually (isOpen_Ioo.mem_nhds hu')
  have hall := hm.and ((he.high_le ha hb hc hbc hs hd).and hmesh)
  filter_upwards [hall, eventually_gt_atTop 0] with r hx hr
  have : NeZero r := ⟨hr.ne'⟩
  simp only [dite_eq_right hr.ne']
  obtain ⟨hm, ht, hu'⟩ := hx
  have hm := @hm this
  have ht' := ht _ hu'.2.le hu'.1.le
  simpa only [mul_zero, zero_add] using hm.compatible_le ha hu h1 hK hL h (ε := 0)
    (by simpa only [zero_add] using ht')

open scoped Classical in
/-- **All twists agree above the transition.** Let `c < b` in `[0, B]` with
`e b - e c ≤ (b - c) / 4` and `32 (B + log q + 1) ≤ (b - c) 2 ℓ`, and let `b < u < 2 b - c`,
`u > 0`, be a coupling at which `MeshControl` holds for all large `r`. For `1 ≤ K`,
`2 (4 (K + 1) + 4) < 2 ℓ` and `2 ℓ ≤ 4000 K²`, the quotient of any twisted trace at `u` by the
untwisted one is at least `1 - mixedBound q (2 ℓ) K`. -/
theorem IsBulkEnergy.one_sub_twist_le (he : IsBulkEnergy G a e) (ha : 0 < a)
    (hb : b ∈ Set.Icc 0 B) (hc : c ∈ Set.Icc 0 B) (hcb : c < b)
    (hs : e b - e c ≤ 1 / 4 * (b - c))
    (hd : 32 * (B + Real.log (Fintype.card G) + 1) ≤ (b - c) * (2 * ℓ))
    {u : ℝ} (hu : 0 < u) (hu' : u ∈ Set.Ioo b (b + (b - c)))
    (hm : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], MeshControl G ℓ r a u)
    (h1 : 1 ≤ K) (hn : 2 * (4 * (K + 1) + 4) < 2 * ℓ) (hL : (2 * ℓ : ℝ) ≤ 4000 * (K : ℝ) ^ 2)
    (γ : Fin 2 → Dual G) (k : Dual G) :
    1 - twistedTrace (2 * ℓ) γ k a u / spinTrace G (2 * ℓ) a u ≤
      mixedBound (Fintype.card G) (2 * ℓ) K := by
  refine le_of_tendsto ((ratio_limit (ℓ := ℓ) (γ := γ) (k := k) a hu).const_sub 1) ?_
  have hmesh := (tendsto_meshCoupling u).eventually (isOpen_Ioo.mem_nhds hu')
  have hall := hm.and ((he.low_le ha hb hc hcb hs hd).and hmesh)
  filter_upwards [hall, eventually_gt_atTop 0] with r hx hr
  have : NeZero r := ⟨hr.ne'⟩
  simp only [dite_eq_right hr.ne']
  obtain ⟨hm, ht, hu'⟩ := hx
  have hm := @hm this
  have ht' := ht _ hu'.1.le hu'.2.le
  simpa only [mul_zero, zero_add] using hm.incompatible_le ha hu h1 hn hL γ k (ε := 0)
    (by simpa only [zero_add] using ht')

end LGT.HistoryCells

end
