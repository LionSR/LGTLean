/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseWired

/-!
# Local means in the two phases of a Potts model on a torus

Consider the random cluster model of a two-dimensional quantum Potts model with colours in a finite
abelian group `K`, on the space-time torus with `M × M` sites and `M r` time steps (`r` steps in a
unit of time). The configurations are the sets `O` of open bonds. A cell is a site together with one
unit of time, that is, `r` time steps; its first vertex is the site at the first of these steps.
Given a nontrivial twist `(γ, k)`, where `γ` are two spatial twists and `k` a temporal twist, call
`O` compatible if spins that are constant along open bonds exist with these twisted boundary
conditions, that is, if `LGT.SpaceTime.slitSpins` is nonempty for this twist and `O`.

Let `f` be an increasing function, `0 ≤ f ≤ 1`, of the bonds in the cells within distance `ℓ` of a
cell `x`, where `ℓ + 3 < R`. This file compares the joint means `E[f; compatible]` and
`E[f; not compatible]` with the mean of `f` in a box of radius `R + n` around `x` with free,
respectively wired, boundary conditions, times the probability of the event. The error is the
probability `ε` of the mixed event: some open cluster reaches the distance `n`, and some chain of
bad cells (`IsBadCell`: some bond in time of the cell is closed, or for some neighbouring site in
space all bonds to it in the cell are closed) reaches the distance `m`. No lower bound of the
probability of either event is needed.

## Main definitions

* `LGT.SpaceTime.radialBox`: the bonds that meet the open ball of radius `R` around a cell.
* `LGT.SpaceTime.PhaseBounds`: the four inequalities with the error `ε`.

## Main results

* `LGT.SpaceTime.phaseBounds_of_mixed`: they hold if the mixed event has probability at most `ε`.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.SpaceTime

open RandomCluster

variable {M r : ℕ} [NeZero M] [NeZero r]

local notation "E" => Bond 2 M (M * r)
local notation "Y" => Vertex 2 M M
local notation "V" => Vertex 2 M (M * r)

/-- The vertex of the space-time torus at the site of the cell `x` and at the first time step of its
slab. -/
def slabOrigin (r : ℕ) [NeZero r] (x : Y) : Vertex 2 M (M * r) := (x.1, slabTime r x.2 0)

open scoped Classical in
/-- The bonds with an end at distance less than `R` from the first vertex of the cell `x`. In the
distance `r` time steps have length one. -/
def radialBox (r : ℕ) [NeZero r] (x : Y) (R : ℕ) : Finset (Bond 2 M (M * r)) :=
  univ.filter fun e ↦ ∃ v ∈ ends e, dist r (slabOrigin r x) v < R

theorem mem_radialBox {x : Y} {R : ℕ} {e : E} : e ∈ radialBox r x R ↔
    ∃ v ∈ ends e, dist r (slabOrigin r x) v < R := by simp [radialBox]

/-- An end of a bond outside the box of radius `R` has distance at least `R` from its centre. -/
theorem outside_radialBox {x : Y} {R : ℕ} {v : V} (hv : v ∈ outerEnds (radialBox r x R)) :
    (R : ℝ) ≤ dist r (slabOrigin r x) v := by
  obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
  exact le_of_not_gt fun h ↦ mem_compl.mp he (mem_radialBox.mpr ⟨v, hv, h⟩)

/-- Two ends of bonds of the box of radius `R` have distance at most `2 (R + 1)`. -/
theorem diameter_radialBox (x : Y) (R : ℕ) : HasDiameterLE (radialBox r x R) (2 * (R + 1)) := by
  have hr : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (NeZero.pos r)
  have h (e) (he : e ∈ radialBox r x R) (u) (hu : u ∈ ends e) :
      dist r (slabOrigin r x) u ≤ R + 1 := by
    obtain ⟨v, hv, hv'⟩ := mem_radialBox.mp he
    exact (dist_triangle (zero_lt_one.trans_le hr) _ v _).trans
      (add_le_add hv'.le (dist_ends_le hr e v hv u hu))
  intro i hi u hu j hj v hv
  refine (dist_triangle (zero_lt_one.trans_le hr) _ (slabOrigin r x) _).trans ?_
  rw [dist_comm r u]
  push_cast
  rw [two_mul]
  exact add_le_add (h i hi u hu) (h j hj v hv)

/-- The ends of the bonds of the cells within distance `ℓ` of `x` have distance at most `ℓ + 3` from
the first vertex of `x`. -/
theorem dist_of_mem_cellBox {x : Y} {ℓ : ℕ} {e : E} (he : e ∈ cellBox r x ℓ)
    {v : V} (hv : v ∈ ends e) : dist r (slabOrigin r x) v ≤ (ℓ : ℝ) + 3 := by
  obtain ⟨z, hz, hez⟩ := mem_biUnion.mp he
  obtain ⟨j, hj, hj', hs⟩ := mem_cellBlock.mp hez
  let w : V := (z.1, slabTime r z.2 j)
  have hw : w ∈ ends e := by
    rw [mem_ends]
    rcases hs with h | ⟨i, hi, h⟩
    · exact .inl (Prod.ext h.symm hj'.symm)
    · right
      rw [hi]
      exact Prod.ext (by simp [w, step, h]) (by simp [w, step, hj'])
  have h1 : dist r (slabOrigin r x) w < ℓ + 2 :=
    dist_lt_of_mem_column (mem_filter.mp hz).2 (NeZero.pos r) ⟨j, hj.le, rfl⟩
  have hr : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (NeZero.pos r)
  exact (dist_triangle (zero_lt_one.trans_le hr) _ w _).trans
    (by linarith only [h1, dist_ends_le hr e w hw v hv])


/-- For all nontrivial twists `(γ, k)`, cells `x`, distances `ℓ` with `ℓ + 3 < R`, and increasing
functions `0 ≤ f ≤ 1` of the bonds of the cells within distance `ℓ` of `x`: the mean of `f` in the
box of radius `R + n` with free boundary conditions, times the probability that the open bonds admit
the twist, differs by at most `ε` from the joint mean of `f` and this event. The same holds for
wired boundary conditions and the complementary event. -/
def PhaseBounds (K : Type*) [CommGroup K] [Fintype K] (M r : ℕ) [NeZero M] [NeZero r]
    (q a b : ℝ) (R n : ℕ) (ε : ℝ) : Prop :=
  ∀ (γ : Fin 2 → K) (k : K), (γ ≠ 1 ∨ k ≠ 1) → ∀ (x : Vertex 2 M M) (ℓ : ℕ), ℓ + 3 < R →
  ∀ f : Finset (Bond 2 M (M * r)) → ℝ, Monotone f → (∀ O, f O = f (O ∩ cellBox r x ℓ)) →
  (∀ O, 0 ≤ f O) → (∀ O, f O ≤ 1) →
    let P := fun O : Finset (Bond 2 M (M * r)) ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
    let A := fun O ↦ ¬ P O
    let μ : Finset (Bond 2 M (M * r)) → ℝ := clusterWeight K ends (odds q a b r) ∅
    let F := fun R ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K ∅)
      (odds q a b r) (radialBox r x R) f
    let W := fun R ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K (outerEnds (radialBox r x R)))
      (odds q a b r) (radialBox r x R) f
    (F (R + n) * prob K q a b r P ≤ restrictedMean μ P f + ε ∧
      restrictedMean μ P f ≤ F (R + n) * prob K q a b r P + ε) ∧
    (W (R + n) * prob K q a b r A ≤ restrictedMean μ A f + ε ∧
      restrictedMean μ A f ≤ W (R + n) * prob K q a b r A + ε)

/-- **Comparison of both phases with boxes.** Let `a, b, q > 0`, `m ≤ n` and
`2 (2 n + 2 (R + n + 1)) < M`. If the event that an open cluster reaches the distance `n` and a
chain of bad cells reaches the distance `m` has probability at most `ε`, then
`PhaseBounds K M r q a b R n ε`. -/
theorem phaseBounds_of_mixed {K : Type*} [CommGroup K] [Fintype K]
    {a b q ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {R n m : ℕ} (hsize : 2 * (2 * n + 2 * (R + n + 1)) < M) (hm : m ≤ n)
    (h : prob K q a b r (fun O : Finset E ↦ (∃ y, Reach ends O (far (dist r) y n) y) ∧
      ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O) ≤ ε) :
    PhaseBounds K M r q a b R n ε := by
  classical
  intro γ k hγ x ℓ hℓ f hf hloc hf0 hf1
  have hc (e) (he : e ∈ cellBox r x ℓ) (v) (hv : v ∈ ends e) :
      dist r (slabOrigin r x) v < R :=
    (dist_of_mem_cellBox he hv).trans_lt (by exact_mod_cast hℓ)
  have hs (t) (ht : R ≤ t) : cellBox r x ℓ ⊆ radialBox r x t := fun e he ↦ by
    have hu : e.1 ∈ ends e := mem_ends.mpr (.inl rfl)
    exact mem_radialBox.mpr ⟨_, hu, (hc e he _ hu).trans_le (Nat.cast_le.mpr ht)⟩
  have hsmall (O) : f O = f (O ∩ radialBox r x (R + n)) := by
    rw [hloc, hloc (O ∩ radialBox r x (R + n)), inter_assoc,
      inter_eq_right.mpr (hs _ (Nat.le_add_right R n))]
  have h1 := restrictedMean_twist hγ hsize (by omega : m ≤ M / 2)
    (diameter_radialBox (r := r) x (R + n)) ha hb hq hf hsmall hf0 hf1
  have hsep (e) (he : e ∈ cellBox r x ℓ) (v) (hv : v ∈ ends e) (u)
      (hu : u ∈ outerEnds (radialBox r x (R + n))) : (n : ℝ) ≤ dist r v u := by
    have h2 := outside_radialBox hu
    rw [Nat.cast_add] at h2
    have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
    linarith only [h2, hc e he v hv, dist_triangle hr (slabOrigin r x) v u]
  have h2 := restrictedMean_twist_le_free hγ (by omega : 2 * n < M) (by omega : m ≤ M / 2)
    (hs _ (Nat.le_add_right R n)) hsep ha hb hq hf hloc hf0 hf1
  have hI (e) (he : e ∈ cellBox r x ℓ) : ∃ z, cellDist x z ≤ ℓ ∧ e ∈ cellBlock r z := by
    obtain ⟨z, hz, hez⟩ := mem_biUnion.mp he
    exact ⟨z, (mem_filter.mp hz).2, hez⟩
  have hB (v) (hv : v ∈ outerEnds (radialBox r x (R + n))) (z)
      (hz : cellDist x z ≤ m + (ℓ + 1)) (hmem : v ∈ cellColumn r z) : False := by
    have hv' := outside_radialBox hv
    have h3 : dist r (slabOrigin r x) v < ↑(m + (ℓ + 1)) + (2 : ℝ) :=
      dist_lt_of_mem_column hz (NeZero.pos _) hmem
    have h4 : (((m + (ℓ + 1) + 2 : ℕ)) : ℝ) ≤ ((R + n : ℕ) : ℝ) := by exact_mod_cast (by omega :
      m + (ℓ + 1) + 2 ≤ R + n)
    push_cast at h3 h4 hv'
    linarith
  have h3 := wired_le_restrictedMean_twist (γ := γ) (k := k) (by omega : 2 * n < M)
    (by omega : 2 * (m + (ℓ + 1)) + 2 ≤ M) (hs _ (Nat.le_add_right R n)) hI hB
    ha hb hq hf hloc hf0 hf1
  exact ⟨⟨h1.1.trans (add_le_add_right h _), h2.trans (add_le_add_right h _)⟩,
    h3.trans (add_le_add_right h _), h1.2.trans (add_le_add_right h _)⟩

end LGT.SpaceTime

end
