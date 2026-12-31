/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryPhases

/-!
# Connections in the histories, and the two phases

* `LGT.HistoryCells.historyProb_le`: **a connection to a large distance needs a long chain of cells
  that are not calm**, so it is improbable if these chains are.
* `LGT.HistoryCells.le_historyProb`: **neighbouring disordered cells are joined.** In a disordered
  cell no plaquette is flat, so it has no mark and all its times are joined, and each link has a
  cut, since its values at the two ends of the slab are different. So the connections are probable
  if large connected components of the disordered cells are.

A slab has `r` steps and a unit of time has `τ` steps. A distance between vertices is measured in
units of time, and one between cells in slabs; the two are compared under explicit hypotheses on
`r` and `τ`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function Relation LGT.Clusters LGT.ContourField

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HistoryCells

open GroupElement HomogeneousClusters SpaceTime

/-! ### The distances -/

section Distances

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The distance of two slabs. -/
theorem natAbs_slabStart (z : ZMod (2 * ℓ)) :
    (slabStart ℓ r z).valMinAbs.natAbs = z.valMinAbs.natAbs * r := by
  have h1 : (slabStart ℓ r z).valMinAbs = z.valMinAbs * r := by
    rw [ZMod.valMinAbs_spec]
    have h2 := ZMod.valMinAbs_mem_Ioc z
    have hr : (0 : ℤ) < r := Nat.cast_pos.2 (NeZero.pos r)
    refine ⟨?_, ?_, ?_⟩
    · have h3 := slabStart_intCast (ℓ := ℓ) (r := r) z.valMinAbs
      rw [ZMod.coe_valMinAbs] at h3
      rw [h3]
      push_cast
      ring
    · have := mul_lt_mul_of_pos_right h2.1 hr
      push_cast at this ⊢
      linarith
    · have := mul_le_mul_of_nonneg_right h2.2 hr.le
      push_cast at this ⊢
      linarith
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast]

theorem natAbs_add_le' {n : ℕ} (a b : ZMod n) :
    (a + b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem natAbs_natCast_le {n : ℕ} (k : ℕ) : ((k : ZMod n)).valMinAbs.natAbs ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (natAbs_add_le' _ _).trans (Nat.add_le_add ih (natAbs_valMinAbs_one_le n))

/-- The distance of two steps in different slabs. -/
theorem natAbs_sub_slab {n n' : ZMod (2 * ℓ)} {i j : ℕ} (hi : i < r) (hj : j < r) :
    (slabStart ℓ r n' + (j : ZMod (2 * ℓ * r)) - (slabStart ℓ r n + (i : ℕ))).valMinAbs.natAbs ≤
        ((n' - n).valMinAbs.natAbs + 1) * r ∧
      (n' - n).valMinAbs.natAbs * r ≤ (slabStart ℓ r n' + (j : ZMod (2 * ℓ * r)) -
        (slabStart ℓ r n + (i : ℕ))).valMinAbs.natAbs + r := by
  have h0 : ((j : ZMod (2 * ℓ * r)) - (i : ZMod (2 * ℓ * r))).valMinAbs.natAbs ≤ r := by
    rcases le_total i j with h | h
    · rw [← Nat.cast_sub h]
      exact (natAbs_natCast_le _).trans (by omega)
    · rw [← neg_sub, ZMod.natAbs_valMinAbs_neg, ← Nat.cast_sub h]
      exact (natAbs_natCast_le _).trans (by omega)
  have h1 : slabStart ℓ r n' + (j : ZMod (2 * ℓ * r)) - (slabStart ℓ r n + (i : ℕ)) =
      slabStart ℓ r (n' - n) + ((j : ZMod (2 * ℓ * r)) - (i : ZMod (2 * ℓ * r))) := by
    rw [map_sub]
    ring
  have h2 := natAbs_slabStart (r := r) (n' - n)
  rw [h1]
  constructor
  · refine (natAbs_add_le' _ _).trans ?_
    rw [h2, add_mul, one_mul]
    exact Nat.add_le_add_left h0 _
  · have h3 := natAbs_add_le'
      (slabStart ℓ r (n' - n) + ((j : ZMod (2 * ℓ * r)) - (i : ZMod (2 * ℓ * r))))
      (-((j : ZMod (2 * ℓ * r)) - (i : ZMod (2 * ℓ * r))))
    rw [add_neg_cancel_right, h2, ZMod.natAbs_valMinAbs_neg] at h3
    omega

theorem Next.natAbs_le {b c : Fin 3 → ZMod (2 * ℓ)} (h : Next b c) (i : Fin 3) :
    (c i - b i).valMinAbs.natAbs ≤ 1 := by
  have h1 : ∀ k, ((Pi.single k 1 : Fin 3 → ZMod (2 * ℓ)) i).valMinAbs.natAbs ≤ 1 := fun k ↦ by
    by_cases hk : i = k
    · subst hk
      rw [Pi.single_eq_same]
      exact natAbs_valMinAbs_one_le _
    · rw [Pi.single_eq_of_ne hk]
      simp
  obtain ⟨k, rfl | rfl⟩ := h
  · rw [Pi.add_apply, add_sub_cancel_left]
    exact h1 k
  · rw [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
    exact h1 k

theorem NextTime.next {b c : Fin 3 → ZMod (2 * ℓ)} (h : NextTime b c) : Next b c := ⟨2, h⟩

/-- Distant vertices have distant cells. -/
theorem exists_far_cell {τ : ℕ} (hτ : 0 < τ) {y u : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)}
    {n D : ℕ} (hu : u ∈ far (dist τ) y n) (hD : D < n) (hDr : (D + 1) * r ≤ (n - 1) * τ)
    {n₀ n₁ : ZMod (2 * ℓ)} {i j : ℕ} (hi : i < r) (hj : j < r)
    (hy : y.2 = slabStart ℓ r n₀ + (i : ℕ)) (hu' : u.2 = slabStart ℓ r n₁ + (j : ℕ)) :
    ∃ k, D < (cellAt u.1 n₁ k - cellAt y.1 n₀ k).valMinAbs.natAbs := by
  by_contra! h
  rw [mem_far, SpaceTime.dist_comm] at hu
  have h1 : dist (τ : ℝ) u y ≤ (n - 1 : ℕ) := by
    refine (dist_le_iff hτ).2 ⟨fun k ↦ ?_, ?_⟩
    · have h2 := h (Fin.castSucc k)
      refine le_trans (le_of_eq ?_) (h2.trans (by omega))
      fin_cases k <;> rfl
    · have h2 := h 2
      rw [Prod.snd_sub, hy, hu']
      refine (natAbs_sub_slab hi hj).1.trans (le_trans ?_ hDr)
      exact Nat.mul_le_mul_right r (Nat.succ_le_succ h2)
  have h2 := Nat.cast_le.1 (hu.trans h1)
  omega

/-- Distant cells have distant vertices. -/
theorem mem_far_of_cell {τ : ℕ} (hτ : 0 < τ) {y u : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)}
    {n D : ℕ} (hD : n ≤ D) (hDr : n * τ ≤ D * r)
    {n₀ n₁ : ZMod (2 * ℓ)} {i j : ℕ} (hi : i < r) (hj : j < r)
    (hy : y.2 = slabStart ℓ r n₀ + (i : ℕ)) (hu' : u.2 = slabStart ℓ r n₁ + (j : ℕ))
    (h : ∃ k, D < (cellAt u.1 n₁ k - cellAt y.1 n₀ k).valMinAbs.natAbs) :
    u ∈ far (dist τ) y n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_far, SpaceTime.dist, len, Nat.cast_zero]
    exact le_max_of_le_left (Nat.cast_nonneg _)
  rw [mem_far, SpaceTime.dist_comm]
  by_contra! h1
  obtain ⟨h4, h5⟩ := max_lt_iff.1 (show max _ _ < (n : ℝ) from h1)
  have h6 : ∀ k, ((u - y).1 k).valMinAbs.natAbs < n := fun k ↦
    (le_sup (f := fun i ↦ ((u - y).1 i).valMinAbs.natAbs) (mem_univ k)).trans_lt
      (Nat.cast_lt.1 h4)
  rw [div_lt_iff₀ (Nat.cast_pos.2 hτ)] at h5
  have h7 : (u - y).2.valMinAbs.natAbs < n * τ := by exact_mod_cast h5
  obtain ⟨k, hk⟩ := h
  have h8 : ∀ k : Fin 2, (cellAt u.1 n₁ (Fin.castSucc k) -
      cellAt y.1 n₀ (Fin.castSucc k)).valMinAbs.natAbs < n := fun k ↦ by
    refine lt_of_le_of_lt (le_of_eq ?_) (h6 k)
    fin_cases k <;> rfl
  have h9 : (n₁ - n₀).valMinAbs.natAbs ≤ D := by
    rw [Prod.snd_sub, hy, hu'] at h7
    have h10 := (natAbs_sub_slab (n := n₀) (n' := n₁) hi hj).2
    have h11 : (n₁ - n₀).valMinAbs.natAbs * r < (D + 1) * r := by
      rw [add_mul, one_mul]
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right h11)
  refine absurd hk (not_lt.2 ?_)
  fin_cases k
  · exact (h8 0).le.trans hD
  · exact (h8 1).le.trans hD
  · exact h9

end Distances

/-! ### Connections outside of the calm cells -/

section Calm

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The event that `y` is joined to the distance `n`. -/
def joined (G : Type*) (ℓ r : ℕ) [NeZero ℓ] [NeZero r] (τ : ℝ) (n : ℕ)
    (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) : Set (Data G ℓ r) :=
  {ω | Reach ends (openBonds ω.2.1 ω.2.2) (far (dist τ) y n) y}

theorem historyProb_eq (x w τ : ℝ) (n : ℕ) (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) :
    historyProb G ℓ r x w τ n y = eventWeight (law G ℓ r x w) (joined G ℓ r τ n y) := by
  classical
  rw [historyProb, historyMean, eventWeight_law]
  congr 1
  refine sum_congr rfl fun g _ ↦ sum_congr rfl fun K _ ↦ sum_congr rfl fun M _ ↦ ?_
  by_cases h : Reach ends (openBonds K M) (far (dist τ) y n) y
  · rw [ite_eq_left h, ite_eq_left (show (g, K, M) ∈ joined G ℓ r τ n y from h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (show (g, K, M) ∉ joined G ℓ r τ n y from h), zero_mul]

/-- The event of a chain of cells outside of `X` from `b` to the distance `m`. -/
def chained (X : Data G ℓ r → Set (TorusSite 3 (2 * ℓ))) (m : ℕ) (b : TorusSite 3 (2 * ℓ)) : Set
    (Data G ℓ r) :=
  {ω | b ∉ X ω ∧ ∃ b', ReflTransGen
    (fun x y ↦ x ∉ X ω ∧ y ∉ X ω ∧ ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
      ∃ i, m ≤ (b' i - b i).valMinAbs.natAbs}

/-- **A long connection needs a long chain of cells that are not calm**, which begins at the cell
of `y` or next to it in time. -/
theorem exists_chained {τ : ℕ} (hτ : 0 < τ) {n m : ℕ} (hn : m + 2 < n)
    (hnr : (m + 3) * r ≤ (n - 1) * τ) {y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)}
    {n₀ : ZMod (2 * ℓ)} {i : ℕ} (hi : i < r) (hy : y.2 = slabStart ℓ r n₀ + (i : ℕ))
    {ω : Data G ℓ r} (hω : ω ∈ joined G ℓ r τ n y) :
    ∃ b ∈ ({cellAt y.1 n₀, cellAt y.1 n₀ + Pi.single 2 1, cellAt y.1 n₀ - Pi.single 2 1} :
      Finset (TorusSite 3 (2 * ℓ))), ω ∈ chained calmSet m b := by
  classical
  obtain ⟨u, hu, h1⟩ := Reach.exists_mem hω
  obtain ⟨n₁, j, hj, hu'⟩ := exists_slab u.2
  obtain ⟨k, hk⟩ := exists_far_cell (D := m + 2) hτ hu hn hnr hi hj hy hu'
  rcases exists_chain (g := ω.1) h1.symm hi hj hy hu' with (h | h) | ⟨d, ⟨d₀, h2, h3, h4⟩, h5⟩
  · rw [h, sub_self] at hk
    simp at hk
  · have := h.next.natAbs_le k
    omega
  refine ⟨d₀, ?_, h3, d, h4, k, ?_⟩
  · rcases h2 with rfl | h2 | h2
    · simp
    · simp [h2]
    · simp [h2]
  · have h6 : (d₀ k - cellAt y.1 n₀ k).valMinAbs.natAbs ≤ 1 := by
      rcases h2 with rfl | h2
      · simp
      · exact h2.next.natAbs_le k
    have h7 : (cellAt u.1 n₁ k - d k).valMinAbs.natAbs ≤ 1 := by
      rcases h5 with h5 | h5
      · rw [h5]; simp
      · exact h5.next.natAbs_le k
    have h8 := natAbs_add_le' (cellAt u.1 n₁ k - d k) (d k - d₀ k)
    have h9 := natAbs_add_le' (cellAt u.1 n₁ k - d₀ k) (d₀ k - cellAt y.1 n₀ k)
    rw [sub_add_sub_cancel] at h8 h9
    omega

/-- **Connections are improbable if chains outside of the calm cells are.** -/
theorem historyProb_le {x w ε : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) {τ : ℕ} (hτ : 0 < τ) {n m : ℕ}
    (hn : m + 2 < n) (hnr : (m + 3) * r ≤ (n - 1) * τ)
    (h : ∀ b, eventWeight (law G ℓ r x w) (chained calmSet m b) ≤ ε)
    (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) : historyProb G ℓ r x w τ n y ≤ 3 * ε := by
  classical
  obtain ⟨n₀, i, hi, hy⟩ := exists_slab y.2
  set c := cellAt y.1 n₀ with hc
  set Z : Finset (TorusSite 3 (2 * ℓ)) := {c, c + Pi.single 2 1, c - Pi.single 2 1} with hZ
  have hε : 0 ≤ ε := (eventWeight_nonneg (law_nonneg hx hw) _).trans (h c)
  rw [historyProb_eq]
  calc _ ≤ eventWeight (law G ℓ r x w) {ω | ∃ b ∈ Z, ω ∈ chained calmSet m b} :=
        eventWeight_mono (law_nonneg hx hw) fun ω hω ↦ exists_chained hτ hn hnr hi hy hω
    _ ≤ ∑ b ∈ Z, eventWeight (law G ℓ r x w) (chained calmSet m b) :=
        eventWeight_biUnion_le (law_nonneg hx hw) _ _
    _ ≤ ∑ _b ∈ Z, ε := sum_le_sum fun b _ ↦ h b
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_three) hε

end Calm

/-! ### Connections in the disordered cells -/

section Wild

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- With a weight that does not vanish, a mark is at a flat plaquette, and a change of a value
is a cut. -/
theorem of_jointWeight_ne_zero {x w : ℝ} {g : Site ℓ r → G} {K : Finset (Site ℓ r)}
    {M : Finset (PlaqTime ℓ r)} (h : jointWeight x w g K M ≠ 0) :
    (∀ i ∈ M, Flat i.1 (conf g i.2)) ∧ ∀ i, conf g (i.2 + 1) i.1 ≠ conf g i.2 i.1 → i ∈ K := by
  classical
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  rw [cutWeight, ProductBlocks.weight, prod_ne_zero_iff] at h1
  rw [markWeight, ProductBlocks.weight, prod_ne_zero_iff] at h2
  constructor
  · intro i hi
    have h3 := h2 i (mem_univ i)
    rw [ite_eq_left hi] at h3
    by_contra h4
    exact h3 (ite_eq_right h4)
  · intro i hi
    by_contra h4
    have h3 := h1 i (mem_univ i)
    rw [ite_eq_right h4] at h3
    exact h3 (ite_eq_right hi)

theorem conf_slab (g : Site ℓ r → G) (n : ZMod (2 * ℓ)) (j : ℕ) :
    conf g (slabStart ℓ r n + (j : ℕ) + 1) = slice g n (j + 1) := by
  funext e
  simp only [conf, slice]
  push_cast
  rw [add_assoc]

/-- The first vertex of a cell. -/
def corner (r : ℕ) [NeZero r] (b : TorusSite 3 (2 * ℓ)) : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r) :=
  (![b 0, b 1], slabStart ℓ r (b 2))

section Joined

variable {x w : ℝ} {g : Site ℓ r → G} {K : Finset (Site ℓ r)}
  {M : Finset (PlaqTime ℓ r)} (h : jointWeight x w g K M ≠ 0)
include h

/-- The vertices of a disordered cell are joined. -/
theorem reach_time {b : TorusSite 3 (2 * ℓ)} (hb : IsDisordered r (b 0,
    b 1) (slice g (b 2))) {j : ℕ}
    (hj : j ≤ r) : Reach ends (openBonds K M) {corner r b}
      (![b 0, b 1], slabStart ℓ r (b 2) + (j : ℕ)) := by
  induction j with
  | zero => exact .start (by simp [corner])
  | succ j ih =>
    refine .step (e := ((![b 0, b 1], slabStart ℓ r (b 2) + (j : ℕ)), none)) (ih (by omega))
      (mem_openBonds.2 fun hM ↦ ?_) (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr ?_))
    · refine hb.2 (j + 1) hj ?_
      have h1 := (of_jointWeight_ne_zero h).1 _ hM
      dsimp only at h1
      rwa [conf_slab] at h1
    · simp [step, add_assoc]

/-- A link of a disordered cell has a cut. -/
theorem exists_cut {b : TorusSite 3 (2 * ℓ)} (hb : IsDisordered r (b 0, b 1) (slice g (b 2)))
    {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool} (he : e ∈ plaquetteLinks (b 0, b 1)) :
    ∃ j < r, (e, slabStart ℓ r (b 2) + (j : ℕ)) ∈ K := by
  by_contra! hK
  have h1 : ∀ j ≤ r, slice g (b 2) j e = slice g (b 2) 0 e := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      by_contra h2
      refine hK j hj ((of_jointWeight_ne_zero h).2 (e, _) ?_)
      dsimp only
      rw [conf_slab]
      exact h2
  exact hb.1 e he (h1 r le_rfl)

/-- Neighbours are joined. -/
theorem reach_dir {b c : TorusSite 3 (2 * ℓ)} (hb : IsDisordered r (b 0,
    b 1) (slice g (b 2))) (k : Fin 3)
    (hbc : c = b + torusUnit k) (hc : IsDisordered r (c 0, c 1) (slice g (c 2))) :
    Reach ends (openBonds K M) {corner r b} (corner r c) := by
  have key : ∀ i : Fin 2, c 2 = b 2 → (![c 0, c 1] : Fin 2 → ZMod (2 * ℓ)) =
      ![b 0, b 1] + Pi.single i 1 → Reach ends (openBonds K M) {corner r b} (corner r c) :=
    fun i h2 h3 ↦ by
      have h4 : dualLink ![b 0, b 1] i ∈ plaquetteLinks (b 0, b 1) := (dualLink_mem ![b 0, b 1] (b
          2) i).1
      obtain ⟨j, hj, hK⟩ := exists_cut h hb h4
      have h5 := (reach_time h hc hj.le).symm
      have h6 : (![c 0, c 1], slabStart ℓ r (c 2) + (j : ZMod (2 * ℓ * r))) =
          ((![b 0, b 1], slabStart ℓ r (b 2) + (j : ZMod (2 * ℓ * r))) :
            SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) + step (some i) := by
        rw [h3, h2]
        exact Prod.ext rfl (add_zero _).symm
      rw [h6] at h5
      exact (Reach.step (e := ((![b 0, b 1], slabStart ℓ r (b 2) + (j : ℕ)), some i))
        (reach_time h hb hj.le) (mem_openBonds.2 hK) (mem_ends.2 (.inl rfl))
          (mem_ends.2 (.inr rfl))).trans h5
  subst hbc
  fin_cases k
  · refine key 0 (by simp [torusUnit]) (funext fun c ↦ ?_)
    fin_cases c <;> simp [torusUnit]
  · refine key 1 (by simp [torusUnit]) (funext fun c ↦ ?_)
    fin_cases c <;> simp [torusUnit]
  · have h1 := reach_time h hb le_rfl
    refine Eq.mp (congrArg _ (Prod.ext (funext fun c ↦ ?_) ?_)) h1
    · fin_cases c <;> simp [corner, torusUnit]
    · simp [corner, torusUnit, slabStart_one]

/-- **Chains of disordered cells are joined.** -/
theorem reach_chain {ω : Data G ℓ r} (hω : ω = (g, K, M)) {b b' : TorusSite 3 (2 * ℓ)}
    (hch : ReflTransGen
      (fun x y ↦ x ∈ wildSet ω ∧ y ∈ wildSet ω ∧
        ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b') :
    Reach ends (openBonds K M) {corner r b} (corner r b') := by
  subst hω
  induction hch with
  | refl => exact .start (mem_singleton_self _)
  | @tail c d _ hcd ih =>
    obtain ⟨hc, hd, k, rfl | rfl⟩ := hcd
    · exact ih.trans (reach_dir h hc k rfl hd)
    · exact ih.trans (reach_dir h hd k rfl hc).symm

end Joined

end Wild

section WildProb

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

theorem eventWeight_law_univ {x w : ℝ} (hx : 0 < x) (hw : 1 ≤ w) :
    eventWeight (law G ℓ r x w) Set.univ = 1 := by
  classical
  have h1 := eventWeight_law_values (G := G) (ℓ := ℓ) (r := r) x w Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, ite_true] at h1
  rw [h1]
  refine div_self (sum_pos (fun g _ ↦ ?_) univ_nonempty).ne'
  exact prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ by split_ifs <;> positivity)
    (pow_pos (one_pos.trans_le hw) _)

/-- **Connections are probable if large components of the disordered cells are.** -/
theorem le_historyProb {x w ε : ℝ} (hx : 0 < x) (hw : 1 ≤ w) {τ : ℕ} (hτ : 0 < τ) {n D : ℕ}
    (hD : n ≤ D) (hDr : n * τ ≤ D * r)
    (h : ∀ b, eventWeight (law G ℓ r x w) {ω | ¬ (b ∈ wildSet ω ∧ ∃ b', ReflTransGen
      (fun x y ↦ x ∈ wildSet ω ∧ y ∈ wildSet ω ∧
        ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, D < (b' i - b i).valMinAbs.natAbs)} ≤ ε)
    (y : SpaceTime.Vertex 2 (2 * ℓ) (2 * ℓ * r)) : 1 - ε ≤ historyProb G ℓ r x w τ n y := by
  classical
  obtain ⟨n₀, i, hi, hy⟩ := exists_slab y.2
  set b := cellAt y.1 n₀ with hb
  have h0 := law_nonneg (G := G) (ℓ := ℓ) (r := r) hx.le hw
  set E : Set (Data G ℓ r) := {ω | ¬ (b ∈ wildSet ω ∧ ∃ b', ReflTransGen
      (fun x y ↦ x ∈ wildSet ω ∧ y ∈ wildSet ω ∧
        ∃ k, y = x + torusUnit k ∨ x = y + torusUnit k) b b' ∧
        ∃ i, D < (b' i - b i).valMinAbs.natAbs)} with hE
  have h1 : eventWeight (law G ℓ r x w) Set.univ ≤
      eventWeight (law G ℓ r x w) E + eventWeight (law G ℓ r x w) (joined G ℓ r τ n y) := by
    rw [eventWeight, eventWeight, eventWeight, ← sum_add_distrib]
    refine sum_le_sum fun ω _ ↦ ?_
    rw [Set.indicator_univ]
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      linarith [Set.indicator_nonneg (s := joined G ℓ r τ n y) (fun ω _ ↦ h0 ω) ω]
    by_cases hz : law G ℓ r x w ω = 0
    · rw [hz]
      exact add_nonneg (Set.indicator_nonneg (fun ω _ ↦ h0 ω) ω)
        (Set.indicator_nonneg (fun ω _ ↦ h0 ω) ω)
    rw [Set.indicator_of_notMem hω, zero_add]
    refine le_of_eq (Set.indicator_of_mem ?_ _).symm
    have hj : jointWeight x w ω.1 ω.2.1 ω.2.2 ≠ 0 := fun h ↦ hz (by rw [law, h, zero_div])
    obtain ⟨h2, b', h3, k, h4⟩ := not_not.1 hω
    have h5 : Reach ends (openBonds ω.2.1 ω.2.2) {corner r b} (corner r b') :=
      reach_chain hj rfl h3
    have h6 : Reach ends (openBonds ω.2.1 ω.2.2) {corner r b} y := by
      have h7 := reach_time hj h2 hi.le
      convert h7 using 1
      refine Prod.ext (funext fun c ↦ ?_) hy
      fin_cases c <;> rfl
    have h7 : corner r b' ∈ far (dist (τ : ℝ)) y n := by
      refine mem_far_of_cell (j := 0) (n₁ := b' 2) hτ hD hDr hi (NeZero.pos r) hy
        (by simp [corner]) ⟨k, lt_of_lt_of_eq h4 ?_⟩
      congr 3
      fin_cases k <;> rfl
    exact Reach.mono_start (singleton_subset_iff.2 h7) (h5.symm.trans h6)
  rw [eventWeight_law_univ hx hw] at h1
  rw [historyProb_eq]
  linarith [h b]

end WildProb

end LGT.HistoryCells

end
