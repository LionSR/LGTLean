/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseTraceRates
import LGTLean.Net.ClusterBounds

/-!
# Box rates and the torus rate under bounds for long connections

The setting is that of `LGTLean/Net/PhaseDerivative.lean`: random clusters on the torus `(ℤ/M)²`
with `M r` time steps, `r` of them in a unit of time. `LGT.SpaceTime.torusRate` is the mean number
of open spatial bonds on the torus, and `freeRate`, `wiredRate` are its versions in boxes of radius
`R` around the `M³` cells. Two events are assumed to have a probability of at most `v`:

* `LGT.SpaceTime.TorusOpenBound`: a given vertex is connected to the distance `n` by open bonds;
* `LGT.SpaceTime.TorusBadBound`: a chain of cells that are not open (`LGT.SpaceTime.IsBadCell`)
  leads from a given cell to the distance `n`.

Under the first bound `torusRate ≤ freeRate + 12 a v M³`, under the second
`wiredRate ≤ torusRate + 162 a v M³`. Here `R > n + 3`, and `2 R ≤ M` for the second bound. The
constants do not depend on `r`. The reason is that the event that the outside of the box is
connected to an end of a bond `e` does not depend on whether `e` is open. So the error for `e` is at
most `v` times the odds of `e`, and the odds of the spatial bonds of a cell have a sum of order `a`.

## Main results

* `LGT.HomogeneousClusters.mean_open_le_free_of_touching`: the error for a single bond.
* `LGT.SpaceTime.TorusOpenBound.rate`, `LGT.SpaceTime.TorusBadBound.rate`: the two bounds.
* `LGT.SpaceTime.TorusOpenBound.mono`, `LGT.SpaceTime.TorusBadBound.mono_odds`: the hypotheses are
  monotone in the couplings.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.HomogeneousClusters

open RandomCluster

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
  {K : Type*} [CommGroup K] [Finite K] {S : E → Finset V} {a : E → ℝ} {B : Finset V}

/-- The event that an end of `e` is connected to `B` by open bonds does not depend on whether `e` is
open. -/
theorem isFree_touching (S : E → Finset V) (B : Finset V) (e : E) :
    IsFree (fun O ↦ e ∈ touching S B O) e := by
  let := Fintype.ofFinite V
  intro O
  constructor
  · intro h
    by_contra h'
    have h1 : insert e O ∩ touching S B O = O ∩ touching S B O := by
      ext i
      by_cases hi : i = e
      · simp [hi, h']
      · simp [hi]
    exact h' (by simpa only [touching_eq_of_inter h1] using h)
  · intro h
    obtain ⟨v, hv, hr⟩ := mem_touching.mp h
    exact mem_touching.mpr ⟨v, hv, hr.mono (subset_insert _ _)⟩

open scoped Classical in
/-- Let every bond outside of `J` have an end in `B`, and let `e ∈ J` have the odds `a e`. The
probability that `e` is open is at most that in `J` with a free boundary, plus `a e` times the
probability that an end of `e` is connected to `B`. -/
theorem mean_open_le_free_of_touching (ha : ∀ e, 0 < a e) {J : Finset E}
    (hB : ∀ e ∉ J, ∃ v ∈ S e, v ∈ B) {e : E} (he : e ∈ J) :
    let μ := clusterWeight K S a ∅
    let f := fun O : Finset E ↦ if e ∈ O then (1 : ℝ) else 0
    mean μ f ≤ boxMean (fun i ↦ constOn K (S i)) (constOn K ∅) a J f +
      a e * mean μ (fun O ↦ if e ∈ touching S B O then 1 else 0) := by
  classical
  let := Fintype.ofFinite V
  intro μ f
  let P := fun O ↦ e ∈ touching S B O
  let W := fun i ↦ constOn K (S i)
  let D := constOn K (∅ : Finset V)
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ clusterWeight_pos ha _ _) univ_nonempty
  have hf : Monotone f := fun O O' h ↦ by
    unfold f
    split_ifs with h1 h2 <;> norm_num
    exact h2 (h h1)
  have hloc : ∀ O, f O = f (O ∩ {e}) := fun O ↦ by simp [f]
  have h₁ := restrictedMean_free_le (G := K) ha (P := fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial) hf (fun _ ↦ by unfold f; split <;> norm_num)
    hloc (singleton_subset_iff.mpr he) hB
  have hu : restrictedMean μ (fun _ ↦ True) (fun _ ↦ 1) = 1 := by
    simp only [restrictedMean, mean, ite_true, one_mul, div_self hZ.ne']
  dsimp only at h₁
  rw [hu, mul_one] at h₁
  have h₂ := (eventWeight_mem_le (K := W) (D := D) ha (isFree_touching S B e)).trans
    (mul_le_mul_of_nonneg_left (RandomCluster.eventWeight_mono ha (Q := P) (fun _ h ↦ h.1))
      (ha e).le)
  refine le_trans ?_ (add_le_add_left h₁ _)
  rw [mean, restrictedMean, mean, mean, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hZ]
  rw [show (∑ O, (if e ∈ touching S B O then (1 : ℝ) else 0) * μ O) =
      RandomCluster.eventWeight W a D P by
    rw [RandomCluster.eventWeight, sum_filter]
    refine sum_congr rfl fun O _ ↦ ?_
    by_cases h : e ∈ touching S B O <;> simp [P, h, μ, W, D, clusterWeight]]
  refine le_trans (le_of_eq ?_) (add_le_add_right h₂ _)
  rw [RandomCluster.eventWeight, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun O _ ↦ ?_
  by_cases hp : e ∈ touching S B O <;> by_cases h : e ∈ O <;>
    simp [hp, h, f, μ, W, D, clusterWeight]

end LGT.HomogeneousClusters

namespace LGT.SpaceTime

open RandomCluster

variable {M r R n : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]
  {q a b v : ℝ}

local notation "E" => Bond 2 M (M * r)
local notation "Y" => Vertex 2 M M

open scoped Classical in
/-- For every vertex `y` of the torus, the probability that `y` is connected by open bonds to a
vertex at a distance of at least `n` is at most `v`. -/
def TorusOpenBound (K : Type*) [CommGroup K] [Finite K] (M r : ℕ) [NeZero M] [NeZero r]
    (q a b : ℝ) (n : ℕ) (v : ℝ) : Prop :=
  ∀ y : Vertex 2 M (M * r), prob K q a b r (fun O ↦ Reach ends O (far (dist r) y n) y) ≤ v

private theorem col_subset (x : Y) (hR : 3 < R) :
    spatialColumn r x ⊆ radialBox r x R := fun e he ↦ by
  have hv : e.1 ∈ ends e := mem_ends.mpr (.inl rfl)
  exact mem_radialBox.mpr ⟨_, hv, (dist_of_mem_cellBox (spatialColumn_subset x he) hv).trans_lt
    (by exact_mod_cast (show 0 + 3 < R by omega))⟩

private theorem sum_error {f g : Y → ℝ} {ε : ℝ} (h : ∀ x, f x ≤ g x + ε) :
    ∑ x, f x ≤ ∑ x, g x + (M : ℝ) ^ 3 * ε := by
  have he := sum_le_sum (s := univ) fun x _ ↦ h x
  have hy : Fintype.card Y = M ^ 3 := by simp [Vertex, ZMod.card, pow_succ]
  rwa [sum_add_distrib, sum_const, card_univ, hy, nsmul_eq_mul, Nat.cast_pow] at he

/-- If connections to the distance `n` have a probability of at most `v` and `R > n + 3`, then
`torusRate ≤ freeRate + 12 a v M³` for the boxes of radius `R`. -/
theorem TorusOpenBound.rate (H : TorusOpenBound K M r q a b n v) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hR : n + 3 < R) :
    torusRate K M r q a b ≤ freeRate K M r q a b R + M ^ 3 * (12 * a * v) := by
  classical
  have hr := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos r)
  let w : E → ℝ := odds q a b r
  have hw : ∀ e, 0 < w e := odds_pos hq ha hb hr
  let μ := clusterWeight K ends w ∅
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos hw _
  refine sum_error fun x ↦ ?_
  let J := radialBox r x R
  let I := spatialColumn r x
  let B := outerEnds J
  let W := fun e : E ↦ constOn K (ends e)
  let D := constOn K (∅ : Finset (Vertex 2 M (M * r)))
  have hIJ : I ⊆ J := col_subset x (by omega)
  have hB (e : E) (he : e ∉ J) : ∃ u ∈ ends e, u ∈ B :=
    ⟨e.1, mem_ends.mpr (.inl rfl), mem_biUnion.mpr
      ⟨e, mem_compl.mpr he, mem_ends.mpr (.inl rfl)⟩⟩
  have htouch (e : E) (he : e ∈ I) :
      mean μ (fun O ↦ if e ∈ touching ends B O then 1 else 0) ≤ 2 * v := by
    refine le_trans (le_of_eq ?_) ((mean_exists_le hμ (ends e)
      (fun y O ↦ Reach ends O (far (dist r) y n) y)
      (Q := fun O ↦ e ∈ touching ends B O) (fun O h ↦ ?_)).trans ?_)
    · congr 1
      funext O
      split_ifs <;> rfl
    · obtain ⟨y, hy, h'⟩ := mem_touching.mp h
      refine ⟨y, hy, HomogeneousClusters.Reach.mono_start (fun u hu ↦ mem_far.mpr ?_) h'⟩
      have h1 := dist_of_mem_cellBox (spatialColumn_subset x he) hy
      have h2 := outside_radialBox hu
      have h3 : (n : ℝ) + 3 < R := by exact_mod_cast hR
      push_cast at h1
      linarith only [dist_triangle hr (slabOrigin r x) y u, h1, h2, h3]
    · refine (sum_le_card_nsmul _ _ _ (fun y _ ↦ H y)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show #(ends e) ≤ 2 from
        card_le_two)) hv
  let f := fun e (O : Finset E) ↦ if e ∈ O then (1 : ℝ) else 0
  have hf e : Monotone (f e) := fun O O' h ↦ by
    unfold f
    by_cases h₁ : e ∈ O
    · simp [h₁, h h₁]
    simp only [h₁, ite_false]
    split <;> norm_num
  have hsum (e : E) (he : e ∈ I) : mean μ (f e) ≤
      freeBox W D w J (f e) + w e * (2 * v) := by
    rw [freeBox_eq hw (hf e) (fun O ↦ by simp [f, hIJ he])]
    exact (mean_open_le_free_of_touching hw hB (hIJ he)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (htouch e he) (hw e).le) _)
  have hg := sum_le_sum hsum
  rw [sum_add_distrib, ← sum_mul] at hg
  have he (O : Finset E) : openCount I O = openCount I (O ∩ J) := by
    rw [openCount, openCount, inter_assoc, inter_eq_right.mpr hIJ]
  change mean μ (openCount I) ≤ boxMean W D w J (openCount I) + _
  rw [← freeBox_eq hw (openCount_mono _) he, show openCount I = fun O ↦ ∑ e ∈ I, f e O from
    funext (openCount_eq_sum _), freeBox, mean_sum, mean_sum]
  exact hg.trans (add_le_add_right ((mul_le_mul_of_nonneg_right
    (sum_spatialColumn_le ha q b x) (by positivity : 0 ≤ 2 * v)).trans_eq (by ring)) _)

/-- If chains of bad cells to the distance `n` have a probability of at most `v` and
`n + 3 < R ≤ M / 2`, then `wiredRate ≤ torusRate + 162 a v M³` for the boxes of radius `R`. -/
theorem TorusBadBound.rate (H : TorusBadBound K (odds q a b r : E → ℝ) n v)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v)
    (hR : n + 3 < R) (hM : 2 * R ≤ M) :
    wiredRate K M r q a b R ≤ torusRate K M r q a b + M ^ 3 * (162 * a * v) := by
  classical
  let w : E → ℝ := odds q a b r
  have hw : ∀ e, 0 < w e := odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))
  let μ := clusterWeight K ends w ∅
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos hw _
  refine sum_error fun x ↦ ?_
  let J := radialBox r x R
  let I := spatialColumn r x
  let B := outerEnds J
  let f := openCount I
  let Z := mean (clusterWeight K ends w B) f
  have hJ : I ⊆ J := col_subset x (by omega)
  have hf := openCount_mono I
  have hf0 : ∀ O, 0 ≤ f O := fun O ↦ Nat.cast_nonneg _
  have hloc : ∀ O, f O = f (O ∩ I) := fun O ↦ by simp [f, openCount]
  have hI (e) (he : e ∈ I) : ∃ z, cellDist x z ≤ 0 ∧ e ∈ cellBlock r z := by
    obtain ⟨z, hz, hez⟩ := mem_biUnion.mp (spatialColumn_subset x he)
    exact ⟨z, (mem_filter.mp hz).2, hez⟩
  have hB (u) (hu : u ∈ B) (z) (hz : cellDist x z ≤ n + 1) (h : u ∈ cellColumn r z) : False := by
    have h1 := dist_lt_of_mem_column hz (NeZero.pos r) h
    have h2 := outside_radialBox hu
    have h3 : (n : ℝ) + 3 < R := by exact_mod_cast hR
    change dist r (slabOrigin r x) u < ((n + 1 : ℕ) : ℝ) + 2 at h1
    push_cast at h1
    linarith
  have hu := wired_mul_good_le (G := K) hw (by decide : 1 ≤ 2) (by omega) (by omega)
    hB hI (A := fun _ ↦ True) (fun _ _ _ _ ↦ trivial) hf0 hf hloc
  simp only [restrictedMean, true_and, ite_true] at hu
  have h1 := mean_not_allFree_le_of_torus (G := K) hw (n := n + 1) (ℓ := 0)
    (by omega) x hv H
  have h2 : 1 - mean μ (fun O ↦ if AllFree (n + 1) 0 x O then 1 else 0) ≤ 27 * v := by
    rw [← mean_not hμ]
    norm_num at h1
    simpa only [ite_not] using h1
  have h3 : Z ≤ 6 * a := (mean_card_le hw _).trans (sum_spatialColumn_le ha q b x)
  have h4 : 0 ≤ Z := div_nonneg
    (sum_nonneg fun O _ ↦ mul_nonneg (hf0 _) (clusterWeight_pos hw _ _).le)
    (sum_nonneg fun _ _ ↦ (clusterWeight_pos hw _ _).le)
  refine (boxMean_le_mean hw hf (J := J) (fun O ↦ by
    rw [openCount, openCount, inter_assoc, inter_eq_right.mpr hJ])).trans ?_
  change Z ≤ mean μ f + _
  linarith only [hu, mul_le_mul_of_nonneg_left h2 h4,
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 27 * v)]

variable {K : Type*} [CommGroup K] [Finite K]

/-- The bound for connections by open bonds passes from `a` to every smaller spatial coupling
`s > 0`. -/
theorem TorusOpenBound.mono (H : TorusOpenBound K M r q a b n v)
    {s : ℝ} (hq : 0 < q) (hs : 0 < s) (hb : 0 < b) (hsa : s ≤ a) :
    TorusOpenBound K M r q s b n v := by
  classical
  intro y
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  refine le_trans ?_ (H y)
  refine mean_mono_odds (odds_pos hq hs hb hr) (fun e ↦ ?_) (monotone_reach _ _)
  unfold odds
  split <;> gcongr

/-- The bound for chains of bad cells passes from `(a, b)` to `(s, t)` with `s ≥ a` and `0 < t ≤ b`,
where all bonds have larger odds. -/
theorem TorusBadBound.mono_odds (H : TorusBadBound K (odds q a b r : E → ℝ) n v)
    {s t : ℝ} (hq : 0 < q) (ha : 0 < a) (ht : 0 < t) (has : a ≤ s) (htb : t ≤ b) :
    TorusBadBound K (odds q s t r : E → ℝ) n v := by
  classical
  intro y
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hw : ∀ e : E, odds q a b r e ≤ odds q s t r e := by
    intro e
    unfold odds
    split
    · exact div_le_div_of_nonneg_left (by positivity) ht htb
    exact div_le_div_of_nonneg_right has hr.le
  have hw0 := odds_pos (M := M) (d := 2) (T := M * r) hq ha (ht.trans_le htb) hr
  have h1 := mean_mono_odds (K := fun e ↦ constOn K (ends e)) (D := constOn K ∅)
    hw0 hw (monotone_not_farBad (Adj := CellAdj) (ρ := cellDist)
      (isSystem_cells 2 M M r).bad_anti y n)
  beta_reduce at h1
  rw [mean_not (weight_pos hw0), mean_not (weight_pos (fun e ↦ (hw0 e).trans_le (hw e)))] at h1
  exact (sub_le_sub_iff_left _ |>.mp h1).trans (H y)

end LGT.SpaceTime

end
