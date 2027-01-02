/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsClusters
import LGTLean.Net.SpaceTimePeierls

/-!
# Random clusters that are incompatible with a twist

Consider the random clusters of the quantum Potts model with spins in a finite abelian group `K`
on the space-time torus `(ℤ/M)^d × ℤ/T`, with `r` time steps in a unit of time
(`LGTLean/Net/PottsClusters.lean`). A cluster configuration is a set `O` of open bonds. A twist is
a choice `γ_1, …, γ_d ∈ K` of multipliers for the bonds that cross the seams of the spatial torus.
The set `O` is compatible with the twist (`LGT.SpaceTime.IsCompatible`) if there are spins `g`
with `g_w = g_v γ_e` for every open bond `e` from `v` to `w`, where `γ_e` is the multiplier of the
bond. Otherwise a cluster winds around the torus.

* If `O` is not compatible with a twist and `2n < M`, then some vertex is joined by open bonds to
  a vertex at distance at least `n`.
* For `T = k r` time steps and every `n` with `2(n + 1) < M`, the probability that `O` is not
  compatible with a given twist is at most `k M^d e^β θ`, where `θ` bounds the probability that a
  vertex is joined to the distance `n` with a wired boundary at the distance `2n`. This is uniform
  in `r`.

*Proof.* A cluster all of whose vertices have distance less than `n` from one of them can be
lifted to `ℤ^d`, and there the spins are the products of the multipliers that count the crossings
of the seams. For the second statement one cannot sum over all vertices, since their number is
proportional to `r`. But the `r` consecutive bonds in the direction of time above a vertex are all
open with probability at least `e^{-β}`, and by positive association also under the condition that
one of their vertices is joined to the distance `n + 1`; then the lowest vertex is joined to the
distance `n`.

## Main results

* `LGT.SpaceTime.exists_reach_of_not_isCompatible`: a long connection.
* `LGT.SpaceTime.not_isCompatible_le`: the bound for the probability.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ} {Q : ℕ}

/-- **The elements of `F` are all open** with at least the probability `Π_{e ∈ F} a_e/(Q + a_e)`. -/
theorem sum_open_ge (ha : ∀ e, 0 < a e) (hK : ∀ e, (K e).index ≤ Q) (F : Finset E) :
    (∏ e ∈ F, a e / (Q + a e)) * eventWeight K a D (fun _ ↦ True) ≤
      eventWeight K a D fun O ↦ F ⊆ O := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F he ih =>
    have h0 := ha e
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hfree : IsFree (fun O ↦ F ⊆ O) e := fun O ↦ subset_insert_iff_of_notMem he
    have h1 := eventWeight_notMem_le_mul (D := D) ha hK hfree
    have h2 := eventWeight_split (K := K) (a := a) (D := D) (fun O ↦ F ⊆ O) fun O ↦ e ∈ O
    have h3 : eventWeight K a D (fun O ↦ insert e F ⊆ O) =
        eventWeight K a D fun O ↦ F ⊆ O ∧ e ∈ O := eventWeight_congr fun O ↦ by
      rw [insert_subset_iff, and_comm]
    rw [h3, prod_insert he, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    have h4 : (Q : ℝ) / (Q + a e) = 1 - a e / (Q + a e) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
    rw [h4] at h1
    linarith

end LGT.RandomCluster

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### Clusters that can be lifted -/

theorem ediv_add_one {M : ℕ} [NeZero M] (a : ℤ) :
    (a + 1) / (M : ℤ) = a / M + if ((a : ZMod M)) + 1 = 0 then 1 else 0 := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have h1 : ((a : ZMod M)) + 1 = 0 ↔ (M : ℤ) ∣ a + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  split_ifs with h
  · obtain ⟨c, hc⟩ := h1.1 h
    have h2 : a = (M - 1) + M * (c - 1) := by linarith
    rw [hc, Int.mul_ediv_cancel_left _ hM.ne', h2, Int.add_mul_ediv_left _ _ hM.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  · rw [add_zero]
    have h2 := Int.emod_add_mul_ediv a M
    have h3 := Int.emod_nonneg a hM.ne'
    have h4 := Int.emod_lt_of_pos a hM
    have h5 : a % M + 1 < M := by
      refine lt_of_le_of_ne h4 fun h5 ↦ h (h1.2 ⟨a / M + 1, ?_⟩)
      linarith
    have h6 : a + 1 = (a % M + 1) + M * (a / M) := by linarith
    rw [h6, Int.add_mul_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega) h5, zero_add]

theorem valMinAbs_add_one {M n : ℕ} [NeZero M] (hM : 2 * n < M) {a : ZMod M}
    (ha : a.valMinAbs.natAbs < n) : (a + 1).valMinAbs = a.valMinAbs + 1 := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_, ?_⟩
  · push_cast
    rfl
  all_goals omega

/-- A representative of each cluster, constant along all its open bonds. -/
theorem exists_cluster_base (O : Finset (Bond d M T)) :
    ∃ r : Vertex d M T → Vertex d M T, (∀ v, Reach ends O {r v} v) ∧
      ∀ v w, Reach ends O {v} w → r v = r w := by
  -- a vertex of every cluster
  let R : Setoid (Vertex d M T) :=
    ⟨fun x y ↦ Reach ends O {x} y, fun x ↦ .start (mem_singleton_self x),
      fun h ↦ reach_symm h (.start (mem_singleton_self _)), fun {x y z} h h' ↦ by
        have h1 := reach_symm h (.start (mem_singleton_self y))
        exact reach_symm (reach_symm h' (.start (mem_singleton_self z))) h⟩
  let r : Vertex d M T → Vertex d M T := fun v ↦ (Quotient.mk R v).out
  have hr : ∀ v, Reach ends O {r v} v := fun v ↦ Quotient.mk_out (s := R) v
  have hr' : ∀ v w, Reach ends O {v} w → r v = r w := fun v w h ↦
    congrArg Quotient.out (Quotient.sound (s := R) h)
  exact ⟨r, hr, hr'⟩

/-- **Clusters of small diameter** fit to every twist, with spins that are trivial at a distance of
at least `n` from the seam. -/
theorem exists_isTwisted (γ : Fin d → K) {O : Finset (Bond d M T)} {n : ℕ} {τ : ℝ}
    (hM : 2 * n < M) (hx : ∀ x, ¬Reach ends O (far (dist τ) x n) x) : ∃ g, IsTwisted γ O g ∧
      ∀ v : Vertex d M T, (∀ i, n ≤ (v.1 i).val ∧ (v.1 i).val + n ≤ M) → g v = 1 := by
  obtain ⟨r, hr, hr'⟩ := exists_cluster_base O
  have hlen : ∀ v i, ((v - r v).1 i).valMinAbs.natAbs < n := fun v i ↦ by
    have h1 : v ∉ far (dist τ) (r v) n := fun h1 ↦
      hx (r v) (reach_symm (hr v) (.start h1))
    rw [mem_far, dist_comm, dist, len, not_le] at h1
    have h2 := (le_max_left _ _).trans_lt h1
    exact lt_of_le_of_lt (le_sup (f := fun i ↦ ((v - r v).1 i).valMinAbs.natAbs) (mem_univ i))
      (Nat.cast_lt.1 h2)
  -- the number of the crossings of the seam
  let a : Vertex d M T → Fin d → ℤ := fun v i ↦ ((r v).1 i).val + ((v - r v).1 i).valMinAbs
  have ha : ∀ v i, ((a v i : ℤ) : ZMod M) = v.1 i := fun v i ↦ by
    simp only [a]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact add_sub_cancel ((r v).1 i) (v.1 i)
  refine ⟨fun v ↦ ∏ i, γ i ^ (a v i / M), ?_, fun v hv ↦ prod_eq_one fun i _ ↦ ?_⟩
  swap
  · -- far away from the seam
    have h1 : a v i = (v.1 i).val := by
      have h2 := hlen v i
      have h3 := ZMod.val_lt ((r v).1 i)
      have h4 := ZMod.val_lt (v.1 i)
      obtain ⟨h5, h6⟩ := hv i
      have h7 : ((a v i : ℤ) : ZMod M) = (((v.1 i).val : ℤ) : ZMod M) := by
        rw [ha, Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h7
      have h8 : a v i = ((r v).1 i).val + ((v - r v).1 i).valMinAbs := rfl
      have h9 : |(M : ℤ) * k| < M := by
        rw [← hk, abs_lt]
        constructor <;> omega
      have hM0 : (0 : ℤ) < M := by omega
      have h10 : k = 0 := by
        by_contra h11
        rw [abs_mul, abs_of_pos hM0] at h9
        nlinarith [Int.one_le_abs h11]
      rw [h10, mul_zero] at hk
      omega
    rw [h1, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ZMod.val_lt _), zpow_zero]
  rintro ⟨v, o⟩ he
  have h1 : r (v + step o) = r v := (hr' _ _ (.step (.start (mem_singleton_self v)) he
    (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl)))).symm
  have h2 : ∀ i, (v + step o - r v).1 i = (v - r v).1 i + (step o : Vertex d M T).1 i := fun i ↦ by
    simp only [Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply]
    ring
  rcases o with - | j
  · have h3 : a (v + step none) = a v := by
      funext i
      simp only [a, h1, h2]
      simp [step]
    simp only [twist, mul_one, h3]
  · have h3 : ∀ i, a (v + step (some j)) i = a v i + if i = j then 1 else 0 := fun i ↦ by
      simp only [a, h1, h2]
      by_cases hij : i = j
      · subst hij
        have h4 : (step (some i) : Vertex d M T).1 i = 1 := by simp [step]
        rw [h4, valMinAbs_add_one hM (hlen v i), ite_eq_left rfl, add_assoc]
      · have h4 : (step (some j) : Vertex d M T).1 i = 0 := by simp [step, hij]
        rw [h4, add_zero, ite_eq_right hij, add_zero]
    beta_reduce
    simp only [h3]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i ↦
      γ i ^ ((a v i + if i = j then 1 else 0) / (M : ℤ))) (mem_univ j)]
    have h4 : ∏ i ∈ univ.erase j, γ i ^ ((a v i + if i = j then 1 else 0) / (M : ℤ)) =
        ∏ i ∈ univ.erase j, γ i ^ (a v i / M) := prod_congr rfl fun i hi ↦ by
      rw [ite_eq_right (ne_of_mem_erase hi), add_zero]
    rw [h4, ite_eq_left rfl, ediv_add_one, ha, zpow_add]
    simp only [twist, spaceTwist]
    split_ifs
    · rw [zpow_one, mul_right_comm]
    · rw [zpow_zero, mul_one, mul_one]

/-- If the open bonds `O` are not compatible with the twist `γ` and `2n < M`, then some vertex is
joined by open bonds to a vertex at distance at least `n`. -/
theorem exists_reach_of_not_isCompatible {γ : Fin d → K} {O : Finset (Bond d M T)} {n : ℕ} {τ : ℝ}
    (hM : 2 * n < M) (h : ¬IsCompatible γ O) : ∃ x, Reach ends O (far (dist τ) x n) x := by
  by_contra! hx
  obtain ⟨g, hg, -⟩ := exists_isTwisted γ hM hx
  exact h ⟨g, hg⟩

/-! ### The probability of long clusters -/

/-- The mean of a finite sum of functions of the configuration is the sum of the means. -/
theorem mean_sum {E ι : Type*} [Fintype E] [DecidableEq E] {μ : Finset E → ℝ} (s : Finset ι)
    (f : ι → Finset E → ℝ) : mean μ (fun O ↦ ∑ i ∈ s, f i O) = ∑ i ∈ s, mean μ (f i) := by
  simp only [mean, sum_mul]
  rw [sum_comm, sum_div]

/-- A vertex and its translate by `i` time steps have distance at most `i/τ`, for `τ` time steps
in a unit of time. -/
theorem dist_time_le {τ : ℝ} (hτ : 0 < τ) (y : Fin d → ZMod M) (t : ZMod T) (i : ℕ) :
    dist τ ((y, t) : Vertex d M T) (y, t + i) ≤ i / τ := by
  have h1 : ((y, t + i) : Vertex d M T) - (y, t) = (0, (i : ZMod T)) := by
    refine Prod.ext (sub_self _) ?_
    simp
  rw [dist_comm, dist, h1, len]
  have h2 : (0 : ℝ) ≤ i / τ := by positivity
  have h3 : (univ.sup fun _ : Fin d ↦ (0 : ℕ)) = 0 := by simp
  refine max_le (by simpa [h3] using h2) (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hτ.le)
  change (i : ZMod T).valMinAbs.natAbs ≤ i
  rcases Nat.lt_or_ge T (2 * i) with h | h
  · have h2 := ZMod.natAbs_valMinAbs_le (i : ZMod T)
    omega
  · exact (natAbs_valMinAbs_natCast_le i h).le

/-- The `r` bonds in the direction of time starting at the vertices `(y, t), …, (y, t + r - 1)`. -/
def column (r : ℕ) (y : Fin d → ZMod M) (t : ZMod T) : Finset (Bond d M T) :=
  (range r).image fun i ↦ ((y, t + (i : ℕ)), none)

/-- If the bonds of a column are open and one of its vertices is joined to a set, so is the first
vertex of the column. -/
theorem reach_column_start {r : ℕ} {y : Fin d → ZMod M} {t : ZMod T} {O : Finset (Bond d M T)}
    (h : column r y t ⊆ O) {b : Finset (Vertex d M T)} {i : ℕ} (hi : i < r)
    (hr : Reach ends O b (y, t + i)) : Reach ends O b (y, t) := by
  induction i with
  | zero => simpa using hr
  | succ i ih =>
    refine ih (by omega) (hr.step (h (mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩))
      (mem_ends.2 (.inr ?_)) (mem_ends.2 (.inl rfl)))
    refine Prod.ext ?_ ?_
    · simp [step]
    · simp [step, add_assoc]

open scoped Classical in
/-- The `r` bonds of a column, which has the length of one unit of time, are all open with
probability at least `e^{-β}`. -/
theorem exp_neg_le_mean_column {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℕ} (hr : 0 < r)
    (y : Fin d → ZMod M) (t : ZMod T) :
    Real.exp (-β) ≤ mean (clusterWeight K ends (odds (Fintype.card K) α β r) ∅)
      fun O ↦ if column r y t ⊆ O then 1 else 0 := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hr0
  have hZ := eventWeight_true_pos (K := fun e : Bond d M T ↦ constOn K (ends e))
    (D := constOn K ∅) ha
  have h3 := sum_open_ge (K := fun e : Bond d M T ↦ constOn K (ends e)) (D := constOn K ∅)
    (Q := Nat.card K) ha (fun e ↦ index_constOn_le fun x hx ↦ mem_ends.1 hx) (column r y t)
  have h4 : mean (clusterWeight K ends (odds (Fintype.card K) α β r) ∅)
      (fun O ↦ if column r y t ⊆ O then 1 else 0) =
        RandomCluster.eventWeight (fun e : Bond d M T ↦ constOn K (ends e))
          (odds (Fintype.card K) α β r) (constOn K ∅) (fun O ↦ column r y t ⊆ O) /
            RandomCluster.eventWeight (fun e : Bond d M T ↦ constOn K (ends e))
              (odds (Fintype.card K) α β r) (constOn K ∅) fun _ ↦ True := by
    simp [clusterWeight, mean, RandomCluster.eventWeight, sum_filter]
  rw [h4, le_div_iff₀ hZ]
  refine (mul_le_mul_of_nonneg_right ?_ hZ.le).trans h3
  have h5 : ∀ e ∈ column (T := T) r y t, odds (Fintype.card K) α β r e /
      (Nat.card K + odds (Fintype.card K) α β r e) = (1 + β / r)⁻¹ := fun e he ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    simp only [odds, ite_true, Nat.card_eq_fintype_card]
    field_simp
    ring
  rw [prod_congr rfl h5, prod_const]
  have h6 : (column (T := T) r y t).card ≤ r := card_image_le.trans (card_range r).le
  have h7 : (0 : ℝ) < 1 + β / r := by positivity
  have h8 : (1 + β / r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (pow_le_pow_of_le_one (inv_nonneg.2 h7.le) h8 h6)
  rw [inv_pow, Real.exp_neg]
  refine inv_anti₀ (pow_pos h7 r) ?_
  have h9 := pow_le_pow_left₀ h7.le (add_comm (1 : ℝ) _ ▸ Real.add_one_le_exp (β / r)) r
  refine h9.trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

open scoped Classical in
/-- The probability that some vertex of a column of length one is joined to the distance `n + 1`
is at most `e^β` times the probability that its lowest vertex is joined to the distance `n`, with
a wired boundary at the distance `2n`. -/
theorem mean_column_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℕ} (hr : 0 < r)
    (y : Fin d → ZMod M) (t : ZMod T) (n : ℕ) :
    mean (clusterWeight K ends (odds (Fintype.card K) α β r) ∅) (fun O ↦ if ∃ i < r,
        Reach ends O (far (dist (r : ℝ)) ((y, t + (i : ℕ)) : Vertex d M T) (n + 1))
          (y, t + (i : ℕ)) then 1 else 0) ≤
      Real.exp β * radiusProb K ends (dist (r : ℝ)) (odds (Fintype.card K) α β r) n
        ((y, t) : Vertex d M T) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hr0
  set μ := clusterWeight K ends (odds (d := d) (M := M) (T := T) (Fintype.card K) α β r) ∅ with hμ
  have hpos : ∀ O, 0 < μ O := clusterWeight_pos ha ∅
  have hm : IsMonotoneWeight μ := isMonotoneWeight_weight _ _ ha
  set f : Finset (Bond d M T) → ℝ := fun O ↦ if ∃ i < r,
    Reach ends O (far (dist (r : ℝ)) ((y, t + (i : ℕ)) : Vertex d M T) (n + 1))
      (y, t + (i : ℕ)) then 1 else 0 with hf
  set g : Finset (Bond d M T) → ℝ := fun O ↦ if column r y t ⊆ O then 1 else 0 with hg
  have hfm : Monotone f := fun O O' h ↦ by
    simp only [hf]
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨i, hi, h1⟩ := h1
      exact (h2 ⟨i, hi, h1.mono h⟩).elim
    · exact zero_le_one
    · exact le_rfl
  have hgm : Monotone g := fun O O' h ↦ by
    simp only [hg]
    split_ifs with h1 h2
    exacts [le_rfl, (h2 (h1.trans h)).elim, zero_le_one, le_rfl]
  have hf0 : 0 ≤ mean μ f := (mean_mem_Icc hpos (fun O ↦ by
    simp only [hf]; split_ifs <;> norm_num) fun O ↦ by simp only [hf]; split_ifs <;> norm_num).1
  -- positive association
  have h1 := cov_nonneg hm hfm hgm
  rw [cov, sub_nonneg] at h1
  have h2 : Real.exp (-β) ≤ mean μ g := exp_neg_le_mean_column hα hβ hr y t
  -- the lowest vertex
  have h3 : mean μ (fun O ↦ f O * g O) ≤
      radiusProb K ends (dist (r : ℝ)) (odds (Fintype.card K) α β r) n ((y, t) : Vertex d M T) := by
    refine (mean_mono hpos fun O ↦ ?_).trans (mean_le_mean ha
      (empty_subset (far (dist (r : ℝ)) ((y, t) : Vertex d M T) (2 * n)))
      (reach_nonneg (S := ends) (far (dist (r : ℝ)) ((y, t) : Vertex d M T) n) (y, t))
      (monotone_reach _ _))
    simp only [hf, hg]
    by_cases h4 : column r y t ⊆ O
    · rw [ite_eq_left h4, mul_one]
      split_ifs with h5 h6
      · exact le_rfl
      · obtain ⟨i, hi, h5⟩ := h5
        refine (h6 (Reach.mono_start (fun w hw ↦ ?_) (reach_column_start h4 hi h5))).elim
        rw [mem_far] at hw ⊢
        have h7 := dist_triangle hr0 ((y, t + (i : ℕ)) : Vertex d M T) (y, t) w
        have h8 := dist_time_le hr0 y t i
        have h9 : (i : ℝ) / r ≤ 1 := (div_le_one hr0).2 (Nat.cast_le.2 hi.le)
        rw [dist_comm] at h8
        push_cast at hw
        linarith
      · exact zero_le_one
      · exact le_rfl
    · rw [ite_eq_right h4, mul_zero]
      split_ifs <;> norm_num
  have h4 : mean μ f * Real.exp (-β) ≤ radiusProb K ends (dist (r : ℝ))
      (odds (Fintype.card K) α β r) n ((y, t) : Vertex d M T) :=
    (mul_le_mul_of_nonneg_left h2 hf0).trans (h1.trans h3)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos β)] at h4
  linarith

open scoped Classical in
/-- If every vertex is joined to the distance `n`, with a wired boundary at the distance `2n`,
with probability at most `θ`, then the probability that any vertex of the torus with `k r` time
steps is joined to the distance `n + 1` is at most `M^d k e^β θ`, uniformly in `r`. -/
theorem exists_reach_le {k r : ℕ} [NeZero (k * r)] {α β θ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hr : 0 < r) {n : ℕ}
    (hθ : ∀ x : Vertex d M (k * r), radiusProb K ends (dist (r : ℝ))
      (odds (Fintype.card K) α β r) n x ≤ θ) :
    mean (clusterWeight K ends (odds (d := d) (M := M) (T := k * r) (Fintype.card K) α β r) ∅)
      (fun O ↦ if ∃ x, Reach ends O (far (dist (r : ℝ)) x (n + 1)) x then 1 else 0) ≤
        M ^ d * k * (Real.exp β * θ) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have ha := odds_pos (d := d) (M := M) (T := k * r) hq hα hβ hr0
  set f : (Fin d → ZMod M) × ℕ → Finset (Bond d M (k * r)) → ℝ := fun p O ↦ if ∃ i < r,
    Reach ends O (far (dist (r : ℝ)) ((p.1, ((p.2 * r : ℕ) : ZMod (k * r)) + (i : ℕ)) :
      Vertex d M (k * r)) (n + 1)) (p.1, ((p.2 * r : ℕ) : ZMod (k * r)) + (i : ℕ))
        then 1 else 0 with hf
  have h1 : ∀ O,
      (if ∃ x, Reach ends O (far (dist (r : ℝ)) x (n + 1)) x then (1 : ℝ) else 0) ≤
        ∑ p ∈ univ ×ˢ range k, f p O :=
    fun O ↦ by
      have h0 : ∀ p, 0 ≤ f p O := fun p ↦ by simp only [hf]; split_ifs <;> norm_num
      split_ifs with h
      swap
      · exact sum_nonneg fun p _ ↦ h0 p
      · obtain ⟨⟨y, t⟩, hx⟩ := h
        have h2 : t.val / r < k := Nat.div_lt_of_lt_mul ((ZMod.val_lt t).trans_eq (mul_comm k r))
        have h3 : ((t.val / r * r : ℕ) : ZMod (k * r)) + ((t.val % r : ℕ) : ZMod (k * r)) = t := by
          rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p ↦ f p O) (a := (y, t.val / r))
          (fun p _ ↦ h0 p)
          (mem_product.2 ⟨mem_univ y, mem_range.2 h2⟩))
        simp only [hf]
        rw [ite_eq_left]
        refine ⟨t.val % r, Nat.mod_lt _ hr, ?_⟩
        rw [h3]
        exact hx
  refine (mean_mono (clusterWeight_pos ha ∅) h1).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp β * θ) fun p _ ↦
    (mean_column_le hα hβ hr p.1 _ n).trans
      (mul_le_mul_of_nonneg_left (hθ _) (Real.exp_pos β).le)).trans (le_of_eq ?_)
  rw [card_product, card_range, nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast
  ring

open scoped Classical in
/-- Let `2(n + 1) < M`, and let every vertex be joined to the distance `n`, with a wired boundary
at the distance `2n`, with probability at most `θ`. Then the probability that the clusters are not
compatible with the twist `γ` is at most `M^d k e^β θ` on the torus with `k r` time steps,
uniformly in `r`. -/
theorem not_isCompatible_le {k r : ℕ} [NeZero (k * r)] (γ : Fin d → K) {α β θ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hr : 0 < r) {n : ℕ} (hM : 2 * (n + 1) < M)
    (hθ : ∀ x : Vertex d M (k * r), radiusProb K ends (dist (r : ℝ))
      (odds (Fintype.card K) α β r) n x ≤ θ) :
    mean (clusterWeight K ends (odds (d := d) (M := M) (T := k * r) (Fintype.card K) α β r) ∅)
      (fun O ↦ if IsCompatible γ O then 0 else 1) ≤ M ^ d * k * (Real.exp β * θ) := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  refine (mean_mono (clusterWeight_pos (odds_pos hq hα hβ (Nat.cast_pos.2 hr)) ∅) fun O ↦ ?_).trans
    (exists_reach_le (K := K) hα hβ hr hθ)
  split_ifs with h1 h2 h2
  exacts [zero_le_one, le_rfl, le_rfl, (h2 (exists_reach_of_not_isCompatible hM h1)).elim]

end LGT.SpaceTime

end
