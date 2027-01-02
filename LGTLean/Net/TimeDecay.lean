/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterBounds
import LGTLean.Net.CoverPaths
import LGTLean.Net.Elementary

/-!
# Decay in space implies that there are no long connections in time

The random clusters on the torus `(ℤ/M)^d × ℤ/T` in space and time, `τ` time steps in a unit of
time. Suppose that `0` is joined to a point with a coordinate `x_i` in space with a probability of
at most `θ(|x_i|)`, for all times. Then (`LGT.SpaceTime.prob_far_le`) the probability that `0` is
joined to the distance `n + 1` is at most

`2 Σ_{W < k ≤ n} (2k + 1)^d θ(k) + (1 - δ)^J + 2 d (2n + 1)^d (2J + 1) α θ(n)`,

for all `W, J ≤ n`, where `δ > 0` depends on `W`, `d` and the couplings only
(`LGT.SpaceTime.cutConst`), not on `τ`, `n` and `J`. So it is small if `θ` decays exponentially.

*Proof.* Consider the cluster of `0` in the box `|x_i| ≤ n`, `|s| ≤ j` (in units of time). Up to the
first sum it meets the times `±j` only at points with `|x_i| ≤ W`. The bonds between the times `j`
and `j + 1` do not enter in this. Whatever the others are, the lines in time through the points with
`|x_i| ≤ W` are cut there, and no bond in space touches them, with a probability of at least `δ`.
Then the cluster does not reach the times `±(j + 1)` in the larger box. So the probability `p_j` to
reach the times `±j` satisfies `p_{j+1} ≤ p_j - δ (p_j - ε)`. The last term is for the paths that
leave the box through the sides.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

/-- **Many cuts.** Disjoint sets of bonds each contain a closed bond with at least the probability
for independent bonds, given an event that does not depend on them. -/
theorem sum_cuts_ge (ha : ∀ e, 0 < a e) {P : Finset E → Prop} {ι : Type*} [DecidableEq ι]
    (F : ι → Finset E) (C : Finset ι) (hF : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (F c) (F c'))
    (hP : ∀ c ∈ C, ∀ e ∈ F c, IsFree P e) :
    (∏ c ∈ C, (1 - ∏ e ∈ F c, a e / (1 + a e))) * eventWeight K a D P ≤
      eventWeight K a D fun O ↦ P O ∧ ∀ c ∈ C, ¬F c ⊆ O := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    have ih := ih (fun c₁ h₁ c₂ h₂ ↦ hF c₁ (mem_insert_of_mem h₁) c₂ (mem_insert_of_mem h₂))
      fun c' h' ↦ hP c' (mem_insert_of_mem h')
    set Q : Finset E → Prop := fun O ↦ P O ∧ ∀ c ∈ C, ¬F c ⊆ O with hQ
    have hle : ∏ e ∈ F c, a e / (1 + a e) ≤ 1 :=
      prod_le_one₀ (fun e _ ↦ div_nonneg (ha e).le (by linarith [ha e])) fun e _ ↦
        (div_le_one (by linarith [ha e])).2 (by linarith)
    have hfree : ∀ e ∈ F c, IsFree Q e := fun e he O ↦ by
      refine and_congr (hP c (mem_insert_self c C) e he O) (forall₂_congr fun c' h' ↦ not_congr ?_)
      have h1 : e ∉ F c' := disjoint_left.1 (hF c (mem_insert_self c C) c' (mem_insert_of_mem h')
        fun h ↦ hc (h ▸ h')) he
      exact subset_insert_iff_of_notMem h1
    have h1 := sum_open_le (K := K) (D := D) ha (F c) hfree
    have h2 := eventWeight_split (K := K) (a := a) (D := D) Q fun O ↦ F c ⊆ O
    have h3 : eventWeight K a D (fun O ↦ Q O ∧ ¬F c ⊆ O) =
        eventWeight K a D fun O ↦ P O ∧ ∀ c' ∈ insert c C, ¬F c' ⊆ O :=
      eventWeight_congr fun O ↦ by
        simp only [hQ, mem_insert, forall_eq_or_imp]
        tauto
    rw [prod_insert hc, mul_assoc, ← h3]
    have h4 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hle)
    linarith

/-- The sum over a finite family of events. -/
theorem eventWeight_exists_le (ha : ∀ e, 0 < a e) {ι : Type*} (C : Finset ι)
    (P : ι → Finset E → Prop) : eventWeight K a D (fun O ↦ ∃ c ∈ C, P c O) ≤
      ∑ c ∈ C, eventWeight K a D (P c) := by
  classical
  simp only [eventWeight, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun O _ ↦ ?_
  have h0 : ∀ c ∈ C, 0 ≤ if P c O then weight K a D O else 0 := fun c _ ↦ by
    split_ifs
    exacts [(weight_pos ha O).le, le_rfl]
  split_ifs with h
  · obtain ⟨c, hc, h⟩ := h
    refine le_trans (le_of_eq ?_) (single_le_sum h0 hc)
    rw [ite_eq_left h]
  · exact sum_nonneg h0

end LGT.RandomCluster

namespace LGT.SpaceTime

variable {d M T : ℕ}

/-! ### Paths in boxes -/

/-- The box with the coordinates at most `n` in space and `h` in time. -/
def box (d n h : ℕ) : Set (Point d) := {z | (∀ i, (z.1 i).natAbs ≤ n) ∧ z.2.natAbs ≤ h}

theorem zero_mem_box (n h : ℕ) : (0 : Point d) ∈ box d n h :=
  ⟨fun _ ↦ Nat.zero_le n, Nat.zero_le h⟩

/-- **The first exit** of a path from a set. -/
theorem Joined.exists_exit {O : Finset (Bond d M T)} {S S' : Set (Point d)} {x z : Point d}
    (h : Joined O S' x z) (hx : x ∈ S) (hz : z ∉ S) :
    ∃ y y', Joined O S x y ∧ Adj O y y' ∧ y' ∉ S ∧ y' ∈ S' := by
  by_contra! hcon
  have key : ∀ z, Joined O S' x z → Joined O S x z := fun z h ↦ by
    induction h with
    | start _ => exact .start hx
    | step _ h1 h2 ih => exact ih.step h1 (by_contra fun h3 ↦ hcon _ _ ih h1 h3 h2)
  exact hz (key z h).mem

/-- Bonds that do not lift to `S` have no effect on the paths in `S`. -/
theorem joined_insert_iff {O : Finset (Bond d M T)} {S : Set (Point d)} {x z : Point d}
    {e : Bond d M T} (he : ∀ y o, y ∈ S → y + pointStep o ∈ S → ((toTorus y, o) : Bond d M T) ≠ e) :
    Joined (insert e O) S x z ↔ Joined O S x z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (subset_insert _ _) subset_rfl⟩
  induction h with
  | start h => exact .start h
  | step h1 h2 h3 ih =>
    refine ih.step ?_ h3
    obtain ⟨o, ⟨rfl, h4⟩ | ⟨rfl, h4⟩⟩ := h2
    · exact ⟨o, .inl ⟨rfl, (mem_insert.1 h4).resolve_left (he _ o h1.mem h3)⟩⟩
    · exact ⟨o, .inr ⟨rfl, (mem_insert.1 h4).resolve_left (he _ o h3 h1.mem)⟩⟩

/-- Small integers are determined by their classes. -/
theorem eq_of_cast_eq {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) (hN : a.natAbs + b.natAbs < N) :
    a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).1 h
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  omega

/-! ### The cuts -/

/-- The bond in time between the times `s` and `s + 1`, or `-s` and `-(s + 1)`. -/
def timeBond (ς : Bool) (x : Fin d → ℤ) (s : ℕ) : Bond d M T :=
  (toTorus (x, if ς then (s : ℤ) else -(s + 1 : ℤ)), none)

/-- The bonds in time over `x` between the times `h` and `h + τ`, or their reflections. -/
def timeLine (τ h : ℕ) (p : Bool × (Fin d → ℤ)) : Finset (Bond d M T) :=
  (range τ).image fun s ↦ timeBond p.1 p.2 (h + s)

/-- The points in space with coordinates at most `W`. -/
def cube (d W : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Icc (-(W : ℤ)) W

theorem mem_cube {W : ℕ} {x : Fin d → ℤ} : x ∈ cube d W ↔ ∀ i, (x i).natAbs ≤ W := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc]
  exact forall_congr' fun i ↦ by omega

theorem card_cube (W : ℕ) : (cube d W).card = (2 * W + 1) ^ d := by
  rw [cube, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- The bonds in space near the cube `W` at the times `h + 1, …, h + τ`, and the reflections. -/
def sideBonds (d M T τ h W : ℕ) : Finset (Bond d M T) :=
  ((univ : Finset (Bool × Fin d)) ×ˢ (cube d (W + 1) ×ˢ range τ)).image fun p ↦
    (toTorus (p.2.1, intSign p.1.1 * (h + p.2.2 + 1 : ℕ)), some p.1.2)

theorem card_sideBonds_le (τ h W : ℕ) :
    (sideBonds d M T τ h W).card ≤ 2 * d * ((2 * W + 3) ^ d * τ) := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, card_cube, card_range, show 2 * (W + 1) + 1 = 2 * W + 3 by ring]

/-- The two kinds of steps. -/
theorem Adj.cases {O : Finset (Bond d M T)} {y z : Point d} (h : Adj O y z) :
    (z.1 = y.1 ∧ (z.2 = y.2 + 1 ∨ z.2 = y.2 - 1)) ∨ (z.2 = y.2 ∧ ∃ (i : Fin d) (w : Fin d → ℤ),
      ((toTorus (w, y.2), some i) : Bond d M T) ∈ O ∧ (∀ j, (w j).natAbs ≤ (y.1 j).natAbs + 1) ∧
        (z.1 = y.1 + Pi.single i 1 ∧ w = y.1 ∨ y.1 = z.1 + Pi.single i 1 ∧ w = z.1)) := by
  obtain ⟨o, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · rcases o with - | i
    · left
      simp [pointStep]
    · right
      refine ⟨by simp [pointStep], i, y.1, h, fun j ↦ Nat.le_succ _, .inl ⟨rfl, rfl⟩⟩
  · rcases o with - | i
    · left
      simp [pointStep]
    · right
      refine ⟨by simp [pointStep], i, z.1, by simpa [pointStep] using h, fun j ↦ ?_,
        .inr ⟨rfl, rfl⟩⟩
      by_cases hj : j = i
      · subst hj
        simp [pointStep]
        omega
      · simp [pointStep, hj]

/-- **The cluster stops at the cuts.** If the cluster of `0` in the box of height `h` meets the
times `±h` only over the cube `W`, the bonds in space near this cube are closed at the next times
up to `h + τ`, and every line in time over the cube is cut there, then the cluster does not reach
the times `±(h + τ)`. -/
theorem not_joined_of_cuts {O : Finset (Bond d M T)} {n h τ W : ℕ} (hτ : 0 < τ)
    (hW : ∀ z : Point d, z.2.natAbs = h → Joined O (box d n h) 0 z → z.1 ∈ cube d W)
    (hside : Disjoint (sideBonds d M T τ h W) O)
    (hcut : ∀ p ∈ (univ : Finset Bool) ×ˢ cube d W, ¬timeLine τ h p ⊆ O) {z : Point d}
    (hz : z.2.natAbs = h + τ) : ¬Joined O (box d n (h + τ)) 0 z := by
  -- the points of the cluster
  set U : Point d → Prop := fun z ↦ Joined O (box d n h) 0 z ∨
    ∃ (ς : Bool) (s : ℕ), z.1 ∈ cube d W ∧ s < τ ∧ z.2 = intSign ς * (h + s + 1 : ℕ) ∧
      Joined O (box d n h) 0 (z.1, intSign ς * h) ∧ ∀ s' ≤ s, timeBond ς z.1 (h + s') ∈ O with hU
  have hsg : ∀ ς, intSign ς = 1 ∨ intSign ς = -1 := fun ς ↦ by cases ς <;> simp [intSign]
  have hsgabs : ∀ ς (a : ℕ), (intSign ς * a).natAbs = a := fun ς a ↦ by
    rcases hsg ς with h | h <;> rw [h] <;> omega
  -- the bonds in time
  have htime : ∀ (ς : Bool) (x : Fin d → ℤ) (s : ℕ) (w : Point d), Adj O (x, intSign ς * s) w →
      w.1 = x → w.2 = intSign ς * (s + 1 : ℕ) → timeBond ς x s ∈ O := fun ς x s w hw h1 h2 ↦ by
    obtain ⟨w₁, w₂⟩ := w
    dsimp only at h1 h2
    subst h1 h2
    obtain ⟨o, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := hw
    · rcases o with - | i
      · have h5 := congrArg Prod.snd h3
        simp only [pointStep, Prod.snd_add] at h5
        cases ς
        · simp only [intSign] at h5
          simp at h5
          omega
        · simpa [timeBond, intSign] using h4
      · have h5 := congrFun (congrArg Prod.fst h3) i
        simp [pointStep] at h5
    · rcases o with - | i
      · have h5 := congrArg Prod.snd h3
        simp only [pointStep, Prod.snd_add] at h5
        cases ς
        · simpa [timeBond, intSign] using h4
        · simp only [intSign] at h5
          simp at h5
          omega
      · have h5 := congrFun (congrArg Prod.fst h3) i
        simp [pointStep] at h5
  -- a line that is not cut
  have hlt : ∀ (ς : Bool) (x : Fin d → ℤ) (s : ℕ), x ∈ cube d W → s < τ →
      (∀ s' ≤ s, timeBond ς x (h + s') ∈ O) → s + 1 < τ := fun ς x s hx hs ho ↦ by
    by_contra h1
    refine hcut (ς, x) (mem_product.2 ⟨mem_univ _, hx⟩) fun e he ↦ ?_
    obtain ⟨s', hs', rfl⟩ := mem_image.1 he
    exact ho s' (by have := mem_range.1 hs'; omega)
  have hstep : ∀ y z, U y → Adj O y z → z ∈ box d n (h + τ) → U z := fun y z hy hyz hz ↦ by
    rcases hy with hy | ⟨ς, s, hx, hs, hy2, hy, ho⟩
    · by_cases h1 : z ∈ box d n h
      · exact .inl (hy.step hyz h1)
      have h2 : h < z.2.natAbs := by
        by_contra h2
        exact h1 ⟨hz.1, not_lt.1 h2⟩
      have h3 := hy.mem.2
      rcases hyz.cases with ⟨h4, h5⟩ | ⟨h4, -⟩
      · obtain ⟨ς, h6, h7⟩ : ∃ ς, y.2 = intSign ς * h ∧ z.2 = intSign ς * (h + 1 : ℕ) := by
          rcases h5 with h5 | h5
          · exact ⟨true, by simp only [intSign, ite_true]; omega, by
                              simp only [intSign, ite_true]; omega⟩
          · exact ⟨false, by simp only [intSign, Bool.false_eq_true, ite_false]; omega,
              by simp only [intSign, Bool.false_eq_true, ite_false]; omega⟩
        have h8 : y = (y.1, intSign ς * (h : ℤ)) := Prod.ext rfl h6
        have h9 : z = (y.1, intSign ς * ((h + 1 : ℕ) : ℤ)) := Prod.ext h4 h7
        refine .inr ⟨ς, 0, ?_, hτ, h7, ?_, fun s' hs' ↦ ?_⟩
        · rw [h4]
          exact hW y (by rw [h6, hsgabs]) hy
        · rw [h4, ← h8]
          exact hy
        · rw [Nat.le_zero.1 hs', add_zero, h4]
          exact htime ς y.1 h z (h8 ▸ hyz) h4 h7
      · rw [h4] at h2
        omega
    · have hs' := hlt ς y.1 s hx hs ho
      have h8 : y = (y.1, intSign ς * ((h + s + 1 : ℕ) : ℤ)) := Prod.ext rfl hy2
      rcases hyz.cases with ⟨h4, h5⟩ | ⟨h4, i, w, h5, h6, -⟩
      · have h7 : z.2 = intSign ς * (h + (s + 1) + 1 : ℕ) ∨ z.2 = intSign ς * (h + s : ℕ) := by
          rw [hy2] at h5
          rcases hsg ς with h9 | h9 <;> rw [h9] at h5 ⊢ <;> omega
        rcases h7 with h7 | h7
        · refine .inr ⟨ς, s + 1, h4 ▸ hx, hs', h7, h4 ▸ hy, fun s₁ hs₁ ↦ ?_⟩
          rcases Nat.lt_or_ge s s₁ with h9 | h9
          · obtain rfl : s₁ = s + 1 := by omega
            rw [h4]
            exact htime ς y.1 (h + s + 1) z (h8 ▸ hyz) h4 h7
          · rw [h4]
            exact ho s₁ h9
        · rcases Nat.eq_zero_or_pos s with rfl | h9
          · left
            have h10 : z = (y.1, intSign ς * (h : ℤ)) := Prod.ext h4 (by rw [h7, add_zero])
            rw [h10]
            exact hy
          · refine .inr ⟨ς, s - 1, h4 ▸ hx, by omega, ?_, h4 ▸ hy, fun s₁ hs₁ ↦ ?_⟩
            · rw [h7]
              congr 2
              omega
            · rw [h4]
              exact ho s₁ (by omega)
      · refine (disjoint_left.1 hside (mem_image.2 ⟨((ς, i), (w, s)), ?_, ?_⟩) h5).elim
        · simp only [mem_product, mem_univ, true_and, mem_range]
          exact ⟨mem_cube.2 fun j ↦ (h6 j).trans (Nat.succ_le_succ (mem_cube.1 hx j)), hs⟩
        · rw [hy2]
  intro hcon
  have hall : ∀ z, Joined O (box d n (h + τ)) 0 z → U z := fun z hz ↦ by
    induction hz with
    | start _ => exact .inl (.start (zero_mem_box n h))
    | step _ h1 h2 ih => exact hstep _ _ ih h1 h2
  rcases hall z hcon with h1 | ⟨ς, s, hx, hs, h2, -, ho⟩
  · have := h1.mem.2
    omega
  · have h3 := hlt ς z.1 s hx hs ho
    rw [h2, hsgabs] at hz
    omega

/-! ### The bonds of the cuts -/

/-- The bonds of the cuts have no lift in the box. -/
theorem ne_timeBond {n h τ : ℕ} (hT : 2 * (h + τ) < T) {ς : Bool} {x : Fin d → ℤ} {s : ℕ}
    (hs : s < τ) (y : Point d) (o : Option (Fin d)) (hy : y ∈ box d n h)
    (hy' : y + pointStep o ∈ box d n h) :
    ((toTorus y, o) : Bond d M T) ≠ timeBond ς x (h + s) := fun he ↦ by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  have h2 : o = none := h2
  subst h2
  have h3 := congrArg Prod.snd h1
  have h4 := hy.2
  have h5 : (y.2 + 1).natAbs ≤ h := hy'.2
  have h6 := eq_of_cast_eq h3 (by
    dsimp only
    split_ifs <;> omega)
  dsimp only at h6
  split_ifs at h6 <;> omega

theorem ne_sideBond {n h τ : ℕ} (hT : 2 * (h + τ) < T) {ς : Bool} {x : Fin d → ℤ} {s : ℕ}
    (hs : s < τ) (i : Fin d) (y : Point d) (o : Option (Fin d)) (hy : y ∈ box d n h) :
    ((toTorus y, o) : Bond d M T) ≠ (toTorus (x, intSign ς * (h + s + 1 : ℕ)), some i) :=
  fun he ↦ by
  have h3 := congrArg Prod.snd (Prod.ext_iff.1 he).1
  have h4 := hy.2
  cases ς
  · have h6 := eq_of_cast_eq h3 (by simp only [intSign, Bool.false_eq_true, ite_false]; omega)
    simp only [intSign, Bool.false_eq_true, ite_false] at h6
    omega
  · have h6 := eq_of_cast_eq h3 (by simp only [intSign, ite_true]; omega)
    simp only [intSign, ite_true] at h6
    omega

/-- The lines are disjoint. -/
theorem disjoint_timeLine {h τ W : ℕ} (hT : 2 * (h + τ) < T) (hM : 2 * W < M)
    {p p' : Bool × (Fin d → ℤ)} (hp : p.2 ∈ cube d W) (hp' : p'.2 ∈ cube d W) (hne : p ≠ p') :
    Disjoint (timeLine τ h p : Finset (Bond d M T)) (timeLine τ h p') := by
  refine disjoint_left.2 fun e he he' ↦ hne ?_
  obtain ⟨s, hs, rfl⟩ := mem_image.1 he
  obtain ⟨s', hs', h1⟩ := mem_image.1 he'
  have hs := mem_range.1 hs
  have hs' := mem_range.1 hs'
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h2
  have h4 := congrArg Prod.fst h2
  obtain ⟨ς, x⟩ := p
  obtain ⟨ς', x'⟩ := p'
  have h5 := eq_of_cast_eq h3 (by dsimp only; split_ifs <;> omega)
  dsimp only at h5
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · cases ς <;> cases ς' <;> first | rfl | (simp at h5; omega)
  · refine (eq_of_cast_eq (congrFun h4 i) ?_).symm
    have h6 := mem_cube.1 hp i
    have h7 := mem_cube.1 hp' i
    dsimp only at h6 h7 ⊢
    omega

/-! ### Probabilities -/

variable [NeZero M] [NeZero T] {K : Type*} [CommGroup K] [Finite K]

/-- The lower bound for the probability of the cuts. -/
def cutConst (d W : ℕ) (q α β : ℝ) : ℝ :=
  (β / (q + β)) ^ (2 * (2 * W + 1) ^ d) * Real.exp (-(2 * d * (2 * W + 3) ^ d * α))

theorem cutConst_pos {q α β : ℝ} (hq : 0 < q) (hβ : 0 < β) (W : ℕ) :
    0 < cutConst d W q α β := by unfold cutConst; positivity

theorem cutConst_le_one {q α β : ℝ} (hq : 0 < q) (hα : 0 ≤ α) (hβ : 0 < β) (W : ℕ) :
    cutConst d W q α β ≤ 1 := by
  have h1 : (β / (q + β)) ^ (2 * (2 * W + 1) ^ d) ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have h2 : Real.exp (-(2 * d * (2 * W + 3) ^ d * α)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)

variable (K) in
/-- The weight of an event for the random clusters on the torus. -/
abbrev clusterMass (q α β τ : ℝ) (P : Finset (Bond d M T) → Prop) : ℝ :=
  LGT.RandomCluster.eventWeight (fun e ↦ constOn K (ends e)) (odds q α β τ) (constOn K ∅) P

theorem prob_eq_div (q α β τ : ℝ) (P : Finset (Bond d M T) → Prop) : prob K q α β τ P =
    clusterMass K q α β τ P / clusterMass (d := d) (M := M) (T := T) K q α β τ fun _ ↦ True := by
  classical
  rw [← mean_event, prob]
  rfl

section Bounds

variable {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hτ : 0 < τ)

include hq hα hβ hτ

/-- The probability that a line of the length `τ` in time is open, for independent bonds. -/
theorem prod_timeLine_le (h : ℕ) (hT : 2 * (h + τ) < T) (p : Bool × (Fin d → ℤ)) :
    β / (q + β) ≤ 1 - ∏ e ∈ (timeLine τ h p : Finset (Bond d M T)),
      odds q α β τ e / (1 + odds q α β τ e) := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have hcard : (timeLine τ h p : Finset (Bond d M T)).card = τ := by
    rw [timeLine, card_image_of_injOn, card_range]
    intro s hs s' hs' h1
    have hs := mem_range.1 (mem_coe.1 hs)
    have hs' := mem_range.1 (mem_coe.1 hs')
    have h2 := eq_of_cast_eq (congrArg Prod.snd (congrArg Prod.fst h1))
      (by dsimp only; split_ifs <;> omega)
    dsimp only at h2
    split_ifs at h2 <;> omega
  have h4 : ∀ e ∈ (timeLine τ h p : Finset (Bond d M T)),
      odds q α β τ e / (1 + odds q α β τ e) = (1 + β / (q * τ))⁻¹ := fun e he ↦ by
    obtain ⟨s, -, rfl⟩ := mem_image.1 he
    have h3 : odds q α β τ (timeBond p.1 p.2 (h + s) : Bond d M T) = q * τ / β := ite_eq_left rfl
    rw [h3]
    field_simp
    ring
  rw [prod_congr rfl h4, prod_const, hcard, inv_pow]
  have h5 := one_add_mul_le_pow (show (-2 : ℝ) ≤ β / (q * τ) by
    have : 0 < β / (q * τ) := by positivity
    linarith) τ
  have h6 : (q + β) / q ≤ (1 + β / (q * τ)) ^ τ := by
    refine le_trans (le_of_eq ?_) h5
    field_simp
  have h7 : ((1 + β / (q * τ)) ^ τ)⁻¹ ≤ q / (q + β) := by
    refine (inv_anti₀ (by positivity) h6).trans (le_of_eq ?_)
    rw [inv_div]
  have h8 : 1 - q / (q + β) = β / (q + β) := by field_simp; ring
  linarith

/-- **The cuts have a positive probability, whatever is known about the other bonds**, uniformly in
the number of time steps. -/
theorem eventWeight_cuts_ge {h W : ℕ} (hT : 2 * (h + τ) < T) (hM : 2 * W < M)
    {P : Finset (Bond d M T) → Prop}
    (hPt : ∀ (ς : Bool) (x : Fin d → ℤ) (s : ℕ), s < τ → IsFree P (timeBond ς x (h + s)))
    (hPs : ∀ (ς : Bool) (x : Fin d → ℤ) (s : ℕ) (i : Fin d), s < τ →
      IsFree P (toTorus (x, intSign ς * (h + s + 1 : ℕ)), some i)) :
    cutConst d W q α β * clusterMass K q α β τ P ≤ clusterMass K q α β τ fun O ↦
        (P O ∧ Disjoint (sideBonds d M T τ h W) O) ∧
          ∀ p ∈ (univ : Finset Bool) ×ˢ cube d W, ¬timeLine τ h p ⊆ O := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ0
  have h1 := sum_closed_ge (K := fun e : Bond d M T ↦ constOn K (ends e)) (D := constOn K ∅) ha
    (sideBonds d M T τ h W) (P := P) fun e he ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 he
      simp only [mem_product, mem_univ, true_and, mem_range] at hp
      exact hPs _ _ _ _ hp.2
  have hnone : ∀ p, ∀ e ∈ (timeLine τ h p : Finset (Bond d M T)), e.2 = none := fun p e he ↦ by
    obtain ⟨s, -, rfl⟩ := mem_image.1 he
    rfl
  have hsome : ∀ e ∈ sideBonds d M T τ h W, e.2 ≠ none := fun e he ↦ by
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    exact Option.some_ne_none _
  have h2 := sum_cuts_ge (K := fun e : Bond d M T ↦ constOn K (ends e)) (D := constOn K ∅) ha
    (P := fun O ↦ P O ∧ Disjoint (sideBonds d M T τ h W) O) (timeLine τ h)
    ((univ : Finset Bool) ×ˢ cube d W) (fun p hp p' hp' hne ↦
      disjoint_timeLine hT hM (mem_product.1 hp).2 (mem_product.1 hp').2 hne) fun p _ e he O ↦ by
      refine and_congr ?_ ?_
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 he
        exact hPt _ _ _ (mem_range.1 hs) O
      · rw [disjoint_insert_right]
        exact and_iff_right fun h' ↦ hsome e h' (hnone p e he)
  have hside : Real.exp (-(2 * d * (2 * W + 3) ^ d * α)) ≤
      ∏ e ∈ sideBonds d M T τ h W, (1 + odds q α β τ e)⁻¹ := by
    have h4 : ∀ e ∈ sideBonds d M T τ h W, Real.exp (-(α / τ)) ≤ (1 + odds q α β τ e)⁻¹ :=
      fun e he ↦ by
        rw [odds, ite_eq_right (hsome e he), Real.exp_neg]
        refine inv_anti₀ (by positivity) ?_
        linarith [Real.add_one_le_exp (α / τ)]
    refine le_trans ?_ (prod_le_prod₀ (fun e _ ↦ (Real.exp_pos _).le) h4)
    rw [prod_const, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h5 : ((sideBonds d M T τ h W).card : ℝ) ≤ 2 * d * ((2 * W + 3) ^ d * τ) := by
      exact_mod_cast card_sideBonds_le τ h W
    have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ α / τ by positivity)
    have h8 : 2 * (d : ℝ) * ((2 * W + 3) ^ d * τ) * (α / τ) = 2 * d * (2 * W + 3) ^ d * α := by
      field_simp
    linarith
  have hlines : (β / (q + β)) ^ (2 * (2 * W + 1) ^ d) ≤
      ∏ p ∈ (univ : Finset Bool) ×ˢ cube d W, (1 - ∏ e ∈ (timeLine τ h p : Finset (Bond d M T)),
        odds q α β τ e / (1 + odds q α β τ e)) := by
    refine le_trans (le_of_eq ?_) (prod_le_prod₀ (fun p _ ↦ (by positivity : 0 ≤ β / (q + β)))
      fun p _ ↦ prod_timeLine_le hq hα hβ hτ h hT p)
    rw [prod_const, card_product, card_univ, Fintype.card_bool, card_cube]
  have h0 := LGT.RandomCluster.eventWeight_nonneg (K := fun e : Bond d M T ↦ constOn K (ends e))
    (D := constOn K ∅) ha P
  have h0' := LGT.RandomCluster.eventWeight_nonneg (K := fun e : Bond d M T ↦ constOn K (ends e))
    (D := constOn K ∅) ha fun O ↦ P O ∧ Disjoint (sideBonds d M T τ h W) O
  refine le_trans ?_ h2
  rw [cutConst, mul_assoc]
  exact mul_le_mul hlines ((mul_le_mul_of_nonneg_right hside h0).trans h1) (by positivity)
    ((by positivity : 0 ≤ (β / (q + β)) ^ (2 * (2 * W + 1) ^ d)).trans hlines)

/-! ### The times are reached with a decreasing probability -/

omit hτ in
theorem clusterMass_true_pos (hτ : 0 < τ) :
    0 < clusterMass (d := d) (M := M) (T := T) K q α β τ fun _ ↦ True :=
  eventWeight_true_pos (odds_pos hq hα hβ (Nat.cast_pos.2 hτ))

/-- The union bound. -/
theorem prob_exists_le {ι : Type*} (C : Finset ι) (P : ι → Finset (Bond d M T) → Prop) :
    prob K q α β τ (fun O ↦ ∃ c ∈ C, P c O) ≤ ∑ c ∈ C, prob K q α β τ (P c) := by
  simp only [prob_eq_div]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (eventWeight_exists_le
    (odds_pos hq hα hβ (Nat.cast_pos.2 hτ)) C P) (clusterMass_true_pos hq hα hβ hτ).le

theorem prob_or_le (P Q : Finset (Bond d M T) → Prop) :
    prob K q α β τ (fun O ↦ P O ∨ Q O) ≤ prob K q α β τ P + prob K q α β τ Q := by
  have h1 := prob_exists_le (K := K) hq hα hβ hτ (univ : Finset Bool) fun c ↦ if c then P else Q
  rw [Fintype.sum_bool] at h1
  refine (prob_mono hq hα hβ (Nat.cast_pos.2 hτ) fun O h ↦ ?_).trans h1
  rcases h with h | h
  exacts [⟨true, mem_univ _, h⟩, ⟨false, mem_univ _, h⟩]

/-- An event without another one. -/
theorem prob_split (P Q : Finset (Bond d M T) → Prop) : prob K q α β τ P =
    prob K q α β τ (fun O ↦ P O ∧ Q O) + prob K q α β τ fun O ↦ P O ∧ ¬Q O := by
  simp only [prob_eq_div]
  rw [← add_div]
  exact congrArg (· / _) (eventWeight_split P Q)

end Bounds

/-- An open path on the torus lifts to the cover. -/
theorem exists_joined_of_reach {O : Finset (Bond d M T)} {v : Vertex d M T}
    (h : Reach ends O {0} v) : ∃ z : Point d, toTorus z = v ∧ Joined O Set.univ 0 z := by
  induction h with
  | start h => exact ⟨0, by rw [mem_singleton.1 h, toTorus_zero], .start (Set.mem_univ _)⟩
  | @step u w e _ he hu hw ih =>
    obtain ⟨z, hz, h1⟩ := ih
    obtain ⟨b, o⟩ := e
    rcases mem_ends.1 hu with h2 | h2 <;> rcases mem_ends.1 hw with h3 | h3 <;>
      dsimp only at h2 h3
    · exact ⟨z, by rw [hz, h2, h3], h1⟩
    · refine ⟨z + pointStep o, by rw [toTorus_add, toTorus_pointStep, hz, h2, h3],
        h1.step ⟨o, .inl ⟨rfl, by rwa [hz, h2]⟩⟩ (Set.mem_univ _)⟩
    · have h4 : toTorus (z - pointStep o) = b := by
        rw [sub_eq_add_neg, toTorus_add, toTorus_neg, toTorus_pointStep, hz, h2,
            add_neg_cancel_right]
      exact ⟨z - pointStep o, by rw [h4, h3], h1.step ⟨o, .inr ⟨(sub_add_cancel _ _).symm,
        by rwa [h4]⟩⟩ (Set.mem_univ _)⟩
    · exact ⟨z, by rw [hz, h2, h3], h1⟩

theorem exists_reach_singleton {O : Finset (Bond d M T)} {b : Finset (Vertex d M T)}
    {w : Vertex d M T} (h : Reach ends O b w) : ∃ v ∈ b, Reach ends O {v} w := by
  induction h with
  | @start u hu => exact ⟨u, hu, .start (mem_singleton_self u)⟩
  | step _ he hu hw ih =>
    obtain ⟨v, hv, h4⟩ := ih
    exact ⟨v, hv, h4.step he hu hw⟩

/-- The cluster of `0` in the box of height `h` reaches the times `±h`. -/
def Reaches (n h : ℕ) (O : Finset (Bond d M T)) : Prop :=
  ∃ z : Point d, z.2.natAbs = h ∧ Joined O (box d n h) 0 z

/-- In addition it does so over the cube `W` only. -/
def ReachesIn (n h W : ℕ) (O : Finset (Bond d M T)) : Prop :=
  Reaches n h O ∧ ∀ z : Point d, z.2.natAbs = h → Joined O (box d n h) 0 z → z.1 ∈ cube d W

theorem isFree_reachesIn {n h W : ℕ} {e : Bond d M T}
    (he : ∀ y o, y ∈ box d n h → y + pointStep o ∈ box d n h → ((toTorus y, o) : Bond d M T) ≠ e) :
    IsFree (ReachesIn n h W) e := fun O ↦ by
  simp only [ReachesIn, Reaches, joined_insert_iff he]

/-- To reach a later time the cluster has to reach the earlier ones. -/
theorem Reaches.of_add {n h k : ℕ} (hk : 0 < k) {O : Finset (Bond d M T)}
    (H : Reaches n (h + k) O) : Reaches n h O := by
  obtain ⟨z, hz, h1⟩ := H
  obtain ⟨y, y', h2, h3, h4, h5⟩ := h1.exists_exit (zero_mem_box n h)
    fun h2 ↦ by have := h2.2; omega
  refine ⟨y, ?_, h2⟩
  have h6 := h2.mem.2
  have h7 : h < y'.2.natAbs := by
    by_contra h7
    exact h4 ⟨h5.1, not_lt.1 h7⟩
  rcases h3.cases with ⟨-, h8⟩ | ⟨h8, -⟩
  · omega
  · rw [h8] at h7
    omega

section Bounds

variable {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {τ : ℕ} (hτ : 0 < τ)

include hq hα hβ hτ

/-- **One unit of time.** -/
theorem prob_reaches_step {n h W : ℕ} (hT : 2 * (h + τ) < T) (hM : 2 * W < M) {ε : ℝ}
    (hε : prob (d := d) (M := M) (T := T) K q α β τ
      (fun O ↦ Reaches n h O ∧ ¬ReachesIn n h W O) ≤ ε) :
    prob (d := d) (M := M) (T := T) K q α β τ (Reaches n (h + τ)) ≤
      prob (d := d) (M := M) (T := T) K q α β τ (Reaches n h) - cutConst d W q α β *
        (prob (d := d) (M := M) (T := T) K q α β τ (Reaches n h) - ε) := by
  have hZ := clusterMass_true_pos (d := d) (M := M) (T := T) (K := K) hq hα hβ hτ
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  set Cut : Finset (Bond d M T) → Prop := fun O ↦
    (ReachesIn n h W O ∧ Disjoint (sideBonds d M T τ h W) O) ∧
      ∀ p ∈ (univ : Finset Bool) ×ˢ cube d W, ¬timeLine τ h p ⊆ O with hCut
  have h1 := eventWeight_cuts_ge (d := d) (M := M) (T := T) (K := K) (P := ReachesIn n h W)
    hq hα hβ hτ hT hM
    (fun ς x s hs ↦ isFree_reachesIn fun y o hy hy' ↦ ne_timeBond hT hs y o hy hy')
    fun ς x s i hs ↦ isFree_reachesIn fun y o hy _ ↦ ne_sideBond hT hs i y o hy
  have h2 : cutConst d W q α β * prob (d := d) (M := M) (T := T) K q α β τ (ReachesIn n h W) ≤
      prob K q α β τ Cut := by
    rw [prob_eq_div, prob_eq_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hZ.le
  have h3 := prob_split (K := K) hq hα hβ hτ (Reaches (d := d) (M := M) (T := T) n h) Cut
  have h4 : prob (d := d) (M := M) (T := T) K q α β τ (Reaches n (h + τ)) ≤
      prob K q α β τ fun O ↦ Reaches n h O ∧ ¬Cut O := by
    refine prob_mono hq hα hβ hτ0 fun O hO ↦ ⟨hO.of_add hτ, fun hc ↦ ?_⟩
    obtain ⟨z, hz, h5⟩ := hO
    exact not_joined_of_cuts hτ hc.1.1.2 hc.1.2 hc.2 hz h5
  have h5 : prob K q α β τ Cut ≤ prob (d := d) (M := M) (T := T) K q α β τ
      fun O ↦ Reaches n h O ∧ Cut O :=
    prob_mono hq hα hβ hτ0 fun O hO ↦ ⟨hO.1.1.1, hO⟩
  have h6 := prob_split (d := d) (M := M) (T := T) (K := K) hq hα hβ hτ (Reaches n h)
    (ReachesIn n h W)
  have h7 : prob (d := d) (M := M) (T := T) K q α β τ
      (fun O ↦ Reaches n h O ∧ ReachesIn n h W O) =
        prob (d := d) (M := M) (T := T) K q α β τ (ReachesIn n h W) := by
    congr 1
    exact funext fun O ↦ propext ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [h7] at h6
  have h8 := mul_le_mul_of_nonneg_left
    (show prob (d := d) (M := M) (T := T) K q α β τ (Reaches n h) - ε ≤
      prob K q α β τ (ReachesIn n h W) by linarith) (cutConst_pos (d := d) (α := α) hq hβ W).le
  linarith

/-- **The probability to reach a late time.** -/
theorem prob_reaches_le {n W J : ℕ} (hT : 2 * (J * τ) < T) (hM : 2 * W < M) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ∀ j < J, prob (d := d) (M := M) (T := T) K q α β τ
      (fun O ↦ Reaches n (j * τ) O ∧ ¬ReachesIn n (j * τ) W O) ≤ ε) :
    prob (d := d) (M := M) (T := T) K q α β τ (Reaches n (J * τ)) ≤
      ε + (1 - cutConst d W q α β) ^ J := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have hδ := cutConst_pos (d := d) (α := α) hq hβ W
  have hδ1 := cutConst_le_one (d := d) hq hα.le hβ W
  induction J with
  | zero =>
    rw [pow_zero]
    linarith [(prob_mem_Icc (K := K) hq hα hβ hτ0 (Reaches (d := d) (M := M) (T := T) n (0 * τ))).2]
  | succ J ih =>
    have h1 := ih (by nlinarith) fun j hj ↦ hε j (by omega)
    have h2 := prob_reaches_step (K := K) (n := n) (h := J * τ) hq hα hβ hτ
      (by rw [← Nat.succ_mul]; exact hT) hM (hε J (Nat.lt_succ_self J))
    rw [← Nat.succ_mul] at h2
    refine h2.trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hδ1)]

/-! ### Decay in space -/

/-- **The cluster meets a given time near the origin**, if the connections decay in space. -/
theorem prob_not_reachesIn_le {n h W : ℕ} {θ : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θ k)
    (hθ : ∀ (z : Point d) (i : Fin d), 1 ≤ (z.1 i).natAbs → (z.1 i).natAbs ≤ n →
      prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ Joined O Set.univ 0 z) ≤
        θ (z.1 i).natAbs) :
    prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ Reaches n h O ∧ ¬ReachesIn n h W O) ≤
      2 * ∑ k ∈ Ioc W n, (2 * k + 1) ^ d * θ k := by
  classical
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  set P : (Σ _ : ℕ, Bool × (Fin d → ℤ)) → Finset (Bond d M T) → Prop := fun c O ↦
    (∃ i, (c.2.2 i).natAbs = c.1) ∧ Joined O Set.univ 0 (c.2.2, intSign c.2.1 * h) with hP
  set C : Finset (Σ _ : ℕ, Bool × (Fin d → ℤ)) :=
    (Ioc W n).sigma fun k ↦ univ ×ˢ cube d k with hC
  have h1 : prob (d := d) (M := M) (T := T) K q α β τ
      (fun O ↦ Reaches n h O ∧ ¬ReachesIn n h W O) ≤ prob K q α β τ fun O ↦ ∃ c ∈ C, P c O := by
    refine prob_mono hq hα hβ hτ0 fun O ⟨h1, h2⟩ ↦ ?_
    rw [ReachesIn, not_and] at h2
    have h2 := h2 h1
    push Not at h2
    obtain ⟨z, hz, h3, h4⟩ := h2
    rw [mem_cube] at h4
    push Not at h4
    obtain ⟨i, hi⟩ := h4
    obtain ⟨i₀, -, hi₀⟩ := exists_max_image univ (fun i ↦ (z.1 i).natAbs) ⟨i, mem_univ i⟩
    refine ⟨⟨(z.1 i₀).natAbs, (decide (0 ≤ z.2), z.1)⟩, ?_, ⟨i₀, rfl⟩, ?_⟩
    · simp only [hC, mem_sigma, mem_Ioc, mem_product, mem_univ, true_and]
      exact ⟨⟨hi.trans_le (hi₀ i (mem_univ i)), h3.mem.1 i₀⟩,
        mem_cube.2 fun j ↦ hi₀ j (mem_univ j)⟩
    · have h5 : z = (z.1, intSign (decide (0 ≤ z.2)) * (h : ℤ)) := by
        refine Prod.ext rfl ?_
        by_cases h6 : 0 ≤ z.2
        · simp only [h6, decide_true, intSign, ite_true]
          omega
        · simp only [h6, decide_false, intSign, Bool.false_eq_true, ite_false]
          omega
      rw [← h5]
      exact h3.mono subset_rfl (Set.subset_univ _)
  refine h1.trans ((prob_exists_le hq hα hβ hτ C P).trans ?_)
  have h2 : ∀ c ∈ C, prob (d := d) (M := M) (T := T) K q α β τ (P c) ≤ θ c.1 := fun c hc ↦ by
    simp only [hC, mem_sigma, mem_Ioc] at hc
    by_cases h3 : ∃ i, (c.2.2 i).natAbs = c.1
    · obtain ⟨i, hi⟩ := h3
      have h4 := hθ (c.2.2, intSign c.2.1 * h) i (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at h4
      rw [hi] at h4
      exact (prob_mono hq hα hβ hτ0 fun O h ↦ h.2).trans h4
    · have h4 : P c = fun _ ↦ False := funext fun O ↦ eq_false fun h ↦ h3 h.1
      rw [h4, prob]
      simp only [ite_false, LGT.DecisionTree.mean, zero_mul, sum_const_zero, zero_div]
      exact hθ0 _
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [hC, sum_sigma, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [sum_const, card_product, card_univ, Fintype.card_bool, card_cube, nsmul_eq_mul]
  push_cast
  ring

/-- **The paths that leave through the sides.** -/
theorem prob_side_le {n h : ℕ} (hM : 2 * n + 1 < M) {θ : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θ k)
    (hn : 1 ≤ n)
    (hθ : ∀ (z : Point d) (i : Fin d), 1 ≤ (z.1 i).natAbs → (z.1 i).natAbs ≤ n →
      prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ Joined O Set.univ 0 z) ≤
        θ (z.1 i).natAbs) :
    prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ ∃ y y' : Point d,
      Joined O (box d n h) 0 y ∧ Adj O y y' ∧ y'.2 = y.2 ∧ y' ∉ box d n h) ≤
        2 * d * ((2 * n + 1) ^ d * (2 * h + 1)) * (α / τ * θ n) := by
  classical
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have ha := odds_pos (d := d) (M := M) (T := T) hq hα hβ hτ0
  have hZ := clusterMass_true_pos (d := d) (M := M) (T := T) (K := K) hq hα hβ hτ
  -- the bond at the side
  set bond : (Bool × Fin d) × Point d → Bond d M T := fun c ↦
    (toTorus (if c.1.1 then c.2 else c.2 - pointStep (some c.1.2)), some c.1.2) with hbond
  set P : (Bool × Fin d) × Point d → Finset (Bond d M T) → Prop := fun c O ↦
    (c.2.1 c.1.2 = intSign c.1.1 * n ∧ Joined O (box d n h) 0 c.2) ∧ bond c ∈ O with hP
  set C : Finset ((Bool × Fin d) × Point d) :=
    univ ×ˢ (cube d n ×ˢ Icc (-(h : ℤ)) h) with hC
  have h1 : prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ ∃ y y' : Point d,
      Joined O (box d n h) 0 y ∧ Adj O y y' ∧ y'.2 = y.2 ∧ y' ∉ box d n h) ≤
        prob K q α β τ fun O ↦ ∃ c ∈ C, P c O := by
    refine prob_mono hq hα hβ hτ0 fun O ⟨y, y', h1, h2, h3, h4⟩ ↦ ?_
    have hy := h1.mem
    have hmem : ∀ ς i, (((ς, i), y) : (Bool × Fin d) × Point d) ∈ C := fun ς i ↦ by
      simp only [hC, mem_product, mem_univ, true_and, mem_Icc]
      exact ⟨mem_cube.2 hy.1, by have := hy.2; omega, by have := hy.2; omega⟩
    have h5 : ∃ j, n < (y'.1 j).natAbs := by
      by_contra! h5
      exact h4 ⟨h5, h3 ▸ hy.2⟩
    obtain ⟨j, hj⟩ := h5
    have hyj := hy.1 j
    obtain ⟨o, ⟨rfl, h6⟩ | ⟨h7, h6⟩⟩ := h2
    · rcases o with - | i
      · simp [pointStep] at h3
      · have hij : j = i := by
          by_contra hij
          simp [pointStep, hij] at hj
          omega
        subst hij
        simp only [pointStep, Prod.fst_add, Pi.add_apply, Pi.single_eq_same] at hj
        refine ⟨((true, j), y), hmem _ _, ⟨?_, h1⟩, by simpa [hbond] using h6⟩
        simp only [intSign, ite_true]
        omega
    · rcases o with - | i
      · rw [h7] at h3
        simp [pointStep] at h3
      · have h8 : y' = y - pointStep (some i) := by rw [h7, add_sub_cancel_right]
        have hij : j = i := by
          by_contra hij
          rw [h8] at hj
          simp [pointStep, hij] at hj
          omega
        subst hij
        rw [h8] at hj
        simp only [pointStep, Prod.fst_sub, Pi.sub_apply, Pi.single_eq_same] at hj
        refine ⟨((false, j), y), hmem _ _, ⟨?_, h1⟩, ?_⟩
        · simp only [intSign, Bool.false_eq_true, ite_false]
          omega
        · simp only [hbond, Bool.false_eq_true, ite_false]
          rw [← h8]
          exact h6
  refine h1.trans ((prob_exists_le hq hα hβ hτ C P).trans ?_)
  have h2 : ∀ c ∈ C, prob (d := d) (M := M) (T := T) K q α β τ (P c) ≤ α / τ * θ n := fun c _ ↦ by
    obtain ⟨⟨ς, i⟩, y⟩ := c
    set Q : Finset (Bond d M T) → Prop := fun O ↦ y.1 i = intSign ς * n ∧ Joined O (box d n h) 0 y
      with hQ
    have hfree : IsFree Q (bond ((ς, i), y)) := fun O ↦ and_congr_right fun hi ↦
      joined_insert_iff fun z o hz hz' he ↦ by
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 he
        have h4 : o = some i := h4
        subst h4
        have h5 := congrFun (congrArg Prod.fst h3) i
        have h6 := hz.1 i
        have h7 := hz'.1 i
        simp only [pointStep, Prod.fst_add, Pi.add_apply, Pi.single_eq_same] at h7
        cases ς
        · simp only [intSign, Bool.false_eq_true, ite_false] at hi
          have h8 : ((z.1 i : ℤ) : ZMod M) = ((y.1 i - 1 : ℤ) : ZMod M) := by
            simpa [hbond, toTorus, pointStep] using h5
          have h9 := eq_of_cast_eq h8 (by omega)
          omega
        · simp only [intSign, ite_true] at hi
          have h8 : ((z.1 i : ℤ) : ZMod M) = ((y.1 i : ℤ) : ZMod M) := by
            simpa [hbond, toTorus] using h5
          have h9 := eq_of_cast_eq h8 (by omega)
          omega
    have h3 := eventWeight_mem_le (K := fun e : Bond d M T ↦ constOn K (ends e))
      (D := constOn K ∅) ha hfree
    have h4 : odds q α β τ (bond ((ς, i), y)) = α / τ := ite_eq_right (Option.some_ne_none _)
    rw [h4] at h3
    have h5 : prob (d := d) (M := M) (T := T) K q α β τ (P ((ς, i), y)) ≤
        α / τ * prob K q α β τ Q := by
      rw [prob_eq_div, prob_eq_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left
        (LGT.RandomCluster.eventWeight_mono ha fun O h ↦ h.1) (by positivity))) hZ.le
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hi : y.1 i = intSign ς * n
    · have h6 : (y.1 i).natAbs = n := by
        rw [hi]
        cases ς <;> simp [intSign]
      have h7 := hθ y i (by omega) h6.le
      rw [h6] at h7
      exact (prob_mono hq hα hβ hτ0 fun O h ↦ h.2.mono subset_rfl (Set.subset_univ _)).trans h7
    · have h6 : Q = fun _ ↦ False := funext fun O ↦ eq_false fun h ↦ hi h.1
      rw [h6, prob]
      simp only [ite_false, LGT.DecisionTree.mean, zero_mul, sum_const_zero, zero_div]
      exact hθ0 _
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [hC, sum_const, card_product, card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, card_cube, Int.card_Icc, nsmul_eq_mul]
  have h3 : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
  rw [h3]
  push_cast
  ring

/-- **Connections to a large distance.** See the module docstring. -/
theorem prob_far_le {n W J : ℕ} (hn : 1 ≤ n) (hJ : J ≤ n) (hW : W ≤ n) (hM : 2 * n + 1 < M)
    (hT : 2 * (J * τ) < T) {θ : ℕ → ℝ} (hθ0 : ∀ k, 0 ≤ θ k)
    (hθ : ∀ (z : Point d) (i : Fin d), 1 ≤ (z.1 i).natAbs → (z.1 i).natAbs ≤ n →
      prob (d := d) (M := M) (T := T) K q α β τ (fun O ↦ Joined O Set.univ 0 z) ≤
        θ (z.1 i).natAbs) :
    prob (d := d) (M := M) (T := T) K q α β τ
        (fun O ↦ Reach ends O (far (dist (τ : ℝ)) (0 : Vertex d M T) (n + 1)) 0) ≤
      2 * ∑ k ∈ Ioc W n, (2 * k + 1) ^ d * θ k + (1 - cutConst d W q α β) ^ J +
        2 * d * (2 * n + 1) ^ d * (2 * J + 1) * α * θ n := by
  have hτ0 : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  have h1 := prob_reaches_le (d := d) (M := M) (T := T) (K := K) (n := n) (W := W) hq hα hβ hτ hT
    (by omega) (ε := 2 * ∑ k ∈ Ioc W n, (2 * k + 1) ^ d * θ k)
    (mul_nonneg two_pos.le (sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hθ0 k)))
    fun j _ ↦ prob_not_reachesIn_le hq hα hβ hτ hθ0 hθ
  have h2 := prob_side_le (d := d) (M := M) (T := T) (K := K) (h := J * τ) hq hα hβ hτ hM hθ0 hn hθ
  have h3 : prob (d := d) (M := M) (T := T) K q α β τ
      (fun O ↦ Reach ends O (far (dist (τ : ℝ)) (0 : Vertex d M T) (n + 1)) 0) ≤
        prob (d := d) (M := M) (T := T) K q α β τ fun O ↦ Reaches n (J * τ) O ∨ ∃ y y' : Point d,
          Joined O (box d n (J * τ)) 0 y ∧ Adj O y y' ∧ y'.2 = y.2 ∧ y' ∉ box d n (J * τ) := by
    refine prob_mono hq hα hβ hτ0 fun O hO ↦ ?_
    -- a far vertex that is joined to `0`
    obtain ⟨v, hv, h3⟩ := exists_reach_singleton hO
    obtain ⟨z, rfl, h4⟩ := exists_joined_of_reach (reach_symm h3 (.start (mem_singleton_self _)))
    have h5 : z ∉ box d n (J * τ) := fun h5 ↦ by
      rw [mem_far, dist_comm, dist, sub_zero, len] at hv
      push_cast at hv
      rcases le_max_iff.1 hv with h6 | h6
      · have h7 : (univ.sup fun i ↦ ((toTorus z : Vertex d M T).1 i).valMinAbs.natAbs) ≤ n :=
          Finset.sup_le fun i _ ↦ (natAbs_valMinAbs_intCast_le _).trans (h5.1 i)
        have h8 : ((univ.sup fun i ↦ ((toTorus z : Vertex d M T).1 i).valMinAbs.natAbs : ℕ) : ℝ) ≤
          n := Nat.cast_le.2 h7
        linarith
      · rw [le_div_iff₀ hτ0] at h6
        have h7 : ((toTorus z : Vertex d M T).2.valMinAbs.natAbs) ≤ J * τ :=
          (natAbs_valMinAbs_intCast_le _).trans h5.2
        have h8 : (((toTorus z : Vertex d M T).2.valMinAbs.natAbs : ℕ) : ℝ) ≤ J * τ := by
          exact_mod_cast h7
        have h9 : (J : ℝ) ≤ n := Nat.cast_le.2 hJ
        nlinarith
    obtain ⟨y, y', h6, h7, h8, -⟩ := h4.exists_exit (zero_mem_box n (J * τ)) h5
    by_cases h9 : y'.2 = y.2
    · exact .inr ⟨y, y', h6, h7, h9, h8⟩
    · left
      refine ⟨y, ?_, h6⟩
      have h10 := h6.mem.2
      rcases h7.cases with ⟨h11, h12⟩ | ⟨h11, -⟩
      · have h13 : J * τ < y'.2.natAbs := by
          by_contra h13
          exact h8 ⟨fun i ↦ by rw [h11]; exact h6.mem.1 i, not_lt.1 h13⟩
        omega
      · exact (h9 h11).elim
  refine h3.trans ((prob_or_le hq hα hβ hτ _ _).trans (add_le_add h1 (h2.trans ?_)))
  have h4 : (2 * ((J * τ : ℕ) : ℝ) + 1) * (α / τ) ≤ (2 * J + 1) * α := by
    rw [mul_div_assoc', div_le_iff₀ hτ0]
    push_cast
    have h5 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
    nlinarith
  have h5 : 0 ≤ 2 * (d : ℝ) * (2 * n + 1) ^ d * θ n := mul_nonneg (by positivity) (hθ0 n)
  calc _ = 2 * (d : ℝ) * (2 * n + 1) ^ d * θ n * ((2 * ((J * τ : ℕ) : ℝ) + 1) * (α / τ)) := by ring
    _ ≤ 2 * (d : ℝ) * (2 * n + 1) ^ d * θ n * ((2 * J + 1) * α) := mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by ring

end Bounds

end LGT.SpaceTime

end
