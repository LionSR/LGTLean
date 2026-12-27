/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CriticalBoxes
import LGTLean.Net.TorusTwistComparison

/-!
# Resampling in the two phases on a torus

Changing every bond in a box of diameter `R` can merge short clusters, but the
new clusters have diameter less than `2n + R` if the old ones had diameter
less than `n`. For `2(2n + R) < L`, the event that a nontrivial twist is
compatible can thus be detected from outside the box alone, except on the mixed
event. This gives bounds for increasing local means in both phases without
dividing by either phase probability.
-/

open Filter Finset LGT.Clusters LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree

noncomputable section

namespace LGT.RandomCluster

variable {E : Type*} [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G] [Finite G]
  {K : E → Subgroup G} {D D' : Subgroup G} {a : E → ℝ} {J : Finset E}

open scoped Classical in
/-- The joint mean, before dividing by the probability of the event. -/
def restrictedMean (μ : Finset E → ℝ) (P : Finset E → Prop) (f : Finset E → ℝ) : ℝ :=
  mean μ (fun O ↦ if P O then f O else 0)

/-- Between free and wired boxes after conditioning on exterior information. -/
theorem restrictedMean_between (ha : ∀ e, 0 < a e) (hD : D' ≤ D) (hK : ∀ e ∉ J, D' ≤ K e)
    {P : Finset E → Prop} (hP : ∀ O O', O \ J = O' \ J → (P O ↔ P O'))
    {f : Finset E → ℝ} (hf : Monotone f) (hJ : ∀ O, f O = f (O ∩ J)) :
    let μ := weight K a D
    let p := restrictedMean μ P (fun _ ↦ 1)
    boxMean K D a J f * p ≤ restrictedMean μ P f ∧
      restrictedMean μ P f ≤ boxMean K D' a J f * p := by
  classical
  let μ := weight K a D
  have h0 : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  have h (O : Finset E) (hO : O ∈ Jᶜ.powerset) :
      let p := ∑ I : Finset J, (if P (O ∪ ofBox I) then 1 else 0) * μ (O ∪ ofBox I)
      let s := ∑ I : Finset J, (if P (O ∪ ofBox I) then f (O ∪ ofBox I) else 0) * μ (O ∪ ofBox I)
      boxMean K D a J f * p ≤ s ∧ s ≤ boxMean K D' a J f * p := by
    have h1 (I : Finset J) : f (O ∪ ofBox I) = f (ofBox I) := by
      rw [hJ, union_inter_box hO, ← hJ]
    have h2 (I : Finset J) : P (O ∪ ofBox I) ↔ P O := hP (O ∪ ofBox I) O (by
      apply Finset.ext
      intro e
      simp only [Finset.mem_sdiff, Finset.mem_union, mem_ofBox]
      tauto)
    have hdis : Disjoint O J :=
      disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he)
    by_cases hp : P O
    · have h3 := boxMean_le_given (K := K) (D := D) ha hf hdis
      have h4 := given_le_boxMean ha hD hK hf hdis
      simp only [boxMean, h1] at h3 h4
      simpa only [h2, hp, ↓reduceIte, one_mul, μ, boxMean, h1] using And.intro h3 h4
    · simp [h2, hp]
  dsimp only [restrictedMean, mean]
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right h0,
    div_le_div_iff_of_pos_right h0, sum_eq_sum_box (J := J), sum_eq_sum_box (J := J),
    mul_sum, mul_sum]
  exact ⟨sum_le_sum fun O hO ↦ (h O hO).1, sum_le_sum fun O hO ↦ (h O hO).2⟩

omit [DecidableEq E] in
theorem restrictedMean_prob_le {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O)
    {P P' B : Finset E → Prop} (h : ∀ O, P O → ¬ B O → P' O) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c ≤ 1) :
    c * restrictedMean μ P (fun _ ↦ 1) ≤
      c * restrictedMean μ P' (fun _ ↦ 1) + restrictedMean μ B (fun _ ↦ 1) := by
  classical
  have hZ := sum_pos (s := univ) (fun O _ ↦ hμ O) univ_nonempty
  simp only [restrictedMean, mean, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hZ,
    mul_sum, ← sum_add_distrib, ← mul_assoc]
  refine sum_le_sum fun O _ ↦ ?_
  by_cases hp : P O
  · by_cases hb : B O
    · simp only [hp, hb, ↓reduceIte, mul_one, one_mul]
      split_ifs <;> nlinarith [hμ O]
    · simp [hp, hb, h O hp hb]
  · have := hμ O
    simp only [hp, ↓reduceIte, mul_zero, zero_mul]
    split_ifs <;> positivity


/-- If the event `P` outside an exceptional set `B` survives every resampling in
`J`, increasing local functions in that phase have at least the free mean, and
in its complement at most the wired mean, up to the **unconditional** mass of `B`. -/
theorem restrictedMean_of_resampling (ha : ∀ e, 0 < a e) (hD : D' ≤ D)
    (hK : ∀ e ∉ J, D' ≤ K e) {P B : Finset E → Prop}
    (hP : ∀ O, P O → ¬ B O → ∀ O', O \ J = O' \ J → P O')
    {f : Finset E → ℝ} (hf : Monotone f) (hJ : ∀ O, f O = f (O ∩ J))
    (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    let μ := weight K a D
    let p := fun A ↦ restrictedMean μ A (fun _ ↦ 1)
    boxMean K D a J f * p P ≤ restrictedMean μ P f + p B ∧
      restrictedMean μ (fun O ↦ ¬ P O) f ≤
        boxMean K D' a J f * p (fun O ↦ ¬ P O) + p B := by
  classical
  let μ := weight K a D
  have hμ : ∀ O, 0 < μ O := weight_pos ha
  have hbox (D₀ : Subgroup G) : 0 ≤ boxMean K D₀ a J f ∧ boxMean K D₀ a J f ≤ 1 := by
    constructor
    · exact div_nonneg
        (sum_nonneg fun _ _ ↦ mul_nonneg (hf0 _) (weight_pos (fun e : J ↦ ha e) _).le)
        (sum_nonneg fun _ _ ↦ (weight_pos (fun e : J ↦ ha e) _).le)
    · exact SpaceTime.mean_le_one (weight_pos fun e : J ↦ ha e) fun _ ↦ hf1 _
  let Q := fun O : Finset E ↦ ∀ O', O \ J = O' \ J → P O'
  have he (O O' : Finset E) (h : O \ J = O' \ J) : Q O ↔ Q O' := by unfold Q; rw [h]
  have hQP (O) (h : Q O) : P O := h O rfl
  have hmono {A A' : Finset E → Prop} (h : ∀ O, A O → A' O) :
      restrictedMean μ A f ≤ restrictedMean μ A' f := by
    apply mean_mono hμ
    intro O
    by_cases hA : A O
    · simp [hA, h O hA]
    · simp only [hA, ↓reduceIte]
      split_ifs <;> first | exact hf0 _ | exact le_rfl
  constructor
  · exact (restrictedMean_prob_le hμ (P' := Q) hP (hbox D).1 (hbox D).2).trans
      (add_le_add_left ((restrictedMean_between ha hD hK he hf hJ).1.trans (hmono hQP)) _)
  · refine (hmono (A' := fun O ↦ ¬ Q O) fun O hn h ↦ hn (hQP O h)).trans
      ((restrictedMean_between ha hD hK (P := fun O ↦ ¬ Q O)
        (fun O O' h ↦ not_congr (he O O' h)) hf hJ).2.trans ?_)
    exact restrictedMean_prob_le hμ (fun O hn hb hp ↦ hn (hP O hp hb))
      (hbox D').1 (hbox D').2

end LGT.RandomCluster

namespace LGT.Clusters

variable {V E : Type*} [DecidableEq E] {S : E → Finset V} {O J : Finset E}

/-- A new connection has an old path from each endpoint to the changed region. -/
theorem Reach.union_cases {x y : V} (h : Reach S (O ∪ J) {x} y) :
    Reach S O {x} y ∨
      (∃ i ∈ J, ∃ u ∈ S i, Reach S O {x} u) ∧ (∃ j ∈ J, ∃ v ∈ S j, Reach S O {v} y) := by
  induction h with
  | start hv => exact Or.inl (.start hv)
  | @step u v e _ he hu hv ih =>
    rcases mem_union.mp he with he | he
    · rcases ih with h | ⟨hl, j, hj, w, hw, hr⟩
      · exact Or.inl (h.step he hu hv)
      · exact Or.inr ⟨hl, j, hj, w, hw, hr.step he hu hv⟩
    · refine Or.inr ⟨?_, e, he, v, hv, .start (mem_singleton_self v)⟩
      exact ih.elim (fun h ↦ ⟨e, he, u, hu, h⟩) And.left

end LGT.Clusters

namespace LGT.SpaceTime

open RandomCluster

variable {M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]

local notation "E" => Bond 2 M (M * r)

/-- Diameter of the set of endpoints of all bonds that can be resampled. -/
def HasDiameterLE (J : Finset E) (R : ℕ) : Prop :=
  ∀ i ∈ J, ∀ u ∈ ends i, ∀ j ∈ J, ∀ v ∈ ends j, dist r u v ≤ (R : ℝ)

/-- No winding obstruction can be created by an arbitrary change in a small box
if every open cluster initially has small diameter. -/
theorem slitSpins_after_resampling (γ : Fin 2 → K) (k : K) {n R : ℕ}
    (hR : 2 * (2 * n + R) < M) {J : Finset E} (hJ : HasDiameterLE J R)
    {O : Finset E} (hO : ∀ x, ¬ Reach ends O (far (dist r) x n) x)
    (O' : Finset E) (he : O \ J = O' \ J) :
    (slitSpins γ (fun _ ↦ k) O').Nonempty := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  have hsmall {x y} (h : Reach ends O {x} y) : dist r x y < n := by
    by_contra! h'
    exact hO x (HomogeneousClusters.Reach.mono_start
      (singleton_subset_iff.mpr (mem_far.mpr h')) h.symm)
  refine slitSpins_nonempty_of_short _ _ hR fun x h ↦ ?_
  have hs : O' ⊆ O ∪ J := by
    intro e he'
    by_cases h : e ∈ J
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mp (he.symm ▸ (mem_sdiff.mpr ⟨he', h⟩ : e ∈ O' \ J))).1
  obtain ⟨y, hy, hx⟩ := h.exists_mem
  have hfar := mem_far.mp hy
  push_cast at hfar
  rcases (hx.symm.mono hs).union_cases with ho | ⟨⟨i, hi, u, hu, hu'⟩, j, hj, v, hv, hv'⟩
  · linarith [hsmall ho, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) R]
  · linarith only [hfar, hsmall hu', hsmall hv', hJ i hi u hu j hj v hv,
      dist_triangle hr x u y, dist_triangle hr u v y]

/-- At each time discretization, compare the two restricted means in a box
with free and wired boundary conditions. Only the mixed event is charged. -/
theorem restrictedMean_twist {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1)
    {n m R : ℕ} (hR : 2 * (2 * n + R) < M) (hm : m ≤ M / 2)
    {J : Finset E} (hJ : HasDiameterLE J R)
    {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {f : Finset E → ℝ} (hf : Monotone f) (hloc : ∀ O, f O = f (O ∩ J))
    (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    let P := fun O : Finset E ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
    let B := fun O : Finset E ↦ (∃ y, Reach ends O (far (dist r) y n) y) ∧
      ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O
    let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
    let F := fun A ↦ boxMean (fun e ↦ constOn K (ends e)) (constOn K A) (odds q a b r) J f
    F ∅ * prob K q a b r P ≤ restrictedMean μ P f + prob K q a b r B ∧
      restrictedMean μ (fun O ↦ ¬ P O) f ≤
        F (outerEnds J) * prob K q a b r (fun O ↦ ¬ P O) + prob K q a b r B := by
  intro P B μ F
  have h1 : constOn K (outerEnds J) ≤ constOn K (∅ : Finset (Vertex 2 M (M * r))) :=
    constOn_anti _ (empty_subset _)
  refine restrictedMean_of_resampling (K := fun e ↦ constOn K (ends e))
    (J := J) (P := P) (B := B) (odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos r)))
    h1 (fun e he ↦ constOn_anti _ ?_) ?_ hf hloc hf0 hf1
  · exact subset_biUnion_of_mem _ (mem_compl.mpr he)
  · intro O hp hb
    exact slitSpins_after_resampling _ _ hR hJ
      ((slitSpins_iff_of_not_mixed h (by omega : 2 * n < M) hm hb).mp hp)

end LGT.SpaceTime

end
