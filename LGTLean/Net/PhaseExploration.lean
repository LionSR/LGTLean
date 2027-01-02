/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseResampling
import LGTLean.Net.WiredExploration

/-!
# Increasing local functions of clusters on a decreasing event

Consider random clusters with a finite set of bonds: a set `O` of open bonds has the weight of the
cluster representation with spins in a finite commutative group and positive odds
(`LGT.HomogeneousClusters.clusterWeight`). Let `J` be a set of bonds such that every bond outside of
`J` has an end in the set `B` of vertices, let `f ≥ 0` be an increasing function of `O` that only
depends on the bonds in `I ⊆ J`, and let `P` be a decreasing event. Then the mean of `f`, restricted
to `P` and to the event that no bond of `I` has an end that is connected to `B`, is at most the mean
of `f` in `J` with a free boundary times the probability of `P`.

To see this, reveal the clusters of `B` and all bonds that touch them. The other bonds have a free
boundary condition, and there a decreasing event can only lower the mean of an increasing function.

In the second part this is applied to the torus `(ℤ/M)² × ℤ/(M r)` of
`LGTLean/Net/SpaceTimeTorus.lean`, where `P` is the event that the open bonds allow a twist
`(γ, k) ≠ 1` of the boundary conditions (`LGT.SpaceTime.slitSpins`). The exceptional event is that
both a long connection by open bonds and a long chain of bad cells exist.

## Main results

* `LGT.HomogeneousClusters.restrictedMean_free_le`: the general bound.
* `LGT.SpaceTime.restrictedMean_twist_le_free`: the bound for the event that a twist is admitted.
-/

open Filter Finset LGT.Clusters LGT.BadChains LGT.DecisionTree LGT.RandomCluster

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Type*} [CommGroup G]
  [Finite G] {S : E → Finset V} {a : E → ℝ} {B : Finset V}

private theorem sum_mul_le_of_antitone {μ : Finset E → ℝ} (hμ : IsMonotoneWeight μ)
    (hpos : ∀ O, 0 < μ O) {f p : Finset E → ℝ} (hf : Monotone f) (hp : Antitone p)
    (hp0 : ∀ O, 0 ≤ p O) {m : ℝ} (hm : mean μ f ≤ m) :
    ∑ O, f O * p O * μ O ≤ m * ∑ O, p O * μ O := by
  have hp' : Monotone fun O ↦ -p O := fun _ _ h ↦ neg_le_neg (hp h)
  have hc := cov_nonneg hμ hf hp'
  have hZ := sum_pos (s := univ) (fun O _ ↦ hpos O) univ_nonempty
  have h1 : 0 ≤ mean μ p :=
    div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (hp0 _) (hpos _).le) hZ.le
  have h2 := mul_le_mul_of_nonneg_right hm h1
  unfold cov at hc
  have h3 : mean μ (fun O ↦ f O * p O) ≤ mean μ f * mean μ p := by
    simp only [mean, mul_neg, neg_mul, sum_neg_distrib, neg_div] at hc ⊢
    linarith only [hc]
  have h4 := h3.trans h2
  rw [mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at h4
  exact h4

/-- Ignoring spins outside the unrevealed region gives a free boundary there. -/
private theorem boxMean_le_of_touching (ha : ∀ e, 0 < a e) {O J : Finset E}
    (hJ : J = (touching S B O)ᶜ) {f : Finset E → ℝ} (hf : Monotone f) :
    boxMean (fun e ↦ constOn G (S e))
        (comp (fun e ↦ constOn G (S e)) (constOn G ∅) (O ∩ touching S B O)) a J f ≤
      boxMean (fun e ↦ constOn G (S e)) (constOn G ∅) a J f := by
  classical
  let := Fintype.ofFinite V
  let A : Set V := {v | Reach S O B v}
  have h : trivOn G A ≤ comp (fun e ↦ constOn G (S e)) (constOn G ∅) (O ∩ touching S B O) := by
    intro g hg
    refine mem_comp.mpr ⟨fun u hu ↦ absurd hu (notMem_empty _), ?_⟩
    intro i hi u hu v hv
    obtain ⟨w, hw, hr⟩ := mem_touching.mp (mem_inter.mp hi).2
    exact (hg u (hr.step (mem_inter.mp hi).1 hw hu)).trans
      (hg v (hr.step (mem_inter.mp hi).1 hw hv)).symm
  unfold boxMean
  refine (RandomCluster.mean_le_mean (fun e : J ↦ ha e) h
    (f := fun I ↦ f (ofBox I)) (fun I I' h ↦ hf (ofBox_mono h))).trans_eq ?_
  symm
  refine mean_eq_of_free_factor (N := trivOn G Aᶜ) ?_ ?_ (fun e g hg u hu v hv ↦ ?_) _
  · refine le_antisymm (fun g _ u hu ↦ absurd hu (notMem_empty u)) fun g _ ↦ ?_
    refine Subgroup.mem_sup.mpr ⟨fun v ↦ if v ∈ A then 1 else g v, fun v hv ↦ ite_eq_left hv,
      fun v ↦ if v ∈ A then g v else 1, fun v hv ↦ ite_eq_right hv, funext fun v ↦ ?_⟩
    rw [Pi.mul_apply]
    split_ifs <;> simp
  · refine Subgroup.disjoint_def.mpr fun {g} h₁ h₂ ↦ funext fun v ↦ ?_
    by_cases hv : v ∈ A
    exacts [h₁ v hv, h₂ v hv]
  · have he : (e : E) ∉ touching S B O := mem_compl.mp (hJ ▸ e.property)
    exact (hg u fun h ↦ he (mem_touching.mpr ⟨u, hu, h⟩)).trans
      (hg v fun h ↦ he (mem_touching.mpr ⟨v, hv, h⟩)).symm

private theorem sum_le_of_touching (ha : ∀ e, 0 < a e) (O : Finset E)
    {f p : Finset E → ℝ} (hf : Monotone f) (hp : Antitone p) (hp0 : ∀ O, 0 ≤ p O)
    (hJ : ∀ O', f O' = f (O' ∩ (touching S B O)ᶜ)) :
    let μ := clusterWeight G S a ∅
    let W := touching S B O
    ∑ O' ∈ univ.filter (fun O' ↦ O' ∩ W = O ∩ W), f O' * p O' * μ O' ≤
      freeBox (fun e ↦ constOn G (S e)) (constOn G ∅) a Wᶜ f *
        ∑ O' ∈ univ.filter (fun O' ↦ O' ∩ W = O ∩ W), p O' * μ O' := by
  classical
  let W := touching S B O
  let J := Wᶜ
  let K := fun e ↦ constOn G (S e)
  let D := comp K (constOn G ∅) (O ∩ W)
  let F := fun I : Finset J ↦ O ∩ W ∪ ofBox I
  have hm : Monotone F := fun _ _ h ↦ union_subset_union_right (ofBox_mono h)
  have hd : Disjoint (O ∩ W) J :=
    disjoint_left.mpr fun _ h h' ↦ mem_compl.mp h' (mem_inter.mp h).2
  have he (I : Finset J) : f (F I) = f (ofBox I) := by
    rw [hJ, hJ (ofBox I)]
    unfold F
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd, empty_union]
  have h1 : mean (weight (fun e : J ↦ K e) (fun e ↦ a e) D) (fun I ↦ f (F I)) ≤
      freeBox K (constOn G ∅) a J f := by
    simp only [he]
    rw [freeBox_eq ha hf hJ]
    exact boxMean_le_of_touching ha rfl hf
  have key := sum_mul_le_of_antitone
    (isMonotoneWeight_weight _ _ (fun e : J ↦ ha e)) (weight_pos (fun e : J ↦ ha e))
    (hf.comp hm) (hp.comp_monotone hm) (fun _ ↦ hp0 _) h1
  dsimp only
  rw [sum_fiber_eq, sum_fiber_eq]
  have hw (I : Finset J) : clusterWeight G S a ∅ (F I) =
      (∏ i ∈ O ∩ W, a i) * weight (fun e : J ↦ K e) (fun e ↦ a e) D I := weight_union hd _
  change (∑ I : Finset J, f (F I) * p (F I) * clusterWeight G S a ∅ (F I)) ≤
    freeBox K (constOn G ∅) a J f * ∑ I : Finset J, p (F I) * clusterWeight G S a ∅ (F I)
  simp only [hw, mul_left_comm _ (∏ i ∈ O ∩ W, a i), ← mul_sum]
  exact mul_le_mul_of_nonneg_left key (prod_pos (s := O ∩ W) (fun i _ ↦ ha i)).le


/-- Let every bond outside of `J` have an end in `B`, let `P` be a decreasing event and `f ≥ 0` an
increasing function that only depends on the bonds in `I ⊆ J`. The mean of `f`, restricted to `P`
and to the event that no end of a bond of `I` is connected to `B`, is at most the mean of `f` in `J`
with a free boundary times the probability of `P`. -/
theorem restrictedMean_free_le (ha : ∀ e, 0 < a e) {P : Finset E → Prop} (hp : Antitone P)
    {f : Finset E → ℝ} (hf : Monotone f) (hf0 : ∀ O, 0 ≤ f O)
    {I J : Finset E} (hloc : ∀ O, f O = f (O ∩ I)) (hIJ : I ⊆ J)
    (hB : ∀ e ∉ J, ∃ v ∈ S e, v ∈ B) :
    let μ := clusterWeight G S a ∅
    restrictedMean μ (fun O ↦ P O ∧ I ⊆ (touching S B O)ᶜ) f ≤
      boxMean (fun e ↦ constOn G (S e)) (constOn G ∅) a J f * restrictedMean μ P (fun _ ↦ 1) := by
  classical
  let := Fintype.ofFinite V
  intro μ
  have hpos : ∀ O, 0 < μ O := clusterWeight_pos ha _
  have hZ := sum_pos (s := univ) (fun O _ ↦ hpos O) univ_nonempty
  have hloc' (A : Finset E) (hA : I ⊆ A) (O) : f O = f (O ∩ A) := by
    rw [hloc, hloc (O ∩ A), inter_assoc, inter_eq_right.mpr hA]
  let m := boxMean (fun e ↦ constOn G (S e)) (constOn G ∅) a J f
  have hm : 0 ≤ m :=
    div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (hf0 _) (weight_pos (fun e : J ↦ ha e) _).le)
      (sum_nonneg fun _ _ ↦ (weight_pos (fun e : J ↦ ha e) _).le)
  let p := fun O ↦ if P O then (1 : ℝ) else 0
  have hp0 (O) : 0 ≤ p O := by simp only [p]; split <;> norm_num
  have hp' : Antitone p := by
    intro O O' h
    by_cases h' : P O'
    · simp [p, h', hp h h']
    · exact (show p O' = 0 from ite_eq_right h').le.trans (hp0 _)
  let g := fun O ↦ (touching S B O, O ∩ touching S B O)
  rw [restrictedMean, restrictedMean, mean, mean, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image g) (g := g)
      (fun O _ ↦ mem_image_of_mem g (mem_univ O)),
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ.image g) (g := g)
      (fun O _ ↦ mem_image_of_mem g (mem_univ O)), mul_sum]
  refine sum_le_sum fun y hy ↦ ?_
  obtain ⟨O, -, rfl⟩ := mem_image.mp hy
  let W := touching S B O
  have he : univ.filter (fun O' ↦ g O' = g O) =
      univ.filter (fun O' ↦ O' ∩ W = O ∩ W) := by
    refine filter_congr fun O' _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : touching S B O' = W := congrArg Prod.fst h
      have h2 : O' ∩ touching S B O' = O ∩ W := congrArg Prod.snd h
      rwa [h1] at h2
    · have h1 : touching S B O' = W := touching_eq_of_inter h
      exact Prod.ext h1 ((congrArg (O' ∩ ·) h1).trans h)
  rw [he]
  have hnonneg : 0 ≤ ∑ O' ∈ univ.filter (fun O' ↦ O' ∩ W = O ∩ W), p O' * μ O' :=
    sum_nonneg fun _ _ ↦ mul_nonneg (hp0 _) (hpos _).le
  by_cases hg : I ⊆ Wᶜ
  · have hs : Wᶜ ⊆ J := by
      intro i hi
      by_contra h
      obtain ⟨v, hv, hB⟩ := hB i h
      exact mem_compl.mp hi (mem_touching.mpr ⟨v, hv, .start hB⟩)
    have h1 := sum_le_of_touching (G := G) ha O hf hp' hp0 (hloc' _ hg)
    have h2 := freeBox_mono (K := fun e ↦ constOn G (S e)) (D := constOn G ∅)
      ha hs hf (hloc' _ hg)
    rw [freeBox_eq ha hf (hloc' _ hIJ)] at h2
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_right h2 hnonneg))
    exact le_of_eq (sum_congr rfl fun O' hO' ↦ by
      have hw : touching S B O' = W := touching_eq_of_inter (mem_filter.mp hO').2
      simp only [hw, hg, and_true, p, mul_ite, mul_one, mul_zero, μ])
  · refine le_trans (le_of_eq (sum_eq_zero fun O' hO' ↦ ?_)) (mul_nonneg hm hnonneg)
    have hw : touching S B O' = W := touching_eq_of_inter (mem_filter.mp hO').2
    simp [hw, hg]

end LGT.HomogeneousClusters

namespace LGT.RandomCluster

/-- Let `0 ≤ f ≤ 1`. If `P` implies `Q` outside of the event `B`, then the mean of `f` restricted to
`P` is at most that restricted to `Q` plus the probability of `B`. -/
theorem restrictedMean_le_of_exception {E : Type*} [Fintype E] {μ : Finset E → ℝ}
    (hμ : ∀ O, 0 < μ O) {f : Finset E → ℝ} (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1)
    {P Q B : Finset E → Prop} (hp : ∀ O, P O → ¬ B O → Q O) :
    restrictedMean μ P f ≤ restrictedMean μ Q f + restrictedMean μ B (fun _ ↦ 1) := by
  classical
  have hZ := sum_pos (s := univ) (fun O _ ↦ hμ O) univ_nonempty
  simp only [restrictedMean, mean, ← add_div, div_le_div_iff_of_pos_right hZ, ← sum_add_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hμ O).le
  by_cases h : P O ∧ ¬ B O
  · simp [h.1, h.2, hp O h.1 h.2]
  · split_ifs <;> first | tauto | linarith [hf0 O, hf1 O]

end LGT.RandomCluster

namespace LGT.SpaceTime

open HomogeneousClusters

variable {M r : ℕ} [NeZero M] [NeZero r] {K : Type*} [CommGroup K] [Fintype K]

local notation "E" => Bond 2 M (M * r)

/-- The event that the open bonds allow the twist `(γ, k)` is decreasing. -/
theorem slitSpins_antitone (γ : Fin 2 → K) (k : K) :
    Antitone (fun O : Finset E ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty) := by
  classical
  rintro O O' h ⟨g, hg⟩
  rw [slitSpins, mem_filter] at hg
  exact ⟨g, mem_filter.mpr ⟨hg.1, fun e he ↦ hg.2 e (h he)⟩⟩

/-- Let `(γ, k) ≠ 1`, and let `0 ≤ f ≤ 1` be an increasing function that only depends on the bonds
in `I ⊆ J`, where the ends of the bonds of `I` have a distance of at least `n` from all vertices
that belong to a bond outside of `J`. The mean of `f` restricted to the event `P` that the twist is
admitted is at most the mean of `f` in `J` with a free boundary times the probability of `P`, plus
the probability that there are both a connection by open bonds to the distance `n` and a chain of
bad cells to the distance `m`. Here `2 n < M` and `m ≤ M / 2`. -/
theorem restrictedMean_twist_le_free {γ : Fin 2 → K} {k : K} (h : γ ≠ 1 ∨ k ≠ 1)
    {n m : ℕ} (hn : 2 * n < M) (hm : m ≤ M / 2)
    {I J : Finset E} (hIJ : I ⊆ J)
    (hsep : ∀ i ∈ I, ∀ v ∈ ends i, ∀ u ∈ outerEnds J, (n : ℝ) ≤ dist r v u)
    {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    {f : Finset E → ℝ} (hf : Monotone f) (hloc : ∀ O, f O = f (O ∩ I))
    (hf0 : ∀ O, 0 ≤ f O) (hf1 : ∀ O, f O ≤ 1) :
    let P := fun O : Finset E ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty
    let B := fun O : Finset E ↦ (∃ y, Reach ends O (far (dist r) y n) y) ∧
      ∃ z, FarBad (IsBadCell r) CellAdj cellDist z m O
    let μ : Finset E → ℝ := clusterWeight K ends (odds q a b r) ∅
    restrictedMean μ P f ≤ boxMean (fun e ↦ constOn K (ends e)) (constOn K ∅)
      (odds q a b r) J f * prob K q a b r P + prob K q a b r B := by
  classical
  intro P B μ
  have hw : ∀ e : E, 0 < odds q a b r e := odds_pos hq ha hb (Nat.cast_pos.mpr (NeZero.pos _))
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos hw ∅
  have hgood (O) (hp : P O) (hb : ¬ B O) : I ⊆ (touching ends (outerEnds J) O)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro he
    obtain ⟨v, hv, hr⟩ := mem_touching.mp he
    exact (slitSpins_iff_of_not_mixed h hn hm hb).mp hp v
      (HomogeneousClusters.Reach.mono_start
        (fun u hu ↦ mem_far.mpr (hsep i hi v hv u hu)) hr)
  have he (e) (he : e ∉ J) : ∃ v ∈ ends e, v ∈ outerEnds J :=
    ⟨e.1, mem_ends.mpr (.inl rfl), mem_biUnion.mpr
      ⟨e, mem_compl.mpr he, mem_ends.mpr (.inl rfl)⟩⟩
  have h1 := restrictedMean_free_le (G := K) hw (slitSpins_antitone γ k) hf hf0 hloc hIJ he
  have h2 := restrictedMean_le_of_exception hμ hf0 hf1
    (Q := fun O ↦ P O ∧ I ⊆ (touching ends (outerEnds J) O)ᶜ)
    (P := P) (B := B) (fun O hp hb ↦ ⟨hp, hgood O hp hb⟩)
  exact h2.trans (add_le_add_left h1 _)

end LGT.SpaceTime

end
