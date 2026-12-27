/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HomogeneousClusters

/-!
# The effect of a wired boundary on random clusters

The random clusters `LGT.HomogeneousClusters.clusterWeight G S a B` of spins in a finite abelian
group `G` on a finite graph, with the spins on `B` equal to each other.

* `LGT.HomogeneousClusters.mean_unreached_le`: **where the cluster of `B` does not come, the
  clusters are at most those with a free boundary.** For an increasing `f ≥ 0` that does not depend
  on the cluster of `B` unless this contains a vertex of `Λ`, the mean of `f` over the
  configurations without such a vertex, with the wired set `B`, is at most the mean of `f` without
  a wired set.
* `LGT.HomogeneousClusters.mean_wired_sub_le`: so for `f ≤ 1` the two means differ by at most the
  probability that `B` is joined to `Λ`.
* `LGT.HomogeneousClusters.IsCollapse.mean_eq`: the wired set can be replaced by one vertex, and the
  bonds inside of it can be removed.

*Proof of the first statement.* Let `C` be the cluster of `B`. Given `C` and the open bonds that
touch it, the other bonds have the weight of the free model in which all bonds that touch `C` are
closed, and this condition is decreasing.

This is standard. The file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.HomogeneousClusters

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {a : E → ℝ} {B : Finset V}

section Touching

variable (S B)

open scoped Classical in
/-- The bonds with an end in the cluster of `B`. -/
def touching (O : Finset E) : Finset E := univ.filter fun e ↦ ∃ v ∈ S e, Reach S O B v

variable {S B}

theorem mem_touching {O : Finset E} {e : E} :
    e ∈ touching S B O ↔ ∃ v ∈ S e, Reach S O B v := by simp [touching]

/-- The cluster depends on the open bonds that touch it only. -/
theorem reach_iff_of_inter {O O' : Finset E} (h : O' ∩ touching S B O = O ∩ touching S B O)
    (v : V) : Reach S O' B v ↔ Reach S O B v := by
  have h1 : ∀ e ∈ touching S B O, (e ∈ O' ↔ e ∈ O) := fun e he ↦ by
    have := congrArg (e ∈ ·) h
    simpa [he] using this
  constructor
  · intro hv
    induction hv with
    | start hv => exact .start hv
    | step _ he hu hv ih => exact .step ih ((h1 _ (mem_touching.2 ⟨_, hu, ih⟩)).1 he) hu hv
  · intro hv
    induction hv with
    | start hv => exact .start hv
    | step hr he hu hv ih => exact .step ih ((h1 _ (mem_touching.2 ⟨_, hu, hr⟩)).2 he) hu hv

theorem touching_eq_of_inter {O O' : Finset E} (h : O' ∩ touching S B O = O ∩ touching S B O) :
    touching S B O' = touching S B O := by
  ext e
  simp only [mem_touching, reach_iff_of_inter h]

theorem inter_touching_eq_comm {O O' : Finset E} :
    O' ∩ touching S B O = O ∩ touching S B O ↔ O ∩ touching S B O' = O' ∩ touching S B O' :=
  ⟨fun h ↦ by rw [touching_eq_of_inter h, h], fun h ↦ by rw [touching_eq_of_inter h, h]⟩

theorem apply_eq_of_reach {O : Finset E} {g : V → G}
    (hg : g ∈ comp (fun e ↦ constOn G (S e)) (constOn G B) O) {b : V} (hb : b ∈ B) {v : V}
    (hv : Reach S O B v) : g v = g b := by
  obtain ⟨h1, h2⟩ := mem_comp.1 hg
  induction hv with
  | start hv => exact h1 _ hv _ hb
  | step _ he hu hv ih => exact (h2 _ he _ hv _ hu).trans ih

open scoped Classical in
/-- **The number of the spins** factorizes into the cluster of `B` and the free spins without the
bonds that touch it. -/
theorem card_comp_mul {O : Finset E} (hB : B.Nonempty) :
    Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) *
        Nat.card ({v // Reach S O B v} → G) =
      Nat.card G * Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅)
        (O \ touching S B O)) := by
  obtain ⟨b, hb⟩ := hB
  have hout : ∀ e ∈ O \ touching S B O, ∀ v ∈ S e, ¬Reach S O B v := fun e he v hv h ↦
    (mem_sdiff.1 he).2 (mem_touching.2 ⟨v, hv, h⟩)
  rw [← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦
        (x.1.val b, ⟨fun v ↦ if h : Reach S O B v then x.2 ⟨v, h⟩ else x.1.val v, ?_⟩)
      invFun := fun x ↦ (⟨fun v ↦ if Reach S O B v then x.1 else x.2.val v, ?_⟩, fun v ↦ x.2.val v)
      left_inv := ?_
      right_inv := ?_ }
  · refine mem_comp.2 ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ ?_⟩
    beta_reduce
    rw [dite_eq_right (hout e he u hu), dite_eq_right (hout e he v hv)]
    exact (mem_comp.1 x.1.property).2 e (mem_sdiff.1 he).1 u hu v hv
  · refine mem_comp.2 ⟨fun u hu v hv ↦ ?_, fun e he u hu v hv ↦ ?_⟩
    · beta_reduce
      rw [ite_eq_left (.start hu), ite_eq_left (.start hv)]
    · beta_reduce
      by_cases h : Reach S O B u
      · rw [ite_eq_left h, ite_eq_left (h.step he hu hv)]
      · have h' : ¬Reach S O B v := fun h' ↦ h (h'.step he hv hu)
        rw [ite_eq_right h, ite_eq_right h']
        refine (mem_comp.1 x.2.property).2 e (mem_sdiff.2 ⟨he, fun h2 ↦ ?_⟩) u hu v hv
        obtain ⟨w, hw, h3⟩ := mem_touching.1 h2
        exact h (h3.step he hw hu)
  · rintro ⟨⟨g, hg⟩, h⟩
    refine Prod.ext (Subtype.ext (funext fun v ↦ ?_)) (funext fun v ↦ ?_)
    · change (if Reach S O B v then g b else if h1 : Reach S O B v then h ⟨v, h1⟩ else g v) = g v
      split_ifs with h1
      exacts [(apply_eq_of_reach hg hb h1).symm, rfl]
    · change (if h1 : Reach S O B v then h ⟨v, h1⟩ else g v) = h v
      exact dite_eq_left v.property
  · rintro ⟨x, ⟨g, hg⟩⟩
    refine Prod.ext ?_ (Subtype.ext (funext fun v ↦ ?_))
    · change (if Reach S O B b then x else g b) = x
      exact ite_eq_left (.start hb)
    · change (if h1 : Reach S O B v then g v else if Reach S O B v then x else g v) = g v
      split_ifs <;> rfl

end Touching

/-- Given the bonds that touch the cluster of `B`, the weight is a multiple of the free weight of
the others. -/
theorem exists_clusterWeight_eq (ha : ∀ e, 0 < a e) (hB : B.Nonempty) (O : Finset E) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ O', O' ∩ touching S B O = O ∩ touching S B O →
      clusterWeight G S a B O' = κ * clusterWeight G S a ∅ (O' \ touching S B O) := by
  have hN : (0 : ℝ) < Nat.card ({v // Reach S O B v} → G) := Nat.cast_pos.2 Nat.card_pos
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  refine ⟨(∏ e ∈ O ∩ touching S B O, a e) * (Nat.card G / Nat.card ({v // Reach S O B v} → G)),
    mul_pos (prod_pos fun e _ ↦ ha e) (div_pos hG hN), fun O' h ↦ ?_⟩
  have h1 := card_comp_mul (G := G) (S := S) (O := O') hB
  rw [touching_eq_of_inter h] at h1
  simp only [reach_iff_of_inter h] at h1
  have h2 : (Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O') : ℝ) =
      Nat.card G / Nat.card ({v // Reach S O B v} → G) *
        Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) (O' \ touching S B O)) := by
    rw [div_mul_eq_mul_div, eq_div_iff hN.ne']
    exact_mod_cast h1
  rw [clusterWeight, clusterWeight, weight, weight, h2,
    ← prod_inter_mul_prod_sdiff O' (touching S B O), h]
  ring

/-- **Closed bonds** make increasing functions smaller. -/
theorem sum_disjoint_mul_le (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (hf : Monotone f)
    (T : Finset E) : ∑ O with Disjoint O T, clusterWeight G S a ∅ O * f O ≤
      mean (clusterWeight G S a ∅) f * ∑ O with Disjoint O T, clusterWeight G S a ∅ O := by
  classical
  set μ := clusterWeight G S a ∅ with hμ
  have hpos : ∀ O, 0 < μ O := clusterWeight_pos ha ∅
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hpos O) univ_nonempty
  have hμm : IsMonotoneWeight μ := isMonotoneWeight_weight _ _ ha
  have h1 := cov_nonneg hμm hf
    (f' := fun O ↦ if Disjoint O T then 0 else 1) fun O O' h ↦ by
      beta_reduce
      split_ifs with h2 h3
      exacts [le_rfl, zero_le_one, (h2 (disjoint_of_subset_left h ‹_›)).elim, le_rfl]
  have h2 : ∀ g : Finset E → ℝ, ∑ O, g O * (if Disjoint O T then 0 else 1) * μ O =
      ∑ O, g O * μ O - ∑ O with Disjoint O T, μ O * g O := fun g ↦ by
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun O _ ↦ ?_
    split_ifs <;> ring
  have h3 := h2 fun _ ↦ 1
  simp only [one_mul, mul_one] at h3
  rw [cov, mean, mean, mean, h2 f, h3, sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (by positivity)
    hZ] at h1
  rw [mean, div_mul_eq_mul_div, le_div_iff₀ hZ]
  have h4 : (∑ O, f O * μ O) * (∑ O, μ O - ∑ O with Disjoint O T, μ O) ≤
      (∑ O, f O * μ O - ∑ O with Disjoint O T, μ O * f O) * ∑ O, μ O :=
    le_of_mul_le_mul_right (by linarith) hZ
  linarith

open scoped Classical in
/-- **Where the cluster of the wired set does not come, the clusters are at most the free ones.** -/
theorem mean_unreached_le (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (h0 : ∀ O, 0 ≤ f O)
    (hf : Monotone f) (Λ : Finset V)
    (hloc : ∀ O, (∀ x ∈ Λ, ¬Reach S O B x) → f O ≤ f (O \ touching S B O)) :
    mean (clusterWeight G S a B) (fun O ↦ if ∃ x ∈ Λ, Reach S O B x then 0 else f O) ≤
      mean (clusterWeight G S a ∅) f := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · refine mean_mono (clusterWeight_pos ha _) fun O ↦ ?_
    split_ifs
    exacts [h0 O, le_rfl]
  have hpos := clusterWeight_pos (G := G) (S := S) ha
  have hm0 : 0 ≤ mean (clusterWeight G S a ∅) f := by
    rw [mean]
    exact div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (h0 O) (hpos _ O).le)
      (sum_nonneg fun O _ ↦ (hpos _ O).le)
  rw [mean, div_le_iff₀ (sum_pos (fun O _ ↦ hpos B O) univ_nonempty)]
  -- the sum over the configurations with the same cluster of `B`
  set r : Finset E → Finset E × Finset E := fun O ↦ (touching S B O, O ∩ touching S B O) with hr
  rw [← sum_fiberwise univ r, ← sum_fiberwise univ r (clusterWeight G S a B), mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rcases (univ.filter fun O ↦ r O = p).eq_empty_or_nonempty with he | ⟨O₀, hO₀⟩
  · rw [he, sum_empty, sum_empty, mul_zero]
  have hfib : (univ.filter fun O ↦ r O = p) =
      univ.filter fun O ↦ O ∩ touching S B O₀ = O₀ ∩ touching S B O₀ := by
    ext O
    rw [mem_filter, mem_filter, ← (mem_filter.1 hO₀).2]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      simp only [hr] at h1 h2
      rw [← h1, h2, h1]
    · refine Prod.ext (touching_eq_of_inter h) ?_
      change O ∩ touching S B O = _
      rw [touching_eq_of_inter h, h]
  rw [hfib]
  set T := touching S B O₀ with hT
  obtain ⟨κ, hκ, hw⟩ := exists_clusterWeight_eq (G := G) (S := S) ha hB O₀
  -- the sums over the free bonds
  have hbij : ∀ g : Finset E → ℝ, ∑ O with O ∩ T = O₀ ∩ T, g (O \ T) =
      ∑ O with Disjoint O T, g O := fun g ↦ by
    refine sum_nbij' (fun O ↦ O \ T) (fun O ↦ O ∪ O₀ ∩ T) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · exact fun O _ ↦ mem_filter.2 ⟨mem_univ _, sdiff_disjoint⟩
    · intro O hO
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 (mem_filter.1 hO).2, empty_union,
        inter_assoc, inter_self]
    · intro O hO
      rw [← (mem_filter.1 hO).2]
      exact sdiff_union_inter O T
    · intro O hO
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (mem_filter.1 hO).2,
        sdiff_eq_empty_iff_subset.2 inter_subset_right, union_empty]
  have hcond : ∀ O ∈ univ.filter fun O ↦ O ∩ T = O₀ ∩ T, touching S B O = T := fun O hO ↦
    touching_eq_of_inter (mem_filter.1 hO).2
  calc ∑ O with O ∩ T = O₀ ∩ T, (if ∃ x ∈ Λ, Reach S O B x then 0 else f O) *
        clusterWeight G S a B O
      ≤ ∑ O with O ∩ T = O₀ ∩ T, κ * (clusterWeight G S a ∅ (O \ T) * f (O \ T)) := by
        refine sum_le_sum fun O hO ↦ ?_
        rw [hw O (mem_filter.1 hO).2]
        have h1 : (if ∃ x ∈ Λ, Reach S O B x then 0 else f O) ≤ f (O \ T) := by
          split_ifs with h
          · exact h0 _
          · push Not at h
            have := hloc O h
            rwa [hcond O hO] at this
        nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hκ (hpos ∅ (O \ T))).le]
    _ = κ * ∑ O with Disjoint O T, clusterWeight G S a ∅ O * f O := by
        rw [← mul_sum, hbij fun O ↦ clusterWeight G S a ∅ O * f O]
    _ ≤ κ * (mean (clusterWeight G S a ∅) f * ∑ O with Disjoint O T, clusterWeight G S a ∅ O) :=
        mul_le_mul_of_nonneg_left (sum_disjoint_mul_le ha hf T) hκ.le
    _ = mean (clusterWeight G S a ∅) f *
        ∑ O with O ∩ T = O₀ ∩ T, clusterWeight G S a B O := by
        rw [← hbij, mul_left_comm, mul_sum]
        congr 1
        exact sum_congr rfl fun O hO ↦ (hw O (mem_filter.1 hO).2).symm

open scoped Classical in
/-- **Free and wired boundary.** -/
theorem mean_wired_sub_le (ha : ∀ e, 0 < a e) {f : Finset E → ℝ} (h0 : ∀ O, 0 ≤ f O)
    (h1 : ∀ O, f O ≤ 1) (hf : Monotone f) (Λ : Finset V)
    (hloc : ∀ O, (∀ x ∈ Λ, ¬Reach S O B x) → f O ≤ f (O \ touching S B O)) :
    mean (clusterWeight G S a B) f ≤ mean (clusterWeight G S a ∅) f +
      mean (clusterWeight G S a B) fun O ↦ if ∃ x ∈ Λ, Reach S O B x then 1 else 0 := by
  have hpos := clusterWeight_pos (G := G) (S := S) ha B
  have h2 := mean_unreached_le (G := G) ha h0 hf Λ hloc
  refine le_trans ?_ (add_le_add_left h2 _)
  rw [mean, mean, mean, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦ ?_) (sum_nonneg fun O _ ↦ (hpos O).le)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hpos O).le
  split_ifs
  · linarith [h1 O]
  · linarith

/-! ### The wired set as one vertex -/

section Collapse

variable {U E₀ : Type*} [Fintype U] [Fintype E₀] [DecidableEq E₀]

/-- The map `φ` makes one vertex of `B` and is injective outside; `ι` are the bonds of the new
graph, and all other bonds are inside of `B`. -/
structure IsCollapse (S : E → Finset V) (B : Finset V) (S₀ : E₀ → Finset U) (φ : V → U)
    (ι : E₀ ↪ E) : Prop where
  surj : Function.Surjective φ
  eq_iff : ∀ v w, φ v = φ w ↔ v = w ∨ v ∈ B ∧ w ∈ B
  mem_iff : ∀ e u, u ∈ S₀ e ↔ ∃ v ∈ S (ι e), φ v = u
  inside : ∀ e, (∀ e₀, ι e₀ ≠ e) → S e ⊆ B

variable {S₀ : E₀ → Finset U} {φ : V → U} {ι : E₀ ↪ E}

open scoped Classical in
/-- The open bonds of the new graph. -/
def restrictBonds (ι : E₀ ↪ E) (O : Finset E) : Finset E₀ := univ.filter fun e ↦ ι e ∈ O

theorem mem_restrictBonds {O : Finset E} {e : E₀} : e ∈ restrictBonds ι O ↔ ι e ∈ O := by
  simp [restrictBonds]

theorem IsCollapse.card_comp (H : IsCollapse S B S₀ φ ι) (O : Finset E) :
    Nat.card (comp (fun e ↦ constOn G (S₀ e)) (constOn G ∅) (restrictBonds ι O)) =
      Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) := by
  refine Nat.card_congr (Equiv.ofBijective (fun g ↦ ⟨fun v ↦ g.val (φ v), ?_⟩) ⟨?_, ?_⟩)
  · refine mem_comp.2 ⟨fun u hu v hv ↦ congrArg g.val ((H.eq_iff u v).2 (.inr ⟨hu, hv⟩)),
      fun e he u hu v hv ↦ ?_⟩
    by_cases h : ∃ e₀, ι e₀ = e
    · obtain ⟨e₀, rfl⟩ := h
      exact (mem_comp.1 g.property).2 e₀ (mem_restrictBonds.2 he) _ ((H.mem_iff _ _).2 ⟨u, hu, rfl⟩)
        _ ((H.mem_iff _ _).2 ⟨v, hv, rfl⟩)
    · push Not at h
      exact congrArg g.val ((H.eq_iff u v).2 (.inr ⟨H.inside e h hu, H.inside e h hv⟩))
  · intro g g' h
    refine Subtype.ext (funext fun u ↦ ?_)
    obtain ⟨v, rfl⟩ := H.surj u
    exact congrFun (congrArg Subtype.val h) v
  · rintro ⟨g, hg⟩
    obtain ⟨h1, h2⟩ := mem_comp.1 hg
    have h3 : ∀ v w, φ v = φ w → g v = g w := fun v w h ↦ by
      rcases (H.eq_iff v w).1 h with rfl | ⟨hv, hw⟩
      exacts [rfl, h1 v hv w hw]
    have h4 : ∀ v, g (Function.surjInv H.surj (φ v)) = g v := fun v ↦
      h3 _ _ (Function.surjInv_eq H.surj (φ v))
    refine ⟨⟨fun u ↦ g (Function.surjInv H.surj u), mem_comp.2
      ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e he u hu v hv ↦ ?_⟩⟩,
        Subtype.ext (funext h4)⟩
    obtain ⟨u', hu', rfl⟩ := (H.mem_iff e u).1 hu
    obtain ⟨v', hv', rfl⟩ := (H.mem_iff e v).1 hv
    beta_reduce
    rw [h4, h4]
    exact h2 _ (mem_restrictBonds.1 he) _ hu' _ hv'

/-- **The wired set as one vertex.** -/
theorem IsCollapse.mean_eq (H : IsCollapse S B S₀ φ ι) (ha : ∀ e, 0 < a e)
    (F : Finset E₀ → ℝ) : mean (clusterWeight G S a B) (fun O ↦ F (restrictBonds ι O)) =
      mean (clusterWeight G S₀ (fun e ↦ a (ι e)) ∅) F := by
  classical
  set R : Finset E := univ.map ι with hR
  set c : ℝ := ∑ O ∈ Rᶜ.powerset, ∏ e ∈ O, a e with hc
  have hc0 : 0 < c := sum_pos (fun O _ ↦ prod_pos fun e _ ↦ ha e) ⟨∅, empty_mem_powerset _⟩
  have hinter : ∀ O : Finset E, O ∩ R = (restrictBonds ι O).map ι := fun O ↦ by
    ext e
    simp only [hR, mem_inter, mem_map, mem_univ, true_and, mem_restrictBonds]
    constructor
    · rintro ⟨h, e₀, rfl⟩
      exact ⟨e₀, h, rfl⟩
    · rintro ⟨e₀, h, rfl⟩
      exact ⟨h, e₀, rfl⟩
  have hw : ∀ O, clusterWeight G S a B O = (∏ e ∈ O \ R, a e) *
      clusterWeight G S₀ (fun e ↦ a (ι e)) ∅ (restrictBonds ι O) := fun O ↦ by
    rw [clusterWeight, clusterWeight, weight, weight, H.card_comp, ← prod_inter_mul_prod_sdiff O R,
      hinter, prod_map]
    ring
  have key : ∀ F : Finset E₀ → ℝ, ∑ O, F (restrictBonds ι O) * clusterWeight G S a B O =
      c * ∑ O, F O * clusterWeight G S₀ (fun e ↦ a (ι e)) ∅ O := fun F ↦ by
    rw [← sum_fiberwise univ (restrictBonds ι), mul_sum]
    refine sum_congr rfl fun O₀ _ ↦ ?_
    rw [hc, sum_mul]
    refine sum_nbij' (fun O ↦ O \ R) (fun O ↦ O ∪ O₀.map ι) ?_ ?_ ?_ ?_ ?_
    · exact fun O _ ↦ mem_powerset.2 fun e he ↦ mem_compl.2 (mem_sdiff.1 he).2
    · intro O hO
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext e
      rw [mem_restrictBonds, mem_union, mem_map' ι]
      refine or_iff_right fun h ↦ mem_compl.1 (mem_powerset.1 hO h) ?_
      exact mem_map_of_mem ι (mem_univ e)
    · intro O hO
      rw [← (mem_filter.1 hO).2, ← hinter]
      exact sdiff_union_inter O R
    · intro O hO
      have h1 : Disjoint O R := disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he)
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint h1, sdiff_eq_empty_iff_subset.2
        (map_subset_map.2 (subset_univ O₀)), union_empty]
    · intro O hO
      rw [hw, (mem_filter.1 hO).2]
      ring
  have h1 := key fun _ ↦ 1
  simp only [one_mul] at h1
  rw [mean, mean, key, h1, mul_div_mul_left _ _ hc0.ne']

/-- Clusters in the new graph, if the wired set is a part of the set at which they start. -/
theorem IsCollapse.reach_iff [DecidableEq U] (H : IsCollapse S B S₀ φ ι) {O : Finset E}
    {b : Finset V} (hb : B ⊆ b) (v : V) :
    Reach S₀ (restrictBonds ι O) (b.image φ) (φ v) ↔ Reach S O b v := by
  have h0 : ∀ v w, φ v = φ w → Reach S O b v → Reach S O b w := fun v w h hv ↦ by
    rcases (H.eq_iff v w).1 h with rfl | ⟨-, hw⟩
    exacts [hv, .start (hb hw)]
  constructor
  · intro h
    have key : ∀ u, Reach S₀ (restrictBonds ι O) (b.image φ) u → ∀ v, φ v = u → Reach S O b v :=
      fun u hu ↦ by
        induction hu with
        | start hu =>
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
          exact fun v hv ↦ h0 w v hv.symm (.start hw)
        | step _ he hu hw ih =>
          obtain ⟨u', hu', h1⟩ := (H.mem_iff _ _).1 hu
          obtain ⟨w', hw', h2⟩ := (H.mem_iff _ _).1 hw
          exact fun v hv ↦ h0 w' v (h2.trans hv.symm)
            (.step (ih u' h1) (mem_restrictBonds.1 he) hu' hw')
    exact key _ h v rfl
  · intro h
    induction h with
    | start hv => exact .start (mem_image_of_mem φ hv)
    | @step u w e _ he hu hw ih =>
      by_cases h : ∃ e₀, ι e₀ = e
      · obtain ⟨e₀, rfl⟩ := h
        exact .step ih (mem_restrictBonds.2 he) ((H.mem_iff _ _).2 ⟨u, hu, rfl⟩)
          ((H.mem_iff _ _).2 ⟨w, hw, rfl⟩)
      · push Not at h
        exact .start (mem_image_of_mem φ (hb (H.inside e h hw)))

/-- A connection in the graph is one in the new graph. -/
theorem IsCollapse.reach_of_reach (H : IsCollapse S B S₀ φ ι) {O : Finset E} {x v : V}
    (h : Reach S O {x} v) : Reach S₀ (restrictBonds ι O) {φ x} (φ v) := by
  induction h with
  | start hv => rw [mem_singleton.1 hv]; exact .start (mem_singleton_self _)
  | @step u w e _ he hu hw ih =>
    by_cases h : ∃ e₀, ι e₀ = e
    · obtain ⟨e₀, rfl⟩ := h
      exact .step ih (mem_restrictBonds.2 he) ((H.mem_iff _ _).2 ⟨u, hu, rfl⟩)
        ((H.mem_iff _ _).2 ⟨w, hw, rfl⟩)
    · push Not at h
      rwa [← (H.eq_iff u w).2 (.inr ⟨H.inside e h hu, H.inside e h hw⟩)]

/-- A connection in the new graph is one in the graph, or it touches the wired set. -/
theorem IsCollapse.reach_or (H : IsCollapse S B S₀ φ ι) {O : Finset E} {x v : V}
    (h : Reach S₀ (restrictBonds ι O) {φ x} (φ v)) :
    Reach S O {x} v ∨ ∃ w ∈ B, Reach S O {x} w := by
  have key : ∀ u, Reach S₀ (restrictBonds ι O) {φ x} u →
      (∀ v, φ v = u → Reach S O {x} v) ∨ ∃ w ∈ B, Reach S O {x} w := fun u hu ↦ by
    have h0 : ∀ v w, φ v = φ w → Reach S O {x} v → Reach S O {x} w ∨ ∃ w ∈ B, Reach S O {x} w :=
      fun v w h hv ↦ by
        rcases (H.eq_iff v w).1 h with rfl | ⟨hv', -⟩
        exacts [.inl hv, .inr ⟨v, hv', hv⟩]
    induction hu with
    | start hu =>
      by_cases h : ∃ w ∈ B, Reach S O {x} w
      · exact .inr h
      · refine .inl fun v hv ↦ (h0 x v ?_ (.start (mem_singleton_self x))).resolve_right h
        rw [hv, mem_singleton.1 hu]
    | step _ he hu hw ih =>
      refine ih.elim (fun ih ↦ ?_) .inr
      obtain ⟨u', hu', h1⟩ := (H.mem_iff _ _).1 hu
      obtain ⟨w', hw', h2⟩ := (H.mem_iff _ _).1 hw
      have h3 := Reach.step (ih u' h1) (mem_restrictBonds.1 he) hu' hw'
      by_cases h : ∃ w ∈ B, Reach S O {x} w
      · exact .inr h
      · exact .inl fun v hv ↦ (h0 w' v (h2.trans hv.symm) h3).resolve_right h
  exact (key _ h).imp (fun h ↦ h v rfl) id

end Collapse

end LGT.HomogeneousClusters

end
