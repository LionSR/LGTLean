/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BadShellBound
import LGTLean.Net.ColourWeights
import LGTLean.Net.PlaquetteInfluence

/-!
# Bad shells are rare, for every finite abelian group

The random clusters of the plaquettes and links of a box for a finite abelian group `B` with `q`
elements (`LGTLean/Net/GroupShell.lean`), and the shell between two sub-boxes `K ⊂ K'`. All elements
outside of `K'` are given, with any values.

* `LGT.CubicCells.mean_closed_le`: the closed plaquettes of `K'` with all links and all plaquettes
  outside closed are dominated by the random clusters with `q` colours on the cubes of `K'` and one
  vertex for everything outside.
* `LGT.CubicCells.group_mean_notGood_le`: the conditional probability that the shell is not good is
  at most the probability of the event `LGT.CubicCells.IsBadDual` for these clusters and,
  independently, independent links.
* `LGT.CubicCells.exists_group_notGood_le`: **this probability is at most `C N³ e^{-c N}` for a
  shell of the width `N`**, if the connections of the clusters with `q` colours in `K'` decay
  exponentially, and the links in space are open with a small rate. The constants do not depend on
  the time step, on the boxes, or on the values outside.

The decay of the clusters is a hypothesis here. The combinatorial part is that for the group with
two elements, `LGTLean/Net/BadShellBound.lean`. This file mentions no quantum model; it belongs in
QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace FactorClusters

open SpinClusters

variable {E : Type*} [Fintype E] [DecidableEq E] {p p' : E → ℝ}

/-- Proportional factors give the same means. -/
theorem mean_congr_factor {f f' : ClusterFactor E} {c : ℝ} (hc : c ≠ 0) (h : ∀ O, f O = c * f' O)
    (F : Finset E → ℝ) : mean f p F = mean f' p F := by
  have h1 : ∀ O, weight f p O = c * weight f' p O := fun O ↦ by
    rw [weight, weight, h]
    ring
  rw [mean, mean]
  simp only [h1]
  rw [sum_congr rfl fun O _ ↦ mul_left_comm (F O) c _, ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ hc]

variable (E) in
/-- The factor of independent elements. -/
def oneFactor : ClusterFactor E where
  toFun _ := 1
  pos _ := one_pos
  anti _ := le_rfl
  mul_le _ _ := le_rfl

/-- **Independent elements**: the mean of an increasing function increases with the
probabilities. -/
theorem sum_bernoulli_mono (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (h : ∀ e, p e ≤ p' e)
    {F : Finset E → ℝ} (hF : Monotone F) :
    ∑ O, bernoulli p O * F O ≤ ∑ O, bernoulli p' O * F O := by
  have key : ∀ p : E → ℝ, mean (oneFactor E) p F = ∑ O, bernoulli p O * F O := fun p ↦ by
    have h1 : ∀ O, weight (oneFactor E) p O = bernoulli p O := fun O ↦ mul_one _
    rw [mean]
    simp only [h1]
    rw [sum_bernoulli, div_one]
    exact sum_congr rfl fun O _ ↦ mul_comm _ _
  rw [← key, ← key]
  exact mean_le_mean hp hp1 h hF

end FactorClusters

namespace CubicCells

open GroupClusters FactorClusters Clusters
open HomogeneousClusters (constOn clusterFactor oddsProb colourWeight colourWeight_nonneg
  isMultiplicative_colourWeight mean_mul_sum_colourWeight sum_joined_sets_le mem_comp_empty)
open SpinClusters (bernoulli outerValues outerValues_nonneg outerValues_le_one)

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-! ### The clusters with one vertex for the outside -/

variable (B) in
/-- The odds of a closed plaquette. -/
def colourOdds (q : BoxPlaq n → ℝ) (p : BoxPlaq n) : ℝ := Nat.card B * (1 - q p) / q p

omit [AddCommGroup B] [Finite B] in
theorem colourOdds_nonneg {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (hq1 : ∀ p, q p ≤ 1)
    (p : BoxPlaq n) : 0 ≤ colourOdds B q p :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hq1 p))) (hq0 p).le

omit [AddCommGroup B] [Finite B] in
theorem oddsProb_colourOdds {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p) (p : BoxPlaq n) :
    oddsProb (colourOdds B q) p = dualProb (Nat.card B) (q p) := by
  have := (hq0 p).ne'
  rw [oddsProb, colourOdds, dualProb]
  field_simp
  rw [add_comm]

variable (n) in
/-- The cubes outside of a sub-box and the exterior. -/
def outerCubeSet (lo hi : Fin 3 → ℕ) : Finset (Option (BoxCube n)) :=
  univ.filter fun v ↦ collapse lo hi v = none

theorem mem_outerCubeSet {lo hi : Fin 3 → ℕ} {v : Option (BoxCube n)} :
    v ∈ outerCubeSet n lo hi ↔ collapse lo hi v = none := by simp [outerCubeSet]

theorem collapse_eq_self {lo hi : Fin 3 → ℕ} {v : Option (BoxCube n)}
    (hv : v ∉ outerCubeSet n lo hi) : collapse lo hi v = v := by
  rw [mem_outerCubeSet] at hv
  unfold collapse at hv ⊢
  split_ifs with h
  · rfl
  · rw [ite_eq_right h] at hv
    exact (hv rfl).elim

/-- **One vertex for the outside**: the factor with a wired outside is that of the collapsed graph,
up to a constant. -/
theorem clusterFactor_collapse (lo hi : Fin 3 → ℕ) : ∃ c : ℝ, c ≠ 0 ∧ ∀ O : Finset (BoxPlaq n),
    clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅ O =
      c * clusterFactor (AddChar B ℂ) plaqEnds (outerCubeSet n lo hi) O := by
  classical
  let U := outerCubeSet n lo hi
  let W : Finset (Option (BoxCube n)) := U.erase none
  have hnone : none ∈ U := mem_outerCubeSet.2 (collapse_none fun ⟨_, h, _⟩ ↦ by cases h)
  have hends : ∀ p, subEnds (n := n) lo hi p = (plaqEnds p).image (collapse lo hi) := fun p ↦ by
    convert (image_plaqEnds lo hi p).symm
  refine ⟨Nat.card (W → AddChar B ℂ), Nat.cast_ne_zero.2 Nat.card_pos.ne', fun O ↦ ?_⟩
  suffices h : Nat.card (RandomCluster.comp (fun e : BoxPlaq n ↦ constOn (AddChar B ℂ)
      (subEnds lo hi e)) (constOn (AddChar B ℂ) ∅) O) = Nat.card (W → AddChar B ℂ) *
        Nat.card (RandomCluster.comp (fun e : BoxPlaq n ↦ constOn (AddChar B ℂ) (plaqEnds e))
          (constOn (AddChar B ℂ) U) O) by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h1
    exact h1
  rw [mul_comm, ← Nat.card_prod]
  have hcol : ∀ v, collapse lo hi v ∉ W := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    by_cases hU : v ∈ U
    · exact h1 (mem_outerCubeSet.1 hU)
    · rw [collapse_eq_self hU] at h2
      exact hU h2
  refine Nat.card_congr
    { toFun := fun g ↦ (⟨fun v ↦ g.val (collapse lo hi v), ?_⟩, fun v ↦ g.val v)
      invFun := fun x ↦ ⟨fun v ↦ if h : v ∈ W then x.2 ⟨v, h⟩ else x.1.val v, ?_⟩
      left_inv := fun g ↦ Subtype.ext (funext fun v ↦ ?_)
      right_inv := fun x ↦ Prod.ext (Subtype.ext (funext fun v ↦ ?_)) (funext fun v ↦ ?_) }
  · refine RandomCluster.mem_comp.2 ⟨fun u hu v hv ↦ ?_, fun e he u hu v hv ↦ ?_⟩
    · beta_reduce
      rw [mem_outerCubeSet.1 hu, mem_outerCubeSet.1 hv]
    · refine mem_comp_empty.1 g.property e he _ ?_ _ ?_ <;> rw [hends]
      exacts [mem_image_of_mem _ hu, mem_image_of_mem _ hv]
  · obtain ⟨h1, h2⟩ := RandomCluster.mem_comp.1 x.1.property
    -- the value at the image of a cube
    have h3 : ∀ v, x.1.val (collapse lo hi v) = x.1.val v := fun v ↦ by
      by_cases hv : v ∈ U
      · rw [mem_outerCubeSet.1 hv]
        exact h1 none hnone v hv
      · rw [collapse_eq_self hv]
    refine mem_comp_empty.2 fun e he u hu v hv ↦ ?_
    rw [hends] at hu hv
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    rw [dite_eq_right (hcol u'), dite_eq_right (hcol v'), h3, h3]
    exact h2 e he u' hu' v' hv'
  · by_cases hv : v ∈ W
    · exact dite_eq_left hv
    · refine (dite_eq_right hv).trans ?_
      by_cases hU : v ∈ U
      · have h4 : v = none := by
          by_contra h
          exact hv (mem_erase.2 ⟨h, hU⟩)
        subst h4
        exact congrArg g.val (mem_outerCubeSet.1 hnone)
      · exact congrArg g.val (collapse_eq_self hU)
  · refine (dite_eq_right (hcol v)).trans ?_
    by_cases hv : v ∈ U
    · rw [mem_outerCubeSet.1 hv]
      exact (RandomCluster.mem_comp.1 x.1.property).1 none hnone v hv
    · rw [collapse_eq_self hv]
  · exact dite_eq_left v.property

/-- The clusters with all outer bonds open, and those of the collapsed graph. -/
theorem mean_outer_le {lo hi : Fin 3 → ℕ} {d : BoxPlaq n → ℝ} (hd0 : ∀ p, 0 < d p)
    (hd1 : ∀ p, d p < 1) {F : Finset (BoxPlaq n) → ℝ} (hF : Monotone F) :
    mean (cubeFactor n B ∅) (outerValues (plaqSet n lo hi) d (plaqSet n lo hi)ᶜ)
        (fun ω ↦ F (ω ∩ plaqSet n lo hi)) ≤
      mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅) (outerValues (plaqSet n lo hi) d ∅)
        F := by
  classical
  set D := plaqSet n lo hi with hD
  -- the outside is wired
  obtain ⟨c, hc, h3⟩ := clusterFactor_collapse (n := n) (B := B) lo hi
  rw [mean_congr_factor hc h3]
  let K : BoxPlaq n → Subgroup (Option (BoxCube n) → AddChar B ℂ) := fun e ↦
    constOn (AddChar B ℂ) (plaqEnds e)
  let D₁ := RandomCluster.comp K (constOn (AddChar B ℂ) ∅) Dᶜ
  let D₂ := RandomCluster.comp K (constOn (AddChar B ℂ) (outerCubeSet n lo hi)) ∅
  have e1 := RandomCluster.mean_outerValues_eq_weight (K := K) (D := constOn (AddChar B ℂ) ∅)
    (I := D) (η := Dᶜ) (disjoint_left.2 fun p h h' ↦ mem_compl.1 h h') (fun p _ ↦ hd1 p)
      fun ω ↦ F (ω ∩ D)
  have e2 := RandomCluster.mean_outerValues_eq_weight (K := K)
    (D := constOn (AddChar B ℂ) (outerCubeSet n lo hi)) (I := D) (η := ∅)
      (disjoint_empty_left D) (fun p _ ↦ hd1 p) F
  have hsub : ∀ O : Finset D, (O.map (Function.Embedding.subtype _) ∪ Dᶜ) ∩ D =
      O.map (Function.Embedding.subtype _) := fun O ↦ by
    ext p
    simp only [mem_inter, mem_union, mem_map, Function.Embedding.subtype_apply, mem_compl]
    constructor
    · rintro ⟨h | h, h'⟩
      exacts [h, (h h').elim]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨.inl ⟨x, hx, rfl⟩, x.property⟩
  simp only [hsub] at e1
  simp only [union_empty] at e2
  have hle : D₂ ≤ D₁ := fun g hg ↦ ?_
  · have h4 := RandomCluster.mean_le_mean (K := fun e : D ↦ K e) (D := D₁) (D' := D₂)
      (a := fun e : D ↦ d e / (1 - d e)) (fun e ↦ div_pos (hd0 e) (sub_pos.2 (hd1 e))) hle
      (f := fun O : Finset D ↦ F (O.map (Function.Embedding.subtype _)))
      fun O O' h ↦ hF (map_subset_map.2 h)
    exact (le_of_eq e1).trans (h4.trans (le_of_eq e2.symm))
  have h4 := (RandomCluster.mem_comp.1 hg).1
  refine mem_comp_empty.2 fun e he u hu v hv ↦ ?_
  obtain ⟨h5, h6⟩ := collapse_eq_none_of_notMem (mt mem_plaqSet.2 (mem_compl.1 he))
  have h7 : ∀ x ∈ plaqEnds e, x ∈ outerCubeSet n lo hi := fun x hx ↦ by
    simp only [plaqEnds, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_outerCubeSet.2 h5, mem_outerCubeSet.2 h6]
  exact h4 u (h7 u hu) v (h7 v hv)

/-- **The closed plaquettes of a sub-box, with everything outside closed.** `F` is an increasing
function of the closed plaquettes of the sub-box. -/
theorem mean_closed_le {lo hi : Fin 3 → ℕ} {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p)
    (hq1 : ∀ p, q p < 1) {F : Finset (BoxPlaq n) → ℝ} (hF : Monotone F) :
    mean (groupFactor n B) (Sum.elim (fun p ↦ if p ∈ plaqSet n lo hi then q p else 0) fun _ ↦ 0)
        (fun O ↦ F (closedIn lo hi O)) *
      ∑ ω ∈ (plaqSet n lo hi).powerset,
        colourWeight (AddChar B ℂ) (subEnds lo hi) (colourOdds B q) ω ≤
      ∑ ω ∈ (plaqSet n lo hi).powerset, F ω *
        colourWeight (AddChar B ℂ) (subEnds lo hi) (colourOdds B q) ω := by
  classical
  have hcard : (1 : ℝ) ≤ Nat.card B := Nat.one_le_cast.2 Nat.card_pos
  set D := plaqSet n lo hi with hD
  set d : BoxPlaq n → ℝ := oddsProb (colourOdds B q) with hd
  have hd' : ∀ p, d p = dualProb (Nat.card B) (q p) := oddsProb_colourOdds hq0
  have hd0 : ∀ p, 0 < d p := fun p ↦ by rw [hd']; exact dualProb_pos hcard (hq0 p).le (hq1 p)
  have hd1 : ∀ p, d p < 1 := fun p ↦ by rw [hd']; exact dualProb_lt_one hcard (hq0 p) (hq1 p).le
  have hZ : 0 ≤ ∑ ω ∈ D.powerset, colourWeight (AddChar B ℂ) (subEnds lo hi) (colourOdds B q) ω :=
    sum_nonneg fun ω _ ↦ colourWeight_nonneg (colourOdds_nonneg hq0 fun p ↦ (hq1 p).le) ω
  rw [← mean_mul_sum_colourWeight (colourOdds_nonneg hq0 fun p ↦ (hq1 p).le) D F]
  refine mul_le_mul_of_nonneg_right ?_ hZ
  -- the law on the graph of the cubes
  have h1 : ∀ O : Finset (BoxPlaq n ⊕ BoxLink n), closedIn lo hi O = closedPart O ∩ D := fun O ↦ by
    ext p
    simp only [closedIn, closedPart, mem_filter, mem_inter, mem_univ, true_and, hD]
    exact and_comm
  have h2 : (fun p ↦ dualProb (Nat.card B) (if p ∈ D then q p else 0)) = outerValues D d Dᶜ :=
    funext fun p ↦ by
      by_cases hp : p ∈ D
      · simp only [outerValues, hp, ite_true, hd']
      · simp only [outerValues, hp, ite_false, mem_compl, not_false_eq_true, ite_true,
          dualProb_zero hcard]
  simp only [h1]
  have h3 := mean_closedPart_eq (B := B) (p := fun p ↦ if p ∈ D then q p else 0)
    (fun p ↦ by split_ifs; exacts [(hq0 p).le, le_rfl])
    (fun p ↦ by split_ifs; exacts [(hq1 p).le, zero_le_one]) fun ω ↦ F (ω ∩ D)
  rw [h2] at h3
  rw [h3]
  exact mean_outer_le hd0 hd1 hF

/-! ### Shells that are not good -/

/-- The bound for two joined sets of cubes, for `q` colours. -/
theorem hasJoinBound_colour {lo hi : Fin 3 → ℕ} {q : BoxPlaq n → ℝ} (hq0 : ∀ p, 0 < q p)
    (hq1 : ∀ p, q p ≤ 1) : HasJoinBound lo hi
      (colourWeight (AddChar B ℂ) (subEnds lo hi) (colourOdds B q)) (fun p ↦ 1 - q p)
      fun D₀ u v ↦ open scoped Classical in
        mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅)
          (outerValues D₀ (oddsProb (colourOdds B q)) ∅)
            fun O ↦ if Reach (subEnds lo hi) O {u} v then 1 else 0 := by
  classical
  intro D₀ _ b b' u v _ F hF F' hF' h h' D hD
  have hcard : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  have key := sum_joined_sets_le (G := AddChar B ℂ) (S := subEnds (n := n) lo hi)
    (a := colourOdds B q) (colourOdds_nonneg hq0 hq1)
    (fun e ↦ ⟨_, _, fun v ↦ by rw [subEnds, SpinClusters.bondEnds, mem_insert, mem_singleton]⟩)
    (s := fun p ↦ 1 - q p) (fun p ↦ sub_nonneg.2 (hq1 p)) (fun p ↦ by linarith [hq0 p])
    (fun p ↦ by
      have h1 := (hq0 p).ne'
      rw [card_char, colourOdds]
      refine le_of_eq ?_
      field_simp
      ring) hF hF' h h' hD
  convert key

open scoped Classical in
/-- **The conditional probability that a shell is not good.** `r` are bounds for the probabilities
of the links. -/
theorem group_mean_notGood_le {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hm : 0 < m) (hR : 0 < R) (hK : ∀ j, lo j ≤ hi j) (hn : ∀ j, hi' j ≤ n j)
    (hlo : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j)
    (hhi : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j)
    {P : BoxPlaq n ⊕ BoxLink n → ℝ} (hP0 : ∀ e, 0 ≤ P e) (hP1 : ∀ e, P e ≤ 1)
    (hq0 : ∀ p, 0 < P (.inl p)) (hq1 : ∀ p, P (.inl p) < 1) {r : BoxLink n → ℝ}
    (hr1 : ∀ l, r l < 1) (hPr : ∀ l, P (.inr l) ≤ r l) {ε : ℝ}
    (hε : ∑ O₁ ∈ (plaqSet n lo' hi').powerset, ∑ O₂ ∈ (linkSet n lo' hi').powerset with
        IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂,
        colourWeight (AddChar B ℂ) (subEnds lo' hi') (colourOdds B fun p ↦ P (.inl p)) O₁ *
          oddsWeight (fun l ↦ r l / (1 - r l)) O₂ ≤
      ε * ((∑ O ∈ (plaqSet n lo' hi').powerset,
          colourWeight (AddChar B ℂ) (subEnds lo' hi') (colourOdds B fun p ↦ P (.inl p)) O) *
        ∑ O ∈ (linkSet n lo' hi').powerset, oddsWeight (fun l ↦ r l / (1 - r l)) O))
    (η : Finset (BoxPlaq n ⊕ BoxLink n)) :
    mean (groupFactor n B) (outerValues (cellsIn lo' hi') P η) (fun O ↦
      if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1) ≤ ε := by
  have hr0 : ∀ l, 0 ≤ r l := fun l ↦ (hP0 _).trans (hPr l)
  set q : BoxPlaq n → ℝ := fun p ↦ P (.inl p) with hq
  set P' := outerValues (cellsIn lo' hi') P η with hP'
  have hP'0 := outerValues_nonneg (cellsIn (n := n) lo' hi') hP0 η
  have hP'1 := outerValues_le_one (cellsIn (n := n) lo' hi') hP1 η
  set D₁ := plaqSet n lo' hi' with hD₁
  set D₂ := linkSet n lo' hi' with hD₂
  set w₁ := colourWeight (AddChar B ℂ) (subEnds (n := n) lo' hi') (colourOdds B q) with hw₁
  set w₂ := oddsWeight (fun l : BoxLink n ↦ r l / (1 - r l)) with hw₂
  set Z₁ := ∑ O ∈ D₁.powerset, w₁ O with hZ₁
  set Z₂ := ∑ O ∈ D₂.powerset, w₂ O with hZ₂
  have hw₁0 : ∀ O, 0 ≤ w₁ O := colourWeight_nonneg (colourOdds_nonneg hq0 fun p ↦ (hq1 p).le)
  have hw₂0 : ∀ O, 0 ≤ w₂ O := oddsWeight_nonneg fun l ↦
    div_nonneg (hr0 l) (by linarith [hr1 l])
  have hZ₁0 : 0 < Z₁ := lt_of_lt_of_le (by
    have h : (HomogeneousClusters.colourCount (AddChar B ℂ) (subEnds (n := n) lo' hi') ∅ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (HomogeneousClusters.colourCount_pos ∅).ne'
    rw [hw₁, colourWeight, oddsWeight, prod_empty, one_mul, div_self h]
    exact one_pos) (single_le_sum (fun O _ ↦ hw₁0 O) (empty_mem_powerset D₁))
  have hZ₂0 : 0 < Z₂ := lt_of_lt_of_le (by
    rw [hw₂, oddsWeight, prod_empty]
    exact one_pos) (single_le_sum (fun O _ ↦ hw₂0 O) (empty_mem_powerset D₂))
  -- the event for all elements of `K'`
  set I : Finset (BoxPlaq n) → Finset (BoxLink n) → ℝ := fun O₁ O₂ ↦
    if IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂ then 1 else 0 with hI
  have hI0 : ∀ O₁ O₂, 0 ≤ I O₁ O₂ := fun O₁ O₂ ↦ by
    simp only [hI]; split_ifs <;> norm_num
  have hImono : ∀ {O₁ O₁' O₂ O₂'}, O₁ ⊆ O₁' → O₂ ⊆ O₂' → I O₁ O₂ ≤ I O₁' O₂' :=
    fun {O₁ O₁' O₂ O₂'} h1 h2 ↦ by
      by_cases h : IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂
      · simp only [hI, h, h.mono h1 h2, ite_true, le_refl]
      · simp only [hI, h, ite_false]
        exact hI0 O₁' O₂'
  set K : Finset (BoxPlaq n ⊕ BoxLink n) := univ.map (linkEmb n) with hKdef
  have hinl : ∀ p : BoxPlaq n, .inl p ∉ K := fun p h ↦ by
    obtain ⟨l, -, hl⟩ := mem_map.1 h
    exact Sum.inr_ne_inl hl
  have hinr : ∀ l : BoxLink n, .inr l ∈ K := fun l ↦ mem_map_of_mem (linkEmb n) (mem_univ l)
  have hclosed : ∀ O, closedIn lo' hi' (O \ K) = closedIn lo' hi' O := fun O ↦
    filter_congr fun p _ ↦ not_congr (by rw [mem_sdiff]; exact and_iff_left (hinl p))
  have hopen : ∀ O, openIn lo' hi' (O ∩ K) = openIn lo' hi' O := fun O ↦
    filter_congr fun l _ ↦ by rw [mem_inter]; exact and_iff_left (hinr l)
  -- the domination
  have h1 : mean (groupFactor n B) P' (fun O ↦
      if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1) ≤
        mean (groupFactor n B) P' fun O ↦
          I (closedIn lo' hi' (O \ K)) (openIn lo' hi' (O ∩ K)) := by
    refine mean_mono hP'0 hP'1 fun O ↦ ?_
    rw [hclosed, hopen]
    split_ifs with h
    · exact hI0 _ _
    · simp only [hI, isBadDual_of_notMem_goodShells hm hR hK hn hlo hhi h, ite_true, le_refl]
  set qD : BoxPlaq n ⊕ BoxLink n → ℝ :=
    Sum.elim (fun p ↦ if p ∈ D₁ then q p else 0) fun _ ↦ 0 with hqD
  have hqD0 : ∀ e, 0 ≤ qD e := by
    rintro (p | l)
    · simp only [hqD, Sum.elim_inl]; split_ifs; exacts [(hq0 p).le, le_rfl]
    · exact le_rfl
  have hqDP : ∀ e, qD e ≤ P' e := by
    rintro (p | l)
    · simp only [hqD, Sum.elim_inl]
      split_ifs with h
      · rw [hP', outerValues, ite_eq_left (mem_cellsIn_inl.2 (mem_plaqSet.1 h))]
      · exact hP'0 _
    · exact hP'0 _
  let J : Finset (BoxLink n) → ℝ := fun O₂ ↦
    mean (groupFactor n B) qD fun O ↦ I (closedIn lo' hi' O) O₂
  have h2 := mean_le_product (f := groupFactor n B) hP'0 hP'1 K hqD0 (fun e he ↦ by
      obtain ⟨l, -, rfl⟩ := mem_map.1 he; rfl) hqDP
    (F := fun A O ↦ I (closedIn lo' hi' O) (openIn lo' hi' A)) (fun _ _ ↦ hI0 _ _)
    (fun O A A' h ↦ hImono subset_rfl fun l hl ↦ mem_filter.2
      ⟨(mem_filter.1 hl).1, h (mem_filter.1 hl).2⟩)
    fun A O O' h ↦ hImono (fun p hp ↦ mem_filter.2
      ⟨(mem_filter.1 hp).1, fun h3 ↦ (mem_filter.1 hp).2 (h h3)⟩) subset_rfl
  simp only [hopen, hclosed] at h1 h2
  have h2' : mean (groupFactor n B) P' (fun O ↦ I (closedIn lo' hi' O) (openIn lo' hi' O)) ≤
      ∑ A, bernoulli P' A * J (openIn lo' hi' A) := h2
  -- the plaquettes
  have h3 : ∀ O₂, J O₂ * Z₁ ≤ ∑ O₁ ∈ D₁.powerset, I O₁ O₂ * w₁ O₁ := fun O₂ ↦
    mean_closed_le (B := B) (lo := lo') (hi := hi') hq0 hq1 (F := fun O₁ ↦ I O₁ O₂)
      fun O O' h ↦ hImono h subset_rfl
  have hJ : Monotone J := fun O O' h ↦ mean_mono hqD0 (fun e ↦ (hqDP e).trans (hP'1 e))
    fun _ ↦ hImono subset_rfl h
  -- the links
  set r' : BoxPlaq n ⊕ BoxLink n → ℝ := fun e ↦ if e ∈ cellsIn lo' hi' then
    Sum.elim q r e else 1 with hr'
  have h4 : ∑ A, bernoulli P' A * J (openIn lo' hi' A) ≤
      ∑ A, bernoulli r' A * J (openIn lo' hi' A) := by
    refine sum_bernoulli_mono hP'0 (fun e ↦ ?_) (fun e ↦ ?_) fun A A' h ↦ hJ fun l hl ↦
      mem_filter.2 ⟨(mem_filter.1 hl).1, h (mem_filter.1 hl).2⟩
    · simp only [hr']
      split_ifs
      · rcases e with p | l
        exacts [(hq1 p).le, (hr1 l).le]
      · exact le_rfl
    · by_cases h : e ∈ cellsIn lo' hi'
      · simp only [hr', outerValues, h, ite_true]
        rcases e with p | l
        exacts [le_rfl, hPr l]
      · simp only [hr', h, ite_false]
        exact hP'1 e
  have h5 : (∑ A, bernoulli r' A * J (openIn lo' hi' A)) * Z₂ = ∑ X ∈ D₂.powerset, w₂ X * J X :=
    sum_links_eq (P := r') (fun l hl ↦ by
      simp only [hr', mem_cellsIn_inr.2 hl, ite_true, Sum.elim_inr]) hr1 J
  refine (h1.trans (h2'.trans h4)).trans ?_
  refine le_of_mul_le_mul_right ?_ (mul_pos hZ₁0 hZ₂0)
  refine le_trans ?_ hε
  calc _ = ((∑ A, bernoulli r' A * J (openIn lo' hi' A)) * Z₂) * Z₁ := by ring
    _ = ∑ X ∈ D₂.powerset, w₂ X * (J X * Z₁) := by
        rw [h5, sum_mul]
        exact sum_congr rfl fun X _ ↦ by rw [mul_assoc]
    _ ≤ ∑ X ∈ D₂.powerset, w₂ X * ∑ O₁ ∈ D₁.powerset, I O₁ X * w₁ O₁ :=
        sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left (h3 X) (hw₂0 X)
    _ = ∑ O₁ ∈ D₁.powerset, ∑ X ∈ D₂.powerset, w₂ X * (I O₁ X * w₁ O₁) := by
        simp only [mul_sum]
        exact sum_comm
    _ = _ := by
        refine sum_congr rfl fun O₁ _ ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun O₂ _ ↦ ?_
        simp only [hI]
        split_ifs <;> ring

open scoped Classical in
/-- **Decay of the clusters with `q` colours** in the sub-box with the corners `lo`, `hi`, for two
cubes without the outside. -/
def HasColourFreeDecay (B : Type*) [AddCommGroup B] [Finite B] (τ : Fin 3) (m : ℕ)
    (lo hi : Fin 3 → ℕ) (q : BoxPlaq n → ℝ) (C₀ κ : ℝ) : Prop :=
  JoinFreeDecay τ m lo hi (fun D₀ u v ↦
    mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅)
      (outerValues D₀ (oddsProb (colourOdds B q)) ∅)
        fun O ↦ if Reach (subEnds lo hi) O {u} v then 1 else 0) C₀ κ

open scoped Classical in
/-- **Decay of the clusters with `q` colours**, for a cube and the outside. -/
def HasColourWiredDecay (B : Type*) [AddCommGroup B] [Finite B] (τ : Fin 3) (m : ℕ)
    (lo hi : Fin 3 → ℕ) (q : BoxPlaq n → ℝ) (C₀ κ : ℝ) : Prop :=
  JoinWiredDecay τ m lo hi (fun D₀ u v ↦
    mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅)
      (outerValues D₀ (oddsProb (colourOdds B q)) ∅)
        fun O ↦ if Reach (subEnds lo hi) O {u} v then 1 else 0) C₀ κ

open scoped Classical in
/-- **Bad shells are rare, for every finite abelian group.** See the module docstring. `N` is the
width of the shell in blocks; a block has one step in space and `m` steps in the direction `τ`. The
links in the direction `τ` are open with a probability of at most `1 - tanh (J / m)`, the others
with a probability of at most `r ≤ 2 s / m`. -/
theorem exists_group_notGood_le {J β C₀ κ₁ : ℝ} (hJ : 0 < J) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hκ₁ : 0 < κ₁) (A : ℕ) : ∃ s₀ C c : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (B : Type) [AddCommGroup B] [Finite B] (n lo hi lo' hi' : Fin 3 → ℕ) (τ : Fin 3) (m N : ℕ),
      0 < m → 0 < N → (∀ j, lo j ≤ hi j) → (∀ j, hi' j ≤ n j) →
      (∀ j, lo' j / blockSide τ m j + N ≤ lo j / blockSide τ m j) →
      (∀ j, hi j / blockSide τ m j + N ≤ hi' j / blockSide τ m j) →
      (∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + A * N) →
      ∀ s ∈ Set.Icc 0 s₀, ∀ r : ℝ, 0 ≤ r → r < 1 → r ≤ 2 * (1 / m * s) →
      ∀ P : BoxPlaq n ⊕ BoxLink n → ℝ, (∀ e, 0 ≤ P e) → (∀ e, P e ≤ 1) →
      (∀ p, 0 < P (.inl p) ∧ P (.inl p) < 1) →
      (∀ l, P (.inr l) ≤ linkProb τ (Real.tanh (1 / m * J)) r l) →
      (∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - P (.inl p)) →
      HasColourFreeDecay B τ m lo' hi' (fun p ↦ P (.inl p)) C₀ κ₁ →
      HasColourWiredDecay B τ m lo' hi' (fun p ↦ P (.inl p)) C₀ κ₁ →
      ∀ η : Finset (BoxPlaq n ⊕ BoxLink n),
        mean (groupFactor n B) (outerValues (cellsIn lo' hi') P η) (fun O ↦
          if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1) ≤
        C * N ^ 3 * Real.exp (-(c * N)) := by
  obtain ⟨s₀, C, c, hs₀, hC, hc, hsmall, H⟩ := exists_badDual_le hJ hβ hC₀ hκ₁ A
  refine ⟨s₀, C, c, hs₀, hC, hc, ?_⟩
  intro B _ _ n lo hi lo' hi' τ m N hm hN hle hbox hlower hupper hA s hs r hr hr1 hrs P hP0 hP1 hPI
    hPl hqt hfree hwired η
  by_cases hN16 : N < 16
  · -- small shells: the bound is at least one
    have hδ0 := outerValues_nonneg (cellsIn (n := n) lo' hi') hP0 η
    have hδ1 := outerValues_le_one (cellsIn (n := n) lo' hi') hP1 η
    refine ((mean_mono (G := fun _ ↦ 1) hδ0 hδ1 fun O ↦ ?_).trans
      (mean_const hδ0 hδ1 1).le).trans (hsmall N hN hN16)
    split_ifs <;> norm_num
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hq0 := fun p ↦ (hPI p).1
  have hq1 := fun p ↦ (hPI p).2
  have hne₁ : ∀ p : BoxPlaq n, (subEnds lo' hi' p).Nonempty := fun p ↦ ⟨_, mem_insert_self _ _⟩
  have h2 := H n lo hi lo' hi' τ m N hm (not_lt.1 hN16) hle hbox hlower hupper hA s hs r hr hr1 hrs
    _ (colourWeight_nonneg (colourOdds_nonneg (B := B) hq0 fun p ↦ (hq1 p).le))
    (isMultiplicative_colourWeight hne₁ _) _ _ (hasJoinBound_colour hq0 fun p ↦ (hq1 p).le) hqt
    hfree hwired
  exact group_mean_notGood_le (τ := τ) (R := N / 8) (ρ := N / 8) hm (by omega) hle hbox
    (fun j ↦ by have := hlower j; omega) (fun j ↦ by have := hupper j; omega) hP0 hP1 hq0 hq1
    (linkProb_lt_one hδ hr1) hPl (by convert h2 <;> rfl) η

end CubicCells

end LGT
