/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CubeBall
import LGTLean.Net.GroupBadShell
import LGTLean.Net.PottsMeans

/-!
# The decay of the clusters of cubes, from the space-time torus

The hypotheses `LGT.CubicCells.HasColourFreeDecay` and `LGT.CubicCells.HasColourWiredDecay` of
`LGTLean/Net/GroupBadShell.lean` for the clusters with `q` colours on the cubes of a sub-box, if the
clusters of the quantum Potts model on the space-time torus decay exponentially.

* `LGT.HomogeneousClusters.mean_embed_eq`: the clusters on a part of a graph are those on the graph
  with closed edges outside of the part.
* `LGT.HomogeneousClusters.mean_embed_reach_le`: the clusters on a part of a graph are at most those
  on the graph.
* `LGT.CubicCells.hasColourWiredDecay_of_torus`: a cube and the outside.
* `LGT.CubicCells.hasColourFreeDecay_of_torus`: two cubes, also at the surface of the sub-box. The
  graph of the cubes is a part of a large torus.
* `LGT.CubicCells.exists_group_notGood_le_of_torus`: **bad shells are rare for every finite abelian
  group, if the clusters on the torus decay exponentially.** The constants depend on the rate of
  this decay, on `J`, `β` and the shape of the shells only.
* `LGT.CubicCells.TorusDecay.mono`, `LGT.CubicCells.frequently_torusDecay`: the decay for one
  coupling in space gives the decay for all smaller ones with the same rate and the same time steps.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace HomogeneousClusters

open Clusters RandomCluster

variable {V E V₀ E₀ : Type*} [Fintype V] [Fintype E] [DecidableEq E] [Fintype V₀] [Fintype E₀]
  [DecidableEq E₀] {G : Type*} [CommGroup G] [Finite G] {S : E → Finset V} {S₀ : E₀ → Finset V₀}

/-- The random clusters with probabilities less than one, as weights. -/
theorem mean_eq_clusterWeight {p : E → ℝ} (hp1 : ∀ e, p e < 1) (B : Finset V)
    (F : Finset E → ℝ) : FactorClusters.mean (clusterFactor G S B) p F =
      DecisionTree.mean (clusterWeight G S (fun e ↦ p e / (1 - p e)) B) F := by
  set c : ℝ := ∏ e, (1 - p e) with hc
  have hc0 : c ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ (sub_pos.2 (hp1 e)).ne'
  have h1 : ∀ O, FactorClusters.weight (clusterFactor G S B) p O =
      c * clusterWeight G S (fun e ↦ p e / (1 - p e)) B O := fun O ↦ by
    have h2 : SpinClusters.bernoulli p O = c * ∏ e ∈ O, p e / (1 - p e) := by
      have h3 : ∏ e ∈ O, p e / (1 - p e) = ∏ e, if e ∈ O then p e / (1 - p e) else 1 := by
        rw [prod_ite_mem, univ_inter]
      rw [SpinClusters.bernoulli, h3, hc, ← prod_mul_distrib]
      refine prod_congr rfl fun e _ ↦ ?_
      split_ifs
      · rw [mul_div_cancel₀ _ (sub_pos.2 (hp1 e)).ne']
      · rw [mul_one]
    have h4 : clusterFactor G S B O =
        (Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) : ℝ) := rfl
    rw [FactorClusters.weight, h2, h4, clusterWeight, RandomCluster.weight, mul_assoc]
  rw [FactorClusters.mean, DecisionTree.mean]
  simp only [h1]
  rw [sum_congr rfl fun O _ ↦ mul_left_comm (F O) c _, ← mul_sum, ← mul_sum,
    mul_div_mul_left _ _ hc0]

omit [Fintype E] [Fintype E₀] in
/-- The factor of a part of a graph. -/
theorem clusterFactor_map {φ : V₀ → V} (hφ : Function.Injective φ) (ι : E₀ ↪ E) {O : Finset E₀}
    (hS : ∀ e ∈ O, ∀ v, v ∈ S (ι e) ↔ ∃ u ∈ S₀ e, φ u = v) :
    clusterFactor G S ∅ (O.map ι) =
      Nat.card ({v // v ∉ Set.range φ} → G) * clusterFactor G S₀ ∅ O := by
  classical
  suffices h : Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G ∅) (O.map ι)) =
      Nat.card ({v // v ∉ Set.range φ} → G) *
        Nat.card (comp (fun e ↦ constOn G (S₀ e)) (constOn G ∅) O) by
    have h1 := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h1
    exact h1
  rw [← Nat.card_prod]
  let ψ : V → (({v // v ∉ Set.range φ} → G) × (V₀ → G)) → G := fun v x ↦
    if h : v ∈ Set.range φ then x.2 h.choose else x.1 ⟨v, h⟩
  have hψ : ∀ u x, ψ (φ u) x = x.2 u := fun u x ↦ by
    have h : φ u ∈ Set.range φ := ⟨u, rfl⟩
    simp only [ψ, dite_eq_left h]
    rw [hφ h.choose_spec]
  refine Nat.card_congr
    { toFun := fun g ↦ (fun v ↦ g.val v, ⟨fun u ↦ g.val (φ u), ?_⟩)
      invFun := fun x ↦ ⟨fun v ↦ ψ v (x.1, x.2.val), ?_⟩
      left_inv := fun g ↦ Subtype.ext (funext fun v ↦ ?_)
      right_inv := fun x ↦ Prod.ext (funext fun v ↦ ?_) (Subtype.ext (funext fun u ↦ hψ u _)) }
  · refine mem_comp_empty.2 fun e he u hu v hv ↦ ?_
    exact mem_comp_empty.1 g.property (ι e) (mem_map_of_mem ι he) _ ((hS e he _).2 ⟨u, hu, rfl⟩) _
      ((hS e he _).2 ⟨v, hv, rfl⟩)
  · refine mem_comp_empty.2 fun e' he' u hu v hv ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_map.1 he'
    obtain ⟨u', hu', rfl⟩ := (hS e he _).1 hu
    obtain ⟨v', hv', rfl⟩ := (hS e he _).1 hv
    rw [hψ, hψ]
    exact mem_comp_empty.1 x.2.property e he u' hu' v' hv'
  · by_cases h : v ∈ Set.range φ
    · obtain ⟨u, rfl⟩ := h
      exact hψ u _
    · exact dite_eq_right h
  · exact dite_eq_right v.property

/-- **The clusters on a part of a graph** are those on the graph with closed edges outside. -/
theorem mean_embed_eq {φ : V₀ → V} (hφ : Function.Injective φ) (ι : E₀ ↪ E) {I : Finset E₀}
    (hS : ∀ e ∈ I, ∀ v, v ∈ S (ι e) ↔ ∃ u ∈ S₀ e, φ u = v) {p₀ : E₀ → ℝ} {p : E → ℝ}
    (hp : ∀ e ∈ I, p (ι e) = p₀ e) (F : Finset E → ℝ) :
    FactorClusters.mean (clusterFactor G S₀ ∅) (SpinClusters.outerValues I p₀ ∅)
        (fun O ↦ F (O.map ι)) =
      FactorClusters.mean (clusterFactor G S ∅) (SpinClusters.outerValues (I.map ι) p ∅) F := by
  set c : ℝ := (Nat.card ({v // v ∉ Set.range φ} → G) : ℝ) with hc
  have hc0 : 0 < c := Nat.cast_pos.2 Nat.card_pos
  -- both means as sums over the subsets of `I`
  let P : Finset E₀ → ℝ := fun O ↦ (∏ e ∈ I, if e ∈ O then p₀ e else 1 - p₀ e) *
    clusterFactor G S₀ ∅ O
  have e1 : ∀ F : Finset E₀ → ℝ, ∑ O, F O * FactorClusters.weight (clusterFactor G S₀ ∅)
      (SpinClusters.outerValues I p₀ ∅) O = ∑ O ∈ I.powerset, F O * P O := fun F ↦ by
    rw [FactorClusters.sum_outerValues]
    simp only [empty_sdiff, union_empty, P]
  have e2 : ∀ F : Finset E → ℝ, ∑ O, F O * FactorClusters.weight (clusterFactor G S ∅)
      (SpinClusters.outerValues (I.map ι) p ∅) O =
        c * ∑ O ∈ I.powerset, F (O.map ι) * P O := fun F ↦ by
    rw [FactorClusters.sum_outerValues, mul_sum]
    symm
    refine sum_bij (fun O _ ↦ O.map ι) (fun O hO ↦ mem_powerset.2 (map_subset_map.2
      (mem_powerset.1 hO))) (fun O _ O' _ h ↦ map_injective ι h) (fun A hA ↦ ?_) fun O hO ↦ ?_
    · obtain ⟨O, hO, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hA)
      exact ⟨O, mem_powerset.2 hO, rfl⟩
    · have hO := mem_powerset.1 hO
      have h2 := clusterFactor_map (G := G) hφ ι (S := S) (S₀ := S₀) (O := O) fun e he ↦
        hS e (hO he)
      have h3 : (∏ e ∈ I.map ι, if e ∈ O.map ι then p e else 1 - p e) =
          ∏ e ∈ I, if e ∈ O then p₀ e else 1 - p₀ e := by
        rw [prod_map]
        exact prod_congr rfl fun e he ↦ by simp only [mem_map', hp e he]
      simp only [empty_sdiff, union_empty, h2, h3, P, ← hc]
      ring
  have e1' := e1 fun _ ↦ 1
  have e2' := e2 fun _ ↦ 1
  simp only [one_mul] at e1' e2'
  rw [FactorClusters.mean, FactorClusters.mean, e1, e2, e1', e2', mul_div_mul_left _ _ hc0.ne']

open scoped Classical in
/-- **A part of a graph**: a connection has at most the probability in the whole graph. -/
theorem mean_embed_reach_le {φ : V₀ → V} (hφ : Function.Injective φ) (ι : E₀ ↪ E) {I : Finset E₀}
    (hS : ∀ e ∈ I, ∀ v, v ∈ S (ι e) ↔ ∃ u ∈ S₀ e, φ u = v) {p₀ : E₀ → ℝ} {p : E → ℝ}
    (hp : ∀ e ∈ I, p (ι e) = p₀ e) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (x y : V₀) :
    FactorClusters.mean (clusterFactor G S₀ ∅) (SpinClusters.outerValues I p₀ ∅)
        (fun O ↦ if Reach S₀ O {x} y then 1 else 0) ≤
      FactorClusters.mean (clusterFactor G S ∅) p
        fun O ↦ if Reach S O {φ x} (φ y) then 1 else 0 := by
  have hr : ∀ O ⊆ I, Reach S₀ O {x} y → Reach S (O.map ι) {φ x} (φ y) := fun O hO h ↦ by
    induction h with
    | start h => rw [mem_singleton.1 h]; exact .start (mem_singleton_self _)
    | step _ he hu hv ih =>
      exact ih.step (mem_map_of_mem ι he) ((hS _ (hO he) _).2 ⟨_, hu, rfl⟩)
        ((hS _ (hO he) _).2 ⟨_, hv, rfl⟩)
  have hr' : ∀ O, Reach S₀ (O ∩ I) {x} y → Reach S (O.map ι) {φ x} (φ y) := fun O h ↦
    (hr _ inter_subset_right h).mono (map_subset_map.2 inter_subset_left)
  have hq := SpinClusters.outerValues_nonneg (I.map ι) hp0 ∅
  have hq0 : ∀ e, 0 ≤ SpinClusters.outerValues I p₀ ∅ e ∧
      SpinClusters.outerValues I p₀ ∅ e ≤ 1 := fun e ↦ by
    by_cases he : e ∈ I
    · rw [SpinClusters.outerValues, ite_eq_left he, ← hp e he]
      exact ⟨hp0 _, hp1 _⟩
    · simp [SpinClusters.outerValues, he]
  have h1 : FactorClusters.mean (clusterFactor G S₀ ∅) (SpinClusters.outerValues I p₀ ∅)
      (fun O ↦ if Reach S₀ O {x} y then 1 else 0) ≤ FactorClusters.mean (clusterFactor G S ∅)
        (SpinClusters.outerValues (I.map ι) p ∅)
          fun O ↦ if Reach S O {φ x} (φ y) then 1 else 0 := by
    rw [← mean_embed_eq (G := G) hφ ι hS hp,
      FactorClusters.mean_outerValues_eq_of_agree (F := fun O ↦ if Reach S₀ O {x} y then (1 : ℝ)
        else 0) (G := fun O ↦ if Reach S₀ (O ∩ I) {x} y then (1 : ℝ) else 0) fun A hA ↦ by
          simp only [empty_sdiff, union_empty, inter_eq_left.2 hA]]
    refine FactorClusters.mean_mono (fun e ↦ (hq0 e).1) (fun e ↦ (hq0 e).2) fun O ↦ ?_
    by_cases h : Reach S₀ (O ∩ I) {x} y
    · rw [ite_eq_left h, ite_eq_left (hr' O h)]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  refine h1.trans (FactorClusters.mean_le_mean hq hp1 (fun e ↦ ?_) (monotone_reach _ _))
  rw [SpinClusters.outerValues]
  split_ifs with h2 h3
  exacts [le_rfl, (notMem_empty e h3).elim, hp0 e]

end HomogeneousClusters

namespace CubicCells

open Clusters HomogeneousClusters SpaceTime

variable {n : Fin 3 → ℕ} {τ : Fin 3} {lo hi : Fin 3 → ℕ} {r : ℕ} {B : Type*} [AddCommGroup B]
  [Finite B] {α β κ : ℝ} {q : BoxPlaq n → ℝ}

/-- The clusters of the quantum Potts model with the colours `B` and `r` steps in a unit of time
decay with the rate `κ`, in all large tori. -/
def TorusDecay (B : Type*) [AddCommGroup B] [Finite B] (r : ℕ) (α β κ : ℝ) : Prop :=
  ∀ (N M T : ℕ) [NeZero M] [NeZero T], IsLarge M T r (2 * N : ℕ) → ∀ x : Vertex 2 M T,
    radiusProb (AddChar B ℂ) ends (dist r) (odds (Nat.card B) α β r) N x ≤ Real.exp (-(κ * N))

variable (τ r B α β) in
/-- The closed plaquettes have the odds of the bonds of the quantum Potts model. -/
def HasPottsOdds (q : BoxPlaq n → ℝ) : Prop := ∀ i, 0 < q i ∧ q i < 1 ∧
  colourOdds B q i = if i.val.2 = τ then Nat.card B * (r : ℝ) / β else α / r

theorem exists_isLarge (hr : 0 < r) (R : ℕ) : ∃ M T : ℕ, 0 < M ∧ 0 < T ∧ R < M ∧ R < T ∧
    IsLarge M T r (R : ℕ) := by
  refine ⟨2 * R + 3, 2 * R * r + 3, by omega, by omega, by omega, ?_,
    isLarge_of_le le_rfl r le_rfl le_rfl⟩
  have := Nat.le_mul_of_pos_right (2 * R) hr
  omega

/-- A connection with the outside in the collapsed graph. -/
theorem reach_of_reach_collapse {O : Finset (BoxPlaq n)} {v : Option (BoxCube n)}
    (h : Reach (subEnds lo hi) O {none} v) : ∀ u, collapse lo hi u = v →
      Reach plaqEnds O (outerCubeSet n lo hi) u := by
  have hends : ∀ p, subEnds (n := n) lo hi p = (plaqEnds p).image (collapse lo hi) := fun p ↦ by
    convert (image_plaqEnds lo hi p).symm
  have key : ∀ u w, collapse lo hi u = collapse lo hi w →
      Reach plaqEnds O (outerCubeSet n lo hi) u → Reach plaqEnds O (outerCubeSet n lo hi) w :=
    fun u w h1 h2 ↦ by
      by_cases hw : w ∈ outerCubeSet n lo hi
      · exact .start hw
      · have hu : u ∉ outerCubeSet n lo hi := fun hu ↦
          hw (mem_outerCubeSet.2 (h1.symm.trans (mem_outerCubeSet.1 hu)))
        rw [collapse_eq_self hw, collapse_eq_self hu] at h1
        rwa [← h1]
  induction h with
  | start hv => exact fun u hu ↦ .start (mem_outerCubeSet.2 (hu.trans (mem_singleton.1 hv)))
  | step _ he hu hw ih =>
    intro u hu'
    rw [hends] at hu hw
    obtain ⟨a, ha, h1⟩ := mem_image.1 hu
    obtain ⟨b, hb, h2⟩ := mem_image.1 hw
    exact key b u (h2.trans hu'.symm) (.step (ih a h1) he ha hb)

/-- **A cube and the outside.** -/
theorem hasColourWiredDecay_of_torus (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hq : HasPottsOdds τ r B α β q) (H : TorusDecay B r α β κ) (hn : ∀ j, hi j ≤ n j) :
    HasColourWiredDecay B τ r lo hi q (Real.exp (3 * κ)) (κ / 2) := by
  classical
  intro c k hk hck
  have hq0 := fun i ↦ (hq i).1
  have ha0 := colourOdds_nonneg (B := B) hq0 fun i ↦ (hq i).2.1.le
  set P := FactorClusters.mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅)
    (SpinClusters.outerValues (plaqSet n lo hi) (oddsProb (colourOdds B q)) ∅)
      (fun O ↦ if Reach (subEnds lo hi) O {none} (some c) then 1 else 0) with hP
  by_cases hk5 : k < 5
  · -- short distances: the bound is at least one
    have h1 : P ≤ 1 := (FactorClusters.mean_mono (G := fun _ ↦ 1) (allowed_nonneg ha0 _)
      (allowed_le_one ha0 _) fun O ↦ by split_ifs <;> norm_num).trans
        (FactorClusters.mean_const (allowed_nonneg ha0 _) (allowed_le_one ha0 _) 1).le
    have h2 : (1 : ℝ) ≤ Real.exp (3 * κ) * Real.exp (-(κ / 2 * k)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk5.le
      nlinarith
    convert h1.trans h2
  -- the ball around the cube
  obtain ⟨N, hN⟩ : ∃ N, N = (k - 3) / 2 := ⟨_, rfl⟩
  have hball : HasBall τ lo hi r N c := fun j ↦ by
    obtain ⟨h1, h2⟩ := hck j
    have h0 := blockSide_pos (τ := τ) hr j
    have h3 : (cubeBlock τ r c j : ℕ) = c j / blockSide τ r j := rfl
    have hbs : (if j = τ then r else 1) = blockSide τ r j := rfl
    rw [h3] at h1 h2
    rw [hbs]
    set b := blockSide τ r j
    have e1 := Nat.div_add_mod (c j : ℕ) b
    have e2 := Nat.mod_lt (c j : ℕ) h0
    have e3 := Nat.div_add_mod (lo j) b
    have e4 := Nat.mod_lt (lo j) h0
    have e5 := Nat.mul_div_le (hi j) b
    have e6 := Nat.mul_le_mul_left b h1
    have e7 := Nat.mul_le_mul_left b h2
    rw [Nat.mul_add] at e6 e7
    have e8 : 2 * N * b + 3 * b ≤ b * k := by
      have : 2 * N + 3 ≤ k := by omega
      calc _ = b * (2 * N + 3) := by ring
        _ ≤ _ := Nat.mul_le_mul_left b this
    constructor <;> omega
  obtain ⟨c₀, hc₀, hcol⟩ := clusterFactor_collapse (n := n) (B := B) lo hi
  have hd : oddsProb (colourOdds B q) = fun i ↦ dualProb (Nat.card B) (q i) :=
    funext (oddsProb_colourOdds hq0)
  obtain ⟨M, T, hM, hT, -, -, hL⟩ := exists_isLarge hr (2 * N)
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero T := ⟨hT.ne'⟩
  have hI : interiorPlaqs n lo hi ⊆ plaqSet n lo hi := fun i hi' ↦
    mem_plaqSet.2 (mem_interiorPlaqs.1 hi').1
  have hW : ∀ v ∈ outerCubeSet n lo hi, cubeMap τ r (2 * N : ℕ) c v = none := fun v hv ↦ by
    rcases v with - | v
    · rfl
    refine collapse_of_not_lt fun h ↦ ?_
    have h1 : ∀ j, (lo j : ℤ) + 2 ≤ cubePoint v j ∧ cubePoint v j + 3 ≤ hi j := fun j ↦ by
      have := hball.near (isNear_of_lt (Nat.cast_pos.2 hr) h) j
      rwa [absPoint_relPoint] at this
    have h2 : InBox lo hi v := fun j ↦ by
      have := h1 j
      simp only [cubePoint] at this
      omega
    rw [mem_outerCubeSet, CubicCells.collapse_some h2] at hv
    cases hv
  have h1 := reach_wired_le (B := B) hn hball hI hr hα hβ (p := q)
    (fun i _ ↦ ⟨(hq i).1, (hq i).2.1⟩) hW (fun i _ ↦ (hq i).2.2) hL 0
  have h2 : P ≤ Real.exp (-(κ * N)) := by
    refine le_trans ?_ (h1.trans (H N M T hL 0))
    rw [hP, FactorClusters.mean_congr_factor hc₀ hcol, hd]
    have h3 : (fun i ↦ dualProb (Nat.card B) (q i)) = oddsProb (colourOdds B q) := hd.symm
    refine FactorClusters.mean_mono (by rw [h3]; exact allowed_nonneg ha0 _)
      (by rw [h3]; exact allowed_le_one ha0 _) fun O ↦ ?_
    by_cases h4 : Reach (subEnds lo hi) O {none} (some c)
    · have h5 := reach_of_reach_collapse h4 (some c) (by
        refine CubicCells.collapse_some fun j ↦ ?_
        have := hball j
        omega)
      rw [ite_eq_left h4, ite_eq_left h5]
    · rw [ite_eq_right h4]; split_ifs <;> norm_num
  have h3 : Real.exp (-(κ * N)) ≤ Real.exp (3 * κ) * Real.exp (-(κ / 2 * k)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (k : ℝ) ≤ 2 * N + 4 := by exact_mod_cast (by omega : k ≤ 2 * N + 4)
    nlinarith
  convert h2.trans h3

/-! ### The graph of the cubes as a part of a torus -/

/-- The position of a cube; the outside gets a place of its own. -/
def cubePos (v : Option (BoxCube n)) (j : Fin 3) : ℤ := v.elim (-1) fun c ↦ ((c j : ℕ) : ℤ)

/-- A point of the lattice in the torus. -/
def cubeTorusPoint (τ : Fin 3) (M T : ℕ) (z : Fin 3 → ℤ) : Vertex 2 M T :=
  (fun i ↦ (z (dirOf τ (some i)) : ZMod M), (z τ : ZMod T))

/-- The directions of the torus. -/
def dirEquiv (τ : Fin 3) : Option (Fin 2) ≃ Fin 3 :=
  Equiv.ofBijective (dirOf τ) ⟨dirOf_injective τ, dirOf_surjective τ⟩

theorem cubeTorusPoint_inj {M T : ℕ} {z z' : Fin 3 → ℤ} (hM : ∀ j, |z j - z' j| < M)
    (hT : ∀ j, |z j - z' j| < T)
    (h : cubeTorusPoint τ M T z = cubeTorusPoint τ M T z') : z = z' := by
  have key : ∀ (N : ℕ) (a b : ℤ), |a - b| < N → (a : ZMod N) = b → a = b := fun N a b h1 h2 ↦ by
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).1 h2.symm
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 h1
    omega
  funext j
  obtain ⟨o, rfl⟩ := dirOf_surjective τ j
  rcases o with - | i
  · exact key T _ _ (hT _) (Prod.ext_iff.1 h).2
  · exact key M _ _ (hM _) (congrFun (Prod.ext_iff.1 h).1 i)

theorem cubeTorusPoint_add_unit (M T : ℕ) (z : Fin 3 → ℤ) (o : Option (Fin 2)) :
    cubeTorusPoint τ M T (z + unit (dirOf τ o)) = cubeTorusPoint τ M T z + step o := by
  have h1 : ∀ o' : Option (Fin 2), unit (dirOf τ o) (dirOf τ o') = if o' = o then 1 else 0 :=
    fun o' ↦ by
      rw [show unit (dirOf τ o) (dirOf τ o') = if dirOf τ o' = dirOf τ o then 1 else 0 from
        Pi.single_apply _ _ _]
      simp only [(dirOf_injective τ).eq_iff]
  have h2 : τ = dirOf τ none := ((dirOf_eq_iff τ none).2 rfl).symm
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · change (((z + unit (dirOf τ o)) (dirOf τ (some i)) : ℤ) : ZMod M) = _ + _
    rw [Pi.add_apply, h1, Int.cast_add]
    congr 1
    rcases o with - | k
    · simp [step]
    · by_cases h : i = k
      · subst h; simp [step]
      · simp [step, h]
  · change (((z + unit (dirOf τ o)) τ : ℤ) : ZMod T) = _ + _
    rw [Pi.add_apply, Int.cast_add]
    congr 1
    have h3 := h1 none
    rw [← h2] at h3
    rw [h3]
    rcases o with - | k <;> simp [step]

theorem len_cubeTorusPoint_sub {M T : ℕ} {z z' : Fin 3 → ℤ} (hM : ∀ j, 2 * |z j - z' j| < M)
    (hT : ∀ j, 2 * |z j - z' j| < T) (j : Fin 3) :
    ((z j - z' j).natAbs : ℝ) / blockSide τ r j ≤
      dist r (cubeTorusPoint τ M T z) (cubeTorusPoint τ M T z') := by
  have key : ∀ (N : ℕ) (a : ℤ), 2 * |a| < N → ((a : ZMod N)).valMinAbs = a := fun N a h ↦ by
    have : NeZero N := ⟨by rintro rfl; have := abs_nonneg a; simp at h; omega⟩
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩
    · have := neg_abs_le a; omega
    · have := le_abs_self a; omega
  obtain ⟨o, rfl⟩ := dirOf_surjective τ j
  rcases o with - | i
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    have h2 : dirOf τ none = τ := (dirOf_eq_iff τ none).2 rfl
    have h3 : (cubeTorusPoint τ M T z - cubeTorusPoint τ M T z').2 =
        ((z τ - z' τ : ℤ) : ZMod T) := by
      rw [Int.cast_sub]; rfl
    rw [h3, key T _ (hT τ), h2, show blockSide τ r τ = r from ite_eq_left rfl]
  · refine le_trans ?_ (le_max_left _ _)
    have h2 : dirOf τ (some i) ≠ τ := fun h ↦ by simpa using (dirOf_eq_iff τ _).1 h
    have h3 : ((cubeTorusPoint τ M T z - cubeTorusPoint τ M T z').1 i) =
        ((z (dirOf τ (some i)) - z' (dirOf τ (some i)) : ℤ) : ZMod M) := by
      rw [Int.cast_sub]; rfl
    rw [show blockSide τ r (dirOf τ (some i)) = 1 from ite_eq_right h2, Nat.cast_one, div_one,
      Nat.cast_le, ← key M _ (hM (dirOf τ (some i))), ← h3]
    exact le_sup (f := fun i ↦
      ((cubeTorusPoint τ M T z - cubeTorusPoint τ M T z').1 i).valMinAbs.natAbs)
      (mem_univ i)

/-- **Two cubes**, also at the surface of the sub-box. -/
theorem hasColourFreeDecay_of_torus (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hq : HasPottsOdds τ r B α β q) (H : TorusDecay B r α β κ) :
    HasColourFreeDecay B τ r lo hi q (Real.exp (3 * κ)) (κ / 2) := by
  classical
  intro c c' hc hc' hcc
  have hq0 := fun i ↦ (hq i).1
  have ha0 := colourOdds_nonneg (B := B) hq0 fun i ↦ (hq i).2.1.le
  set P := FactorClusters.mean (clusterFactor (AddChar B ℂ) (subEnds lo hi) ∅)
    (SpinClusters.outerValues (innerPlaqs n lo hi) (oddsProb (colourOdds B q)) ∅)
      (fun O ↦ if Reach (subEnds lo hi) O {some c} (some c') then 1 else 0) with hP
  set D := blockDist (cubeBlock τ r c) (cubeBlock τ r c') with hD
  have hD0 : 0 ≤ D := _root_.dist_nonneg
  suffices h : P ≤ Real.exp (-(κ * (D - 2))) by
    have h2 : Real.exp (-(κ * (D - 2))) ≤ Real.exp (3 * κ) * Real.exp (-(κ / 2 * D)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hκ hD0])
    convert h.trans h2
  by_cases hD1 : D < 1
  · refine ((FactorClusters.mean_mono (G := fun _ ↦ 1) (allowed_nonneg ha0 _)
      (allowed_le_one ha0 _) fun O ↦ by split_ifs <;> norm_num).trans
        (FactorClusters.mean_const (allowed_nonneg ha0 _) (allowed_le_one ha0 _) 1).le).trans
          (Real.one_le_exp (by nlinarith))
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, ((N + 1 : ℕ) : ℝ) ≤ D ∧ D < N + 2 := by
    have h1 := Nat.floor_le hD0
    have h2 := Nat.lt_floor_add_one D
    have h3 : 1 ≤ ⌊D⌋₊ := (Nat.one_le_floor_iff _).2 (not_lt.1 hD1)
    obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le' h3
    rw [hN] at h1 h2
    exact ⟨N, h1, by push_cast at h2; linarith⟩
  -- a large torus
  obtain ⟨L, hLn⟩ : ∃ L, ∀ j, n j ≤ L := ⟨univ.sup n, fun j ↦ le_sup (mem_univ j)⟩
  obtain ⟨M, T, hM, hT, hM1, hT1, hL⟩ := exists_isLarge hr (2 * N + 2 * L + 4)
  have hL' : IsLarge M T r (2 * N : ℕ) := by
    have h1 : ((2 * N : ℕ) : ℝ) ≤ ((2 * N + 2 * L + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) r)
    have h3 := hL.space
    have h4 := hL.time
    exact ⟨by linarith, by linarith⟩
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero T := ⟨hT.ne'⟩
  have hpos : ∀ v : Option (BoxCube n), ∀ j, -1 ≤ cubePos v j ∧ cubePos v j < L + 1 := fun v j ↦ by
    rcases v with - | v
    · simp only [cubePos, Option.elim]; omega
    · have h1 := (v j).isLt
      have h2 := hLn j
      simp only [cubePos, Option.elim]; omega
  have hcell : ∀ (i : BoxPlaq n) j, 0 ≤ (cellPoint i).1 j ∧ (cellPoint i).1 j < L + 1 :=
    fun i j ↦ by
    have h1 := (i.val.1 j).isLt
    have h2 := hLn j
    simp only [cellPoint]; omega
  let φ : Option (BoxCube n) → Vertex 2 M T := fun v ↦ cubeTorusPoint τ M T (cubePos v)
  have hφ : Function.Injective φ := fun v v' h ↦ by
    have h1 := cubeTorusPoint_inj
      (fun j ↦ by have := hpos v j; have := hpos v' j; rw [abs_lt]; omega)
      (fun j ↦ by have := hpos v j; have := hpos v' j; rw [abs_lt]; omega) h
    rcases v with - | v <;> rcases v' with - | v'
    · rfl
    · have := congrFun h1 0; simp only [cubePos, Option.elim] at this; omega
    · have := congrFun h1 0; simp only [cubePos, Option.elim] at this; omega
    · refine congrArg some (funext fun j ↦ Fin.ext ?_)
      have := congrFun h1 j; simp only [cubePos, Option.elim] at this; omega
  let ι : BoxPlaq n ↪ SpaceTime.Bond 2 M T :=
    { toFun := fun i ↦ (cubeTorusPoint τ M T ((cellPoint i).1 - unit i.val.2),
        (dirEquiv τ).symm i.val.2)
      inj' := fun i i' h ↦ by
        have h2 : i.val.2 = i'.val.2 := (dirEquiv τ).symm.injective (Prod.ext_iff.1 h).2
        have h1 := (Prod.ext_iff.1 h).1
        beta_reduce at h1
        rw [h2] at h1
        have h3 := cubeTorusPoint_inj (fun j ↦ by
            have := hcell i j; have := hcell i' j
            rw [Pi.sub_apply, Pi.sub_apply, abs_lt]; omega) (fun j ↦ by
            have := hcell i j; have := hcell i' j
            rw [Pi.sub_apply, Pi.sub_apply, abs_lt]; omega) h1
        have h4 := sub_left_injective h3
        refine Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) h2)
        have := congrFun h4 j
        simp only [cellPoint] at this
        omega }
  have hS : ∀ i ∈ innerPlaqs n lo hi, ∀ v, v ∈ ends (ι i) ↔
      ∃ u ∈ subEnds lo hi i, φ u = v := fun i hi' v ↦ by
    have h1 := (mem_filter.1 hi').2
    have h2 : ∀ w : Option (BoxCube n), collapse lo hi w ≠ none → collapse lo hi w = w :=
      fun w hw ↦ by
        by_contra h
        exact hw (collapse_none fun h3 ↦ h (ite_eq_left h3))
    have h3 : subEnds lo hi i = {plaqSrc i, plaqDst i} := by
      have h4 : subEnds lo hi i = {collapse lo hi (plaqSrc i), collapse lo hi (plaqDst i)} := rfl
      rw [h4, mem_insert, mem_singleton, not_or] at h1
      rw [h4, h2 _ (Ne.symm h1.1), h2 _ (Ne.symm h1.2)]
    rw [h3] at h1 ⊢
    rw [mem_insert, mem_singleton, not_or] at h1
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h1.1)
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h1.2)
    have hu' : (cellPoint i).1 - unit i.val.2 = cubePos (some u) := funext (cubeAt_eq_some.1 hu)
    have hw' : (cellPoint i).1 = cubePos (some w) := funext (cubeAt_eq_some.1 hw)
    have h5 : (ι i).1 = φ (some u) := congrArg (cubeTorusPoint τ M T) hu'
    have h6 : (ι i).1 + step (ι i).2 = φ (some w) := by
      have h7 := cubeTorusPoint_add_unit (τ := τ) M T ((cellPoint i).1 - unit i.val.2)
        ((dirEquiv τ).symm i.val.2)
      have h8 : dirOf τ ((dirEquiv τ).symm i.val.2) = i.val.2 := (dirEquiv τ).apply_symm_apply _
      rw [h8, sub_add_cancel] at h7
      exact h7.symm.trans (congrArg (cubeTorusPoint τ M T) hw')
    rw [mem_ends, h6, h5, hu, hw]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, eq_comm]
  have hB : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  have ho := fun e : SpaceTime.Bond 2 M T ↦
    odds_pos hB hα hβ (Nat.cast_pos (α := ℝ).2 hr) e
  set o : SpaceTime.Bond 2 M T → ℝ := odds (Nat.card B) α β r with hodef
  have hp0 : ∀ e, 0 ≤ oddsProb o e := fun e ↦ div_nonneg (ho e).le (by have := ho e; linarith)
  have hp1 : ∀ e, oddsProb o e < 1 := fun e ↦ by
    rw [oddsProb, div_lt_one (by have := ho e; linarith)]; linarith
  have hpp : ∀ i ∈ innerPlaqs n lo hi, oddsProb o (ι i) = oddsProb (colourOdds B q) i :=
    fun i _ ↦ by
      have h1 : o (ι i) = colourOdds B q i := by
        rw [(hq i).2.2]
        have h2 : (dirEquiv τ).symm i.val.2 = none ↔ i.val.2 = τ := by
          rw [Equiv.symm_apply_eq]
          exact eq_comm.trans (((dirOf_eq_iff τ none).2 rfl : dirOf τ none = τ) ▸ eq_comm)
        change (if (dirEquiv τ).symm i.val.2 = none then _ else _) = _
        simp only [h2]
      rw [oddsProb, oddsProb, h1]
  have hoo : (fun e ↦ oddsProb o e / (1 - oddsProb o e)) = o := funext fun e ↦ by
    have := ho e
    rw [oddsProb]
    field_simp
    ring
  have hdist : (N : ℝ) ≤ dist r (φ (some c')) (φ (some c)) := by
    have h1 : ¬blockDist (cubeBlock τ r c) (cubeBlock τ r c') < ((N + 1 : ℕ) : ℝ) := not_lt.2 hN1
    rw [blockDist_lt_iff N.succ_pos] at h1
    push Not at h1
    obtain ⟨j, hj⟩ := h1
    have hb := blockSide_pos (τ := τ) hr j
    refine le_trans ?_ (len_cubeTorusPoint_sub (τ := τ) (r := r) (fun j ↦ by
      have := hpos (some c) j; have := hpos (some c') j
      have : |cubePos (some c') j - cubePos (some c) j| < L + 2 := by rw [abs_lt]; omega
      omega) (fun j ↦ by
      have := hpos (some c) j; have := hpos (some c') j
      have : |cubePos (some c') j - cubePos (some c) j| < L + 2 := by rw [abs_lt]; omega
      omega) j)
    rw [le_div_iff₀ (Nat.cast_pos.2 hb), ← Nat.cast_mul, Nat.cast_le]
    simp only [cubePos, Option.elim]
    have e0 : ∀ x : BoxCube n, (cubeBlock τ r x j : ℕ) = x j / blockSide τ r j := fun _ ↦ rfl
    rw [e0, e0] at hj
    set b := blockSide τ r j
    have e1 := Nat.div_add_mod (c j : ℕ) b
    have e2 := Nat.mod_lt (c j : ℕ) hb
    have e3 := Nat.div_add_mod (c' j : ℕ) b
    have e4 := Nat.mod_lt (c' j : ℕ) hb
    have e5 : N * b = b * N := mul_comm _ _
    by_cases h : (c j : ℕ) / b < c' j / b + (N + 1)
    · have e6 := Nat.mul_le_mul_left b (hj h)
      simp only [Nat.mul_add, Nat.mul_succ] at e6
      omega
    · have e6 := Nat.mul_le_mul_left b (not_lt.1 h)
      simp only [Nat.mul_add, Nat.mul_succ] at e6
      omega
  have h1 := mean_embed_reach_le (G := AddChar B ℂ) hφ ι hS hpp hp0 (fun e ↦ (hp1 e).le) (some c)
    (some c')
  have h2 : P ≤ Real.exp (-(κ * N)) := by
    refine le_trans ?_ (H N M T hL' (φ (some c')))
    refine (le_of_eq ?_).trans (h1.trans ?_)
    · rw [hP]
    rw [mean_eq_clusterWeight hp1, hoo, radiusProb]
    refine (DecisionTree.mean_mono (clusterWeight_pos ho _) fun O ↦ ?_).trans
      (HomogeneousClusters.mean_le_mean ho (empty_subset _) (reach_nonneg (far (dist r)
        (φ (some c')) N) (φ (some c'))) (monotone_reach _ _))
    by_cases h4 : Reach ends O {φ (some c)} (φ (some c'))
    · rw [ite_eq_left h4, ite_eq_left (Reach.mono_start
        (singleton_subset_iff.2 (mem_far.2 hdist)) h4)]
    · rw [ite_eq_right h4]; split_ifs <;> norm_num
  exact h2.trans (Real.exp_le_exp.2 (by nlinarith))

/-! ### Bad shells -/

/-- The plaquettes in space are open with a small probability. -/
theorem HasPottsOdds.exp_le (hr : 0 < r) (hβ : 0 < β) (hq : HasPottsOdds τ r B α β q)
    (i : BoxPlaq n) (hi : i.val.2 = τ) : Real.exp (-(β / r)) ≤ 1 - q i := by
  obtain ⟨h0, h1, h2⟩ := hq i
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hB : (0 : ℝ) < Nat.card B := Nat.cast_pos.2 Nat.card_pos
  have h3 : Nat.card B * (1 - q i) / q i = Nat.card B * (r : ℝ) / β := by
    rw [ite_eq_left hi] at h2
    exact h2
  rw [div_eq_div_iff h0.ne' hβ.ne', mul_assoc, mul_assoc] at h3
  have h4 := mul_left_cancel₀ hB.ne' h3
  have h5 : 1 - q i = (1 + β / r)⁻¹ := by
    field_simp
    linarith
  rw [h5, Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (β / r)])

open FactorClusters SpinClusters in
open scoped Classical in
/-- **Bad shells are rare, for every finite abelian group**, if the clusters of the quantum Potts
model decay exponentially on the space-time torus. See `LGT.CubicCells.exists_group_notGood_le`. -/
theorem exists_group_notGood_le_of_torus {J : ℝ} (hJ : 0 < J) (hβ : 0 < β) (hκ : 0 < κ) (A : ℕ) :
    ∃ s₀ C c : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (B : Type) [AddCommGroup B] [Finite B] (n lo hi lo' hi' : Fin 3 → ℕ) (τ : Fin 3) (m N : ℕ),
      0 < m → 0 < N → (∀ j, lo j ≤ hi j) → (∀ j, hi' j ≤ n j) →
      (∀ j, lo' j / blockSide τ m j + N ≤ lo j / blockSide τ m j) →
      (∀ j, hi j / blockSide τ m j + N ≤ hi' j / blockSide τ m j) →
      (∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + A * N) →
      ∀ s ∈ Set.Icc 0 s₀, ∀ r : ℝ, 0 ≤ r → r < 1 → r ≤ 2 * (1 / m * s) →
      ∀ P : BoxPlaq n ⊕ BoxLink n → ℝ, (∀ e, 0 ≤ P e) → (∀ e, P e ≤ 1) →
      (∀ l, P (.inr l) ≤ linkProb τ (Real.tanh (1 / m * J)) r l) →
      ∀ α : ℝ, 0 < α → HasPottsOdds τ m B α β (fun p ↦ P (.inl p)) → TorusDecay B m α β κ →
      ∀ η : Finset (BoxPlaq n ⊕ BoxLink n),
        mean (groupFactor n B) (outerValues (cellsIn lo' hi') P η) (fun O ↦
          if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1) ≤
        C * N ^ 3 * Real.exp (-(c * N)) := by
  obtain ⟨s₀, C, c, hs₀, hC, hc, H⟩ := exists_group_notGood_le hJ hβ.le
    (Real.exp_pos (3 * κ)).le (half_pos hκ) A
  refine ⟨s₀, C, c, hs₀, hC, hc, ?_⟩
  intro B _ _ n lo hi lo' hi' τ m N hm hN hle hbox hlower hupper hA s hs r hr hr1 hrs P hP0 hP1
    hPl α hα hodds hdec
  exact H B n lo hi lo' hi' τ m N hm hN hle hbox hlower hupper hA s hs r hr hr1 hrs P hP0 hP1
    (fun p ↦ ⟨(hodds p).1, (hodds p).2.1⟩) hPl (hodds.exp_le hm hβ)
    (hasColourFreeDecay_of_torus hm hα hβ hκ.le hodds hdec)
    (hasColourWiredDecay_of_torus hm hα hβ hκ.le hodds hdec hbox)

/-! ### The decay and the coupling in space -/

/-- **A smaller coupling in space** keeps the decay, with the same rate and time steps. -/
theorem TorusDecay.mono {α' : ℝ} (hr : 0 < r) (hα : 0 < α') (h : α' ≤ α) (hβ : 0 < β)
    (H : TorusDecay B r α β κ) : TorusDecay B r α' β κ := fun N M T _ _ hL x ↦ by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine le_trans ?_ (H N M T hL x)
  refine RandomCluster.mean_mono_odds
    (fun e ↦ odds_pos (Nat.cast_pos.2 Nat.card_pos) hα hβ hr0 e) (fun e ↦ ?_) (monotone_reach _ _)
  simp only [odds]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right h hr0.le

set_option linter.unusedDecidableInType false in
/-- The decay in the form of `LGT.SpaceTime.HasDecay`. -/
theorem frequently_torusDecay [Fintype (AddChar B ℂ)] [DecidableEq (AddChar B ℂ)]
    (H : HasDecay (AddChar B ℂ) 2 α β κ) :
    ∃ᶠ m : ℕ in Filter.atTop, TorusDecay B (m + 1) α β κ := by
  refine Filter.Frequently.mono H fun m hm ↦ ?_
  intro N M T _ _ hL x
  have h1 : Fintype.card (AddChar B ℂ) = Nat.card B := by
    have : Fintype B := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card (α := B)]
    convert AddChar.card_eq (α := B)
  have h2 := hm N M T (by exact_mod_cast hL) x
  rw [h1] at h2
  exact_mod_cast h2

end CubicCells

end LGT
