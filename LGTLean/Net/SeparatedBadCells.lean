/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FreeBadChains
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Long bad chains in many layers are improbable

A system of cells as in `LGTLean/Net/FreeBadChains.lean`: being bad is a decreasing condition on a
block of elements, and `farProb N x` is the probability of a bad chain from `x` to the distance `N`
in the free box with the radius `2 N` around `x`.

* `LGT.BadChains.mean_all_farBad_le`: **in any larger system the probability that bad chains to the
  distance `N` begin in all cells of `Y` is at most the product of the `farProb N y`**, if the boxes
  with the radius `2 N` around the cells of `Y` are disjoint. Whatever is outside of a box, the
  probability in it is at most the one with the free boundary.
* `LGT.BadChains.exists_path_of_chain`: a bad chain from `x` to `y` contains cells `p 0, …, p s`
  with mutual distances of at least `R` and steps of at most `2 R`, if `ρ x y ≥ 2 R (s + 1)`.
* `LGT.BadChains.mean_layers_le`: let the sets `Z k` of cells, the *layers*, have mutual distances
  of at least `R`. The probability that every layer contains a bad chain of the length
  `2 R (s + 1)` that begins in `A k` is at most `Π_k (#(W k) Δ^s v^{s+1})`, `W k` the cells of
  `Z k` near `A k`, `v` a bound for `farProb N`, and `Δ` one for the number of the cells of a layer
  with a distance of at most `2 R` from a given one.

So if `Δ v` is small for one `N`, long bad chains in many layers have a probability that is
exponentially small in the product of their length and the number of the layers.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/DecisionTree.lean`.
-/

open Finset LGT.DecisionTree LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.BadChains

variable {E X : Type*} [Fintype E] [DecidableEq E]

section Product

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

open scoped Classical in
/-- **A decreasing event of a box and an event outside of it.** -/
theorem mean_and_le_freeBox (ha : ∀ e, 0 < a e) {J : Finset E} {P Q : Finset E → Prop}
    (hP : ∀ O O', O ⊆ O' → P O' → P O) (hPJ : ∀ O, P O ↔ P (O ∩ J))
    (hQ : ∀ O, Q O ↔ Q (O \ J)) :
    mean (weight K a D) (fun O ↦ if P O ∧ Q O then 1 else 0) ≤
      freeBox K D a J (fun O ↦ if P O then 1 else 0) *
        mean (weight K a D) fun O ↦ if Q O then 1 else 0 := by
  have h0 : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
  set f : Finset E → ℝ := fun O ↦ if ¬ P O then 1 else 0 with hf
  have hfm : Monotone f := fun O O' h ↦ by
    simp only [hf]
    by_cases h1 : P O
    · rw [ite_eq_right (not_not.2 h1)]
      split_ifs <;> norm_num
    · rw [ite_eq_left h1, ite_eq_left fun h2 ↦ h1 (hP _ _ h h2)]
  have hfJ : ∀ O, f O = f (O ∩ J) := fun O ↦ by
    simp only [hf]
    exact if_congr (not_congr (hPJ O)) rfl rfl
  set v := freeBox K D a J (fun O ↦ if P O then 1 else 0) with hv
  have hbox : boxMean K D a J f = 1 - v := by
    rw [← freeBox_eq ha hfm hfJ, freeBox, mean_not (weight_pos ha)]
    rfl
  rw [mean, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ h0.le
  rw [sum_eq_sum_box (J := J), sum_eq_sum_box (J := J), mul_sum]
  refine sum_le_sum fun O hO ↦ ?_
  have hOJ : Disjoint O J :=
    disjoint_left.2 fun e he ↦ mem_compl.1 (mem_powerset.1 hO he)
  have hOQ : ∀ I : Finset J, Q (O ∪ ofBox I) ↔ Q O := fun I ↦ by
    have h1 : (O ∪ ofBox I) \ J = O := by
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hOJ, sdiff_eq_empty_iff_subset.2
        fun e he ↦ (mem_ofBox.1 he).1, union_empty]
    rw [hQ, h1]
  have hOf : ∀ I : Finset J, f (O ∪ ofBox I) = f (ofBox I) := fun I ↦ by
    rw [hfJ, union_inter_box hO, ← hfJ]
  simp only [hOQ]
  by_cases hq : Q O
  · simp only [hq, and_true, ite_true, one_mul]
    have h1 := boxMean_le_given (K := K) (D := D) ha hfm hOJ
    have h2 : boxMean K D a J (fun I ↦ f (O ∪ I)) = boxMean K D a J f := by
      simp only [boxMean, hOf]
    rw [h2, hbox] at h1
    have h3 : ∑ I : Finset J, f (O ∪ ofBox I) * weight K a D (O ∪ ofBox I) =
        ∑ I : Finset J, weight K a D (O ∪ ofBox I) -
          ∑ I : Finset J, (if P (O ∪ ofBox I) then 1 else 0) * weight K a D (O ∪ ofBox I) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun I _ ↦ ?_
      simp only [hf]
      by_cases h : P (O ∪ ofBox I) <;> simp [h]
    rw [h3] at h1
    linarith
  · simp [hq]

variable [Fintype X] {Bl : X → Finset E} {Bad : X → Finset E → Prop} {Adj : X → X → Prop}
  {ρ : X → X → ℕ} (hBad : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x))
  (hdec : ∀ x O O', O ⊆ O' → Bad x O' → Bad x O)

open scoped Classical in
include hBad hdec in
/-- **Bad chains in disjoint boxes.** -/
theorem mean_all_farBad_le (ha : ∀ e, 0 < a e) {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v) {Y : Finset X}
    (hv : ∀ y ∈ Y, farProb Bl Bad Adj ρ K D a N y ≤ v)
    (hY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Disjoint (ball Bl ρ y (2 * N)) (ball Bl ρ z (2 * N))) :
    mean (weight K a D) (fun O ↦ if ∀ y ∈ Y, FarBad Bad Adj ρ y N O then 1 else 0) ≤
      v ^ Y.card := by
  induction Y using Finset.induction_on with
  | empty =>
    have h0 : 0 < ∑ O, weight K a D O := sum_pos (fun O _ ↦ weight_pos ha O) univ_nonempty
    simp [mean, div_self h0.ne']
  | insert y Y hy ih =>
    have h1 := ih (fun z hz ↦ hv z (mem_insert_of_mem hz)) fun z hz z' hz' ↦
      hY z (mem_insert_of_mem hz) z' (mem_insert_of_mem hz')
    have h2 := mean_and_le_freeBox (K := K) (D := D) ha (J := ball Bl ρ y (2 * N))
      (P := FarBad Bad Adj ρ y N) (Q := fun O ↦ ∀ z ∈ Y, FarBad Bad Adj ρ z N O)
      (fun O O' h h' ↦ h'.anti hdec h) (fun O ↦ farBad_iff_inter hBad (by omega) O) fun O ↦ by
        refine forall₂_congr fun z hz ↦ ?_
        rw [farBad_iff_inter hBad (show N ≤ 2 * N by omega) O,
          farBad_iff_inter hBad (show N ≤ 2 * N by omega) (O \ _)]
        have h3 := hY y (mem_insert_self _ _) z (mem_insert_of_mem hz) fun h ↦ hy (h ▸ hz)
        have h4 : (O \ ball Bl ρ y (2 * N)) ∩ ball Bl ρ z (2 * N) = O ∩ ball Bl ρ z (2 * N) := by
          ext e
          simp only [mem_inter, mem_sdiff]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun h' ↦ disjoint_left.1 h3 h' h.2⟩, h.2⟩⟩
        rw [h4]
    rw [card_insert_of_notMem hy, pow_succ']
    refine (le_of_eq ?_).trans (h2.trans
      (mul_le_mul (hv y (mem_insert_self _ _)) (by convert h1) ?_ hv0))
    · congr 1
      funext O
      have h3 := forall_mem_insert y Y fun z ↦ FarBad Bad Adj ρ z N O
      by_cases h4 : ∀ z ∈ insert y Y, FarBad Bad Adj ρ z N O
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
      · rw [ite_eq_right h4, ite_eq_right fun h5 ↦ h4 (h3.2 h5)]
    exact div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (by dsimp only; split_ifs <;> norm_num)
      (weight_pos ha O).le) (sum_nonneg fun O _ ↦ (weight_pos ha O).le)

end Product

/-! ### Paths of separated cells -/

section Paths

variable {Bad : X → Finset E → Prop} {Adj : X → X → Prop} {ρ : X → X → ℕ} {O : Finset E}

/-- **A long chain contains a path of separated cells.** -/
theorem exists_path_of_chain [Fintype X] (hself : ∀ x, ρ x x = 0) (hcomm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hadj : ∀ x y, Adj x y → ρ x y ≤ 1) {R s : ℕ}
    (hR : 1 ≤ R) {x y : X} (h : BadReach Bad Adj O {x} y) (hxy : 2 * R * (s + 1) ≤ ρ x y) :
    ∃ p : Fin (s + 1) → X, ρ x (p 0) < R ∧ (∀ i, BadReach Bad Adj O {x} (p i)) ∧
      (∀ i j, i ≠ j → R ≤ ρ (p i) (p j)) ∧
        ∀ i : Fin s, ρ (p i.castSucc) (p i.succ) ≤ 2 * R := by
  classical
  set C : Finset X := univ.filter fun z ↦ BadReach Bad Adj O {x} z with hC
  -- a maximal separated set
  obtain ⟨Y, hYm⟩ := (C.powerset.filter fun Y ↦ ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R ≤ ρ u v).exists_maximal
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun u hu ↦ (notMem_empty u hu).elim⟩⟩
  have hY := mem_filter.1 hYm.prop
  have hnear : ∀ c, BadReach Bad Adj O {x} c → ∃ u ∈ Y, ρ c u < R := fun c hc ↦ by
    by_contra! h1
    have hcY : c ∉ Y := fun h2 ↦ by
      have h3 := h1 c h2
      rw [hself] at h3
      omega
    have h2 : insert c Y ∈ C.powerset.filter
        fun Y ↦ ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → R ≤ ρ u v := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_filter.2 ⟨mem_univ _, hc⟩)
        (mem_powerset.1 hY.1)), fun u hu v hv huv ↦ ?_⟩
      rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hv with hv' | hv'
      · exact (huv (hu'.trans hv'.symm)).elim
      · rw [hu']; exact h1 v hv'
      · rw [hv', hcomm]; exact h1 u hu'
      · exact hY.2 u hu' v hv' huv
    exact hcY (hYm.le_of_ge h2 (subset_insert _ _) (mem_insert_self _ _))
  choose! f hfY hf using hnear
  -- the graph of the separated cells
  let G : SimpleGraph X :=
    { Adj := fun u v ↦ u ≠ v ∧ (u ∈ Y ∧ v ∈ Y) ∧ ρ u v ≤ 2 * R
      symm := ⟨fun u v h ↦ ⟨h.1.symm, h.2.1.symm, by rw [hcomm]; exact h.2.2⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  have hstart : BadReach Bad Adj O {x} x := by
    have h1 : ∀ z, BadReach Bad Adj O {x} z → BadReach Bad Adj O {x} x := fun z hz ↦ by
      induction hz with
      | start hx hB => rw [Set.mem_singleton_iff.1 hx] at hB; exact .start rfl hB
      | step _ _ _ ih => exact ih
    exact h1 y h
  have hreach : ∀ c, BadReach Bad Adj O {x} c → G.Reachable (f x) (f c) := fun c hc ↦ by
    induction hc with
    | start hx _ => rw [Set.mem_singleton_iff.1 hx]
    | @step u v hu ha hB ih =>
      by_cases huv : f u = f v
      · rwa [← huv]
      · refine ih.trans (SimpleGraph.Adj.reachable ⟨huv, ⟨hfY u hu, hfY v (.step hu ha hB)⟩, ?_⟩)
        have h1 := hf u hu
        have h2 := hf v (.step hu ha hB)
        have h3 := htri (f u) u (f v)
        have h4 := htri u v (f v)
        have h5 := hadj u v ha
        rw [hcomm (f u) u] at h3
        omega
  obtain ⟨w, hw⟩ := (hreach y h).exists_isPath
  have hlen : ∀ {u v : X} (w : G.Walk u v), ρ u v ≤ 2 * R * w.length := fun w ↦ by
    induction w with
    | nil => rw [hself]; exact Nat.zero_le _
    | @cons u v z ha w ih =>
      have h1 := htri u v z
      have h2 : ρ u v ≤ 2 * R := ha.2.2
      rw [SimpleGraph.Walk.length_cons, mul_add, mul_one]
      omega
  have hs : s ≤ w.length := by
    by_contra! h1
    have h2 := hlen w
    have h3 : 2 * R * w.length + 2 * R ≤ 2 * R * s := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ h1
    have h4 := htri x (f x) y
    have h5 := htri (f x) (f y) y
    have h6 := hf x hstart
    have h7 := hf y h
    rw [hcomm y] at h7
    rw [mul_add, mul_one] at hxy
    omega
  have hmem : ∀ i ≤ w.length, w.getVert i ∈ Y := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [SimpleGraph.Walk.getVert_zero]; exact hfY x hstart
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
      exact (w.adj_getVert_succ (by omega)).2.1.2
  refine ⟨fun i ↦ w.getVert i, ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simpa using hf x hstart
  · exact (mem_filter.1 (mem_powerset.1 hY.1 (hmem i (by omega)))).2
  · refine hY.2 _ (hmem i (by omega)) _ (hmem j (by omega)) fun h1 ↦ hij (Fin.ext ?_)
    exact hw.getVert_injOn (show i.1 ≤ w.length by omega)
      (show j.1 ≤ w.length by omega) h1
  · exact (w.adj_getVert_succ (i := i) (by omega)).2.2

end Paths

/-! ### Many layers -/

section Layers

variable [Fintype X] {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {K : E → Subgroup 𝒢} {D : Subgroup 𝒢}
  {a : E → ℝ} {Bl : X → Finset E} {Bad : X → Finset E → Prop} {Adj : X → X → Prop} {ρ : X → X → ℕ}

open scoped Classical in
/-- The paths of `s + 1` cells in `Z` with steps of at most `r` that begin in `W`. -/
def paths (ρ : X → X → ℕ) (Z W : Finset X) (r s : ℕ) : Finset (Fin (s + 1) → X) :=
  univ.filter fun p ↦ p 0 ∈ W ∧ (∀ i, p i ∈ Z) ∧ ∀ i : Fin s, ρ (p i.castSucc) (p i.succ) ≤ r

theorem card_paths_le {Z W : Finset X} {r Δ : ℕ}
    (hΔ : ∀ x ∈ Z, (Z.filter fun z ↦ ρ x z ≤ r).card ≤ Δ) (s : ℕ) :
    (paths ρ Z W r s).card ≤ W.card * Δ ^ s := by
  classical
  induction s with
  | zero =>
    rw [pow_zero, mul_one]
    refine card_le_card_of_injOn (fun p ↦ p 0) (fun p hp ↦ (mem_filter.1 hp).2.1)
      fun p _ q _ h ↦ funext fun i ↦ ?_
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact h
  | succ s ih =>
    have h1 : paths ρ Z W r (s + 1) ⊆ (paths ρ Z W r s).biUnion fun p ↦
        (Z.filter fun z ↦ ρ (p (Fin.last s)) z ≤ r).image fun z ↦ Fin.snoc (α := fun _ ↦ X) p z :=
      fun p hp ↦ by
        have h2 := (mem_filter.1 hp).2
        refine mem_biUnion.2 ⟨fun i ↦ p i.castSucc, mem_filter.2 ⟨mem_univ _, h2.1,
          fun i ↦ h2.2.1 _, fun i ↦ h2.2.2 i.castSucc⟩, mem_image.2 ⟨p (Fin.last _),
            mem_filter.2 ⟨h2.2.1 _, h2.2.2 (Fin.last s)⟩, ?_⟩⟩
        exact Fin.snoc_init_self (α := fun _ ↦ X) p
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ Δ fun p hp ↦ card_image_le.trans
      (hΔ _ ((mem_filter.1 hp).2.2.1 _))).trans ?_
    rw [smul_eq_mul, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

/-- The mean of an indicator does not depend on the way in which the event is decided. -/
theorem mean_ite_decidable (μ : Finset E → ℝ) {P : Finset E → Prop} (d d' : DecidablePred P) :
    mean μ (fun O ↦ @ite ℝ (P O) (d O) 1 0) = mean μ (fun O ↦ @ite ℝ (P O) (d' O) 1 0) := by
  rw [Subsingleton.elim d d']

open scoped Classical in
/-- A family of paths of mutually separated cells, one for each layer. -/
theorem mean_paths_farBad_le (hBad : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x))
    (hdec : ∀ x O O', O ⊆ O' → Bad x O' → Bad x O) (hself : ∀ x, ρ x x = 0)
    (ha : ∀ e, 0 < a e) {N R s : ℕ} (hR : 1 ≤ R)
    (hdisj : ∀ y z, R ≤ ρ y z → Disjoint (ball Bl ρ y (2 * N)) (ball Bl ρ z (2 * N)))
    {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ y, farProb Bl Bad Adj ρ K D a N y ≤ v)
    {κ : Type*} [Fintype κ] (p : κ → Fin (s + 1) → X)
    (hsep : ∀ q q' : κ × Fin (s + 1), q ≠ q' → R ≤ ρ (p q.1 q.2) (p q'.1 q'.2)) :
    mean (weight K a D) (fun O ↦ if ∀ k i, FarBad Bad Adj ρ (p k i) N O then 1 else 0) ≤
      ∏ _k : κ, v ^ (s + 1) := by
  have hinj : Function.Injective fun q : κ × Fin (s + 1) ↦ p q.1 q.2 := fun q q' h ↦ by
    by_contra hq
    have h4 := hsep q q' hq
    have h5 : p q.1 q.2 = p q'.1 q'.2 := h
    rw [h5, hself] at h4
    omega
  have h4 := mean_all_farBad_le (K := K) (D := D) hBad hdec ha (N := N) hv0
    (Y := univ.image fun q : κ × Fin (s + 1) ↦ p q.1 q.2) (fun y _ ↦ hv y) (by
      rintro y hy z hz hyz
      obtain ⟨q, -, rfl⟩ := mem_image.1 hy
      obtain ⟨q', -, rfl⟩ := mem_image.1 hz
      exact hdisj _ _ (hsep q q' fun h ↦ hyz (by rw [h])))
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
    mul_comm, pow_mul] at h4
  rw [prod_const, card_univ]
  refine le_trans (le_of_eq ?_) h4
  congr 1
  funext O
  refine if_congr ⟨fun h y hy ↦ ?_, fun h k i ↦ ?_⟩ rfl rfl
  · obtain ⟨q, -, rfl⟩ := mem_image.1 hy
    exact h q.1 q.2
  · exact h _ (mem_image.2 ⟨(k, i), mem_univ _, rfl⟩)

/-- A long bad chain of a layer contains a path of separated cells of the layer, all of them far
bad. -/
theorem exists_farBad_path (hself : ∀ x, ρ x x = 0) (hcomm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) (hadj : ∀ x y, Adj x y → ρ x y ≤ 1)
    (hsymm : ∀ x y, Adj x y → Adj y x) {N R s : ℕ} (hNR : N ≤ R) (hR : 1 ≤ R) {Z W : Finset X}
    {O : Finset E} {x y : X} (hW : ∀ z ∈ Z, ρ x z < R → z ∈ W) (hxy : 2 * R * (s + 1) ≤ ρ x y)
    (hch : BadReach (fun z O ↦ z ∈ Z ∧ Bad z O) Adj O {x} y) :
    ∃ p ∈ paths ρ Z W (2 * R) s, (∀ i j, i ≠ j → R ≤ ρ (p i) (p j)) ∧
      ∀ i, FarBad Bad Adj ρ (p i) N O := by
  classical
  obtain ⟨p, hp0, hp, hsep, hstep⟩ := exists_path_of_chain hself hcomm htri hadj hR hch hxy
  refine ⟨p, mem_filter.2 ⟨mem_univ _, hW _ (hp 0).bad.1 hp0, fun i ↦ (hp i).bad.1, hstep⟩,
    hsep, fun i ↦ ?_⟩
  -- one of the two ends is far from `p i`
  have h1 : BadReach Bad Adj O {x} (p i) := (hp i).mono fun _ h ↦ h.2
  have h2 : BadReach Bad Adj O {x} y := hch.mono fun _ h ↦ h.2
  have h3 := htri x (p i) y
  have h4 : 2 * R ≤ ρ x y := (Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans hxy
  have h5 : N ≤ ρ (p i) x ∨ N ≤ ρ (p i) y := by
    rw [hcomm (p i) x]
    omega
  rcases h5 with h5 | h5
  · exact farBad_of_chain hself htri hadj (h1.symm hsymm) h5
  · exact farBad_of_chain hself htri hadj ((h1.symm hsymm).trans h2) h5

open scoped Classical in
/-- **Long bad chains in all layers.** See the module docstring. -/
theorem mean_layers_le (hBad : ∀ x O, Bad x O ↔ Bad x (O ∩ Bl x))
    (hdec : ∀ x O O', O ⊆ O' → Bad x O' → Bad x O) (hself : ∀ x, ρ x x = 0)
    (hcomm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hadj : ∀ x y, Adj x y → ρ x y ≤ 1) (hsymm : ∀ x y, Adj x y → Adj y x) (ha : ∀ e, 0 < a e)
    {N R s Δ : ℕ} (hNR : N ≤ R) (hR : 1 ≤ R)
    (hdisj : ∀ y z, R ≤ ρ y z → Disjoint (ball Bl ρ y (2 * N)) (ball Bl ρ z (2 * N)))
    {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ y, farProb Bl Bad Adj ρ K D a N y ≤ v)
    {κ : Type*} [Fintype κ] {Z W A : κ → Finset X}
    (hW : ∀ k, ∀ x ∈ A k, ∀ z ∈ Z k, ρ x z < R → z ∈ W k)
    (hZ : ∀ k k', k ≠ k' → ∀ y ∈ Z k, ∀ z ∈ Z k', R ≤ ρ y z)
    (hΔ : ∀ k, ∀ x ∈ Z k, ((Z k).filter fun z ↦ ρ x z ≤ 2 * R).card ≤ Δ) :
    mean (weight K a D) (fun O ↦ if ∀ k, ∃ x ∈ A k, ∃ y, 2 * R * (s + 1) ≤ ρ x y ∧
      BadReach (fun z O ↦ z ∈ Z k ∧ Bad z O) Adj O {x} y then 1 else 0) ≤
        ∏ k, ((W k).card * (Δ : ℝ) ^ s * v ^ (s + 1)) := by
  obtain ⟨I, hI⟩ : ∃ I : Finset (κ → Fin (s + 1) → X), I =
      (Fintype.piFinset fun k ↦ paths ρ (Z k) (W k) (2 * R) s).filter fun p ↦
        ∀ k, ∀ i j, i ≠ j → R ≤ ρ (p k i) (p k j) := ⟨_, rfl⟩
  have hmem : ∀ p, p ∈ I ↔ (∀ k, p k ∈ paths ρ (Z k) (W k) (2 * R) s) ∧
      ∀ k, ∀ i j, i ≠ j → R ≤ ρ (p k i) (p k j) := fun p ↦ by
    rw [hI, mem_filter, Fintype.mem_piFinset]
  have hcard : (I.card : ℝ) ≤ ∏ k, ((W k).card * (Δ : ℝ) ^ s) := by
    have h2 : I.card ≤ ∏ k, ((W k).card * Δ ^ s) := by
      rw [hI]
      refine (card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset]
      exact prod_le_prod fun k _ ↦ card_paths_le (hΔ k) s
    exact_mod_cast h2
  clear hI
  have hprob : ∀ p ∈ I, mean (weight K a D) (fun O ↦
      if ∀ k i, FarBad Bad Adj ρ (p k i) N O then 1 else 0) ≤ ∏ _k : κ, v ^ (s + 1) := fun p hp ↦ by
    obtain ⟨h1, h2⟩ := (hmem p).1 hp
    have h3 : ∀ k i, p k i ∈ Z k := fun k ↦ (mem_filter.1 (h1 k)).2.2.1
    refine mean_paths_farBad_le hBad hdec hself ha hR hdisj hv0 hv p fun q q' hq ↦ ?_
    by_cases hk : q.1 = q'.1
    · obtain ⟨k, i⟩ := q
      obtain ⟨k', i'⟩ := q'
      obtain rfl : k = k' := hk
      exact h2 k i i' fun h ↦ hq (by rw [h])
    · exact hZ _ _ hk _ (h3 _ _) _ (h3 _ _)
  have hex : ∀ O, (∀ k, ∃ x ∈ A k, ∃ y, 2 * R * (s + 1) ≤ ρ x y ∧
      BadReach (fun z O ↦ z ∈ Z k ∧ Bad z O) Adj O {x} y) →
        ∃ p ∈ I, ∀ k i, FarBad Bad Adj ρ (p k i) N O := fun O hO ↦ by
    choose x hx y hxy hch using hO
    choose p hp hsep hfar using fun k ↦ exists_farBad_path hself hcomm htri hadj hsymm hNR hR
      (hW k (x k) (hx k)) (hxy k) (hch k)
    exact ⟨p, (hmem p).2 ⟨hp, hsep⟩, hfar⟩
  have h1 := mean_exists_le (weight_pos (K := K) (D := D) ha) I
    (fun p O ↦ ∀ k i, FarBad Bad Adj ρ (p k i) N O) hex
  refine (mean_ite_decidable _ _ _).le.trans (h1.trans ((sum_le_sum fun p hp ↦
    (mean_ite_decidable _ _ _).le.trans (hprob p hp)).trans ?_))
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (prod_nonneg fun _ _ ↦ by positivity)).trans
    (le_of_eq ?_)
  exact prod_mul_distrib.symm

end Layers

end LGT.BadChains

end
