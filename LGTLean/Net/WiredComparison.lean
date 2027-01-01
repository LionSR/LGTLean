/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterBoundary
import LGTLean.Net.SpaceTimePeierls

/-!
# Functions of finitely many bonds with a free and with a wired boundary

The random clusters `LGT.HomogeneousClusters.clusterWeight G S a B` of spins in a finite abelian
group with `q` elements on a finite graph, with the odds `a_e > 0` and a wired set `B`. The
functions are not assumed to be monotone.

* `LGT.HomogeneousClusters.abs_mean_sub_le`: **if `0 ≤ h ≤ 1` depends on the bonds in `D` only, its
  means with the wired set `B` and without a wired set differ by at most
  `Σ_{e ∈ D} (P_B(e open) - P_∅(e open))`.**
* `LGT.HomogeneousClusters.mean_mem_sub_le`: for a bond `e` from `x` to `y`,
  `P_B(e open) - P_∅(e open) ≤ 2 κ_e P_B(x is joined to B)`, `κ_e = a_e/(1 + a_e) - a_e/(q + a_e)`.

The number `κ_e` is small both for small and for large `a_e`. In a system with a discretized time
the sum of the `κ_e` over the bonds in a given region of space and time is therefore bounded,
uniformly in the time step.

*Proof.* `h` plus the number of the open bonds in `D` is increasing, and so is this number minus
`h`. For one bond: given all others, `e` is open with the probability `a_e/(1 + a_e)` if its ends
are joined by the others, and with the probability `a_e/(q + a_e)` if not.

This file mentions no gauge theory. It moves to QICLean together with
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

/-! ### Functions of the bonds in a set -/

theorem mean_add_mul_const {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O) (f g : Finset E → ℝ) (r c : ℝ) :
    mean μ (fun O ↦ f O + r * g O + c) = mean μ f + r * mean μ g + c := by
  have hZ : ∑ O, μ O ≠ 0 := (sum_pos (fun O _ ↦ hμ O) univ_nonempty).ne'
  simp only [mean, add_mul, sum_add_distrib, ← mul_sum, mul_assoc]
  field_simp

open scoped Classical in
/-- **Functions of the bonds in `D`**, with and without a wired set. -/
theorem abs_mean_sub_le (ha : ∀ e, 0 < a e) {h : Finset E → ℝ} (h0 : ∀ O, 0 ≤ h O)
    (h1 : ∀ O, h O ≤ 1) (D : Finset E) (hD : ∀ O, h (O ∩ D) = h O) :
    |mean (clusterWeight G S a B) h - mean (clusterWeight G S a ∅) h| ≤
      ∑ e ∈ D, (mean (clusterWeight G S a B) (fun O ↦ if e ∈ O then 1 else 0) -
        mean (clusterWeight G S a ∅) fun O ↦ if e ∈ O then 1 else 0) := by
  have hpos := clusterWeight_pos (G := G) (S := S) ha
  set N : Finset E → ℝ := fun O ↦ ((O ∩ D).card : ℝ) with hN
  have key : ∀ r : ℝ, |r| ≤ 1 → Monotone fun O ↦ N O + r * h O + 1 := fun r hr O O' hO ↦ by
    have h2 : O ∩ D ⊆ O' ∩ D := inter_subset_inter_right hO
    rcases h2.eq_or_ssubset with h3 | h3
    · have h4 : h O = h O' := by rw [← hD O, h3, hD]
      simp only [hN, h3, h4, le_refl]
    · have h4 : N O + 1 ≤ N O' := by
        simp only [hN]
        exact_mod_cast card_lt_card h3
      have h5 := abs_le.1 hr
      have h6 : r * h O - r * h O' ≤ 1 := by
        have h7 : |h O - h O'| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [h0 O, h0 O', h1 O, h1 O']
        calc r * h O - r * h O' = r * (h O - h O') := by ring
          _ ≤ |r * (h O - h O')| := le_abs_self _
          _ ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans h7
      beta_reduce
      linarith
  have hle : ∀ r : ℝ, |r| ≤ 1 → mean (clusterWeight G S a ∅) N + r *
      mean (clusterWeight G S a ∅) h ≤ mean (clusterWeight G S a B) N +
        r * mean (clusterWeight G S a B) h := fun r hr ↦ by
    have h2 := mean_le_mean (G := G) (S := S) ha (empty_subset B) (f := fun O ↦ N O + r * h O + 1)
      (fun O ↦ by
        have h3 := abs_le.1 hr
        have h4 : 0 ≤ N O := Nat.cast_nonneg _
        nlinarith [h0 O, h1 O]) (key r hr)
    rw [mean_add_mul_const (hpos ∅), mean_add_mul_const (hpos B)] at h2
    linarith
  have hsum : ∀ B, mean (clusterWeight G S a B) N =
      ∑ e ∈ D, mean (clusterWeight G S a B) fun O ↦ if e ∈ O then 1 else 0 := fun B ↦ by
    have h2 : N = fun O ↦ ∑ e ∈ D, if e ∈ O then (1 : ℝ) else 0 := funext fun O ↦ by
      simp only [hN]
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      push_cast
      rfl
    rw [h2]
    simp only [mean, sum_mul]
    rw [sum_comm, sum_div]
  have h2 := hle 1 (by norm_num)
  have h3 := hle (-1) (by norm_num)
  rw [sum_sub_distrib, ← hsum, ← hsum, abs_le]
  constructor <;> linarith

/-! ### One bond -/

/-- A bond between vertices that are joined is no condition. -/
theorem card_comp_insert_of_reach {O : Finset E} {e : E} {x y : V}
    (he : ∀ v ∈ S e, v = x ∨ v = y) (h : Reach S O {x} y) :
    Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) (insert e O)) =
      Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) := by
  congr 2
  refine le_antisymm (comp_mono le_rfl (subset_insert e O)) fun g hg ↦ ?_
  have h1 : ∀ v, Reach S O {x} v → g v = g x := fun v hv ↦ by
    induction hv with
    | start hv => rw [mem_singleton.1 hv]
    | step _ he hu hv ih => exact ((mem_comp.1 hg).2 _ he _ hv _ hu).trans ih
  refine mem_comp.2 ⟨(mem_comp.1 hg).1, fun e' he' ↦ ?_⟩
  rcases mem_insert.1 he' with rfl | he'
  · have h2 : ∀ v ∈ S e', g v = g x := fun v hv ↦ by
      rcases he v hv with rfl | rfl
      exacts [rfl, h1 _ h]
    exact fun u hu v hv ↦ (h2 u hu).trans (h2 v hv).symm
  · exact (mem_comp.1 hg).2 e' he'

/-- A bond between vertices that are not joined, also not by the wired set, divides the number of
the spins by `q`. -/
theorem card_comp_insert_of_not_reach {O : Finset E} {e : E} {x y : V}
    (he : ∀ v, v ∈ S e ↔ v = x ∨ v = y) (h : ¬Reach S O {x} y) (hB : ∀ b ∈ B, ¬Reach S O {x} b) :
    Nat.card G * Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) (insert e O)) =
      Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) O) := by
  classical
  set H := comp (fun e ↦ constOn G (S e)) (constOn G B) O with hH
  let ψ : H →* G := (Pi.evalMonoidHom (fun _ ↦ G) x / Pi.evalMonoidHom (fun _ ↦ G) y).comp H.subtype
  have h1 : Function.Surjective ψ := fun k ↦ by
    refine ⟨⟨fun v ↦ if Reach S O {x} v then k else 1, mem_comp.2
      ⟨fun u hu v hv ↦ ?_, fun e he u hu v hv ↦ ?_⟩⟩, ?_⟩
    · beta_reduce
      rw [ite_eq_right (hB u hu), ite_eq_right (hB v hv)]
    · exact ite_congr (propext ⟨fun h ↦ h.step he hu hv, fun h ↦ h.step he hv hu⟩)
        (fun _ ↦ rfl) fun _ ↦ rfl
    · change (if Reach S O {x} x then k else 1) / (if Reach S O {x} y then k else 1) = k
      rw [ite_eq_left (.start (mem_singleton_self x)), ite_eq_right h, div_one]
  have h2 : Nat.card (comp (fun e ↦ constOn G (S e)) (constOn G B) (insert e O)) =
      Nat.card ψ.ker := by
    refine Nat.card_congr ⟨fun g ↦ ⟨⟨g.val, comp_mono le_rfl (subset_insert e O) g.property⟩, ?_⟩,
      fun g ↦ ⟨g.val.val, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · exact div_eq_one.2 ((mem_comp.1 g.property).2 e (mem_insert_self e O) x ((he x).2 (.inl rfl))
        y ((he y).2 (.inr rfl)))
    · have h3 : g.val.val x = g.val.val y := div_eq_one.1 (MonoidHom.mem_ker.1 g.property)
      refine mem_comp.2 ⟨(mem_comp.1 g.val.property).1, fun e' he' ↦ ?_⟩
      rcases mem_insert.1 he' with rfl | he'
      · intro u hu v hv
        rcases (he u).1 hu with rfl | rfl <;> rcases (he v).1 hv with rfl | rfl
        exacts [rfl, h3, h3.symm, rfl]
      · exact (mem_comp.1 g.val.property).2 e' he'
  have h3 := Subgroup.card_mul_index ψ.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 h1, Subgroup.card_top] at h3
  rw [h2, mul_comm]
  exact h3

/-- One bond, if it changes the number of the spins by a fixed factor in an event. -/
theorem eventWeight_mem_mul {e : E} {r : ℝ} {P : Finset E → Prop}
    (hP : IsFree P e) (h : ∀ O, e ∉ O → P O →
      r * clusterWeight G S a B (insert e O) = a e * clusterWeight G S a B O) :
    (r + a e) * eventWeight (fun e ↦ constOn G (S e)) a (constOn G B) (fun O ↦ P O ∧ e ∈ O) =
      a e * eventWeight (fun e ↦ constOn G (S e)) a (constOn G B) P := by
  classical
  have h1 : r * eventWeight (fun e ↦ constOn G (S e)) a (constOn G B) (fun O ↦ P O ∧ e ∈ O) =
      a e * eventWeight (fun e ↦ constOn G (S e)) a (constOn G B) fun O ↦ P O ∧ ¬e ∈ O := by
    simp only [eventWeight]
    rw [mul_sum, mul_sum]
    symm
    refine sum_nbij' (fun O ↦ insert e O) (fun O ↦ O.erase e) ?_ ?_ ?_ ?_ ?_
    · intro O hO
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
      exact mem_filter.2 ⟨mem_univ _, (hP O).2 h1, mem_insert_self e O⟩
    · intro O hO
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hO
      refine mem_filter.2 ⟨mem_univ _, ?_, notMem_erase e O⟩
      rwa [← hP, insert_erase h2]
    · intro O hO
      exact erase_insert (mem_filter.1 hO).2.2
    · intro O hO
      exact insert_erase (mem_filter.1 hO).2.2
    · intro O hO
      exact (h O (mem_filter.1 hO).2.2 (mem_filter.1 hO).2.1).symm
  have h2 := eventWeight_split (K := fun e ↦ constOn G (S e)) (a := a) (D := constOn G B) P
    fun O ↦ e ∈ O
  rw [h2, add_mul, h1]
  ring

section Bond

variable {e : E} {x y : V}

theorem clusterWeight_insert_of_reach (he : ∀ v, v ∈ S e ↔ v = x ∨ v = y) {O : Finset E}
    (hO : e ∉ O) (h : Reach S O {x} y) :
    1 * clusterWeight G S a B (insert e O) = a e * clusterWeight G S a B O := by
  rw [one_mul, clusterWeight, weight, weight, prod_insert hO,
    card_comp_insert_of_reach (fun v hv ↦ (he v).1 hv) h, mul_assoc]

theorem clusterWeight_insert_of_not_reach (he : ∀ v, v ∈ S e ↔ v = x ∨ v = y) {O : Finset E}
    (hO : e ∉ O) (h : ¬Reach S O {x} y) (hB : ∀ b ∈ B, ¬Reach S O {x} b) :
    Nat.card G * clusterWeight G S a B (insert e O) = a e * clusterWeight G S a B O := by
  rw [clusterWeight, weight, weight, prod_insert hO,
    ← card_comp_insert_of_not_reach he h hB]
  push_cast
  ring

theorem isFree_erase (P : Finset E → Prop) : IsFree (fun O ↦ P (O.erase e)) e := fun O ↦ by
  beta_reduce
  rw [erase_insert_eq_erase]

open scoped Classical in
/-- **One bond with a free and with a wired boundary.** -/
theorem mean_mem_sub_le (ha : ∀ e, 0 < a e) (he : ∀ v, v ∈ S e ↔ v = x ∨ v = y) :
    mean (clusterWeight G S a B) (fun O ↦ if e ∈ O then 1 else 0) -
        mean (clusterWeight G S a ∅) (fun O ↦ if e ∈ O then 1 else 0) ≤
      2 * (a e / (1 + a e) - a e / (Nat.card G + a e)) *
        mean (clusterWeight G S a B) fun O ↦ if Reach S O B x then 1 else 0 := by
  have hpos := clusterWeight_pos (G := G) (S := S) ha
  have hq : (1 : ℝ) ≤ Nat.card G := Nat.one_le_cast.2 Nat.card_pos
  have hae := ha e
  set κ := a e / (1 + a e) - a e / (Nat.card G + a e) with hκ
  have hκ0 : 0 ≤ κ := sub_nonneg.2 (div_le_div_of_nonneg_left hae.le (by linarith) (by linarith))
  -- events without the bond `e`
  set J : Finset E → Prop := fun O ↦ Reach S (O.erase e) {x} y with hJ
  set T : Finset E → Prop := fun O ↦ J O ∨ ∃ b ∈ B, Reach S (O.erase e) {x} b with hT
  have hJf : IsFree J e := isFree_erase fun O ↦ Reach S O {x} y
  have hTf : IsFree T e := isFree_erase fun O ↦ Reach S O {x} y ∨ ∃ b ∈ B, Reach S O {x} b
  have hnot : ∀ {P : Finset E → Prop}, IsFree P e → IsFree (fun O ↦ ¬P O) e := fun h O ↦
    not_congr (h O)
  let W : Finset V → (Finset E → Prop) → ℝ := fun B P ↦
    eventWeight (fun e ↦ constOn G (S e)) a (constOn G B) P
  have hW0 : ∀ B, 0 < W B fun _ ↦ True := fun B ↦ eventWeight_true_pos ha
  have hmean : ∀ B (P : Finset E → Prop) [DecidablePred P],
      mean (clusterWeight G S a B) (fun O ↦ if P O then 1 else 0) = W B P / W B fun _ ↦ True :=
    fun B P _ ↦ by
      refine Eq.trans ?_ (mean_event (K := fun e ↦ constOn G (S e)) (a := a) (D := constOn G B) P)
      rw [clusterWeight]
      congr 1
      funext O
      by_cases h : P O
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  have hsplit : ∀ B (P Q : Finset E → Prop), W B P = W B (fun O ↦ Q O ∧ P O) +
      W B fun O ↦ ¬Q O ∧ P O := fun B P Q ↦ by
    refine (eventWeight_split P Q).trans (congrArg₂ (· + ·) ?_ ?_) <;>
      exact eventWeight_congr fun O ↦ and_comm
  have hcompl : ∀ B (P : Finset E → Prop), W B (fun O ↦ ¬P O) = W B (fun _ ↦ True) - W B P :=
    fun B P ↦ by
      have h1 := hsplit B (fun _ ↦ True) P
      simp only [and_true] at h1
      rw [h1, add_sub_cancel_left]
  -- the wired set
  have h1 : W B (fun O ↦ e ∈ O) ≤ a e / (1 + a e) * W B T +
      a e / (Nat.card G + a e) * (W B (fun _ ↦ True) - W B T) := by
    rw [hsplit B _ T, ← hcompl]
    refine add_le_add ?_ (le_of_eq ?_)
    · have h2 := eventWeight_mem_le (K := fun e ↦ constOn G (S e)) (D := constOn G B) ha hTf
      have h3 := eventWeight_split (K := fun e ↦ constOn G (S e)) (a := a) (D := constOn G B) T
        fun O ↦ e ∈ O
      change W B (fun O ↦ T O ∧ e ∈ O) ≤ a e * W B fun O ↦ T O ∧ ¬e ∈ O at h2
      change W B T = W B (fun O ↦ T O ∧ e ∈ O) + W B fun O ↦ T O ∧ ¬e ∈ O at h3
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), h3]
      linarith
    · have h2 := eventWeight_mem_mul (G := G) (S := S) (B := B) (a := a) (r := Nat.card G)
        (hnot hTf)
        fun O hO h ↦ by
          simp only [hT, hJ, erase_eq_of_notMem hO, not_or, not_exists, not_and] at h
          exact clusterWeight_insert_of_not_reach he hO h.1 h.2
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith), mul_comm]
      exact h2
  -- without a wired set
  have h2 : W ∅ (fun O ↦ e ∈ O) = a e / (1 + a e) * W ∅ J +
      a e / (Nat.card G + a e) * (W ∅ (fun _ ↦ True) - W ∅ J) := by
    rw [hsplit ∅ _ J, ← hcompl]
    refine congrArg₂ (· + ·) ?_ ?_
    · have h2 := eventWeight_mem_mul (G := G) (S := S) (B := ∅) (a := a) (r := 1) hJf
        fun O hO h ↦ by
        simp only [hJ, erase_eq_of_notMem hO] at h
        exact clusterWeight_insert_of_reach he hO h
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith), mul_comm]
      exact h2
    · have h2 := eventWeight_mem_mul (G := G) (S := S) (B := ∅) (a := a) (r := Nat.card G)
        (hnot hJf)
        fun O hO h ↦ by
          simp only [hJ, erase_eq_of_notMem hO] at h
          exact clusterWeight_insert_of_not_reach he hO h fun b hb ↦ absurd hb (notMem_empty b)
      rw [div_mul_eq_mul_div, eq_div_iff (by linarith), mul_comm]
      exact h2
  -- the events
  set θ := mean (clusterWeight G S a B) (fun O ↦ if Reach S O B x then 1 else 0) with hθ
  have h3 : mean (clusterWeight G S a B) (fun O ↦ if T O then 1 else 0) ≤
      mean (clusterWeight G S a B) (fun O ↦ if J O then 1 else 0) + θ := by
    rw [hθ, mean, mean, mean, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun O _ ↦ ?_)
      (sum_nonneg fun O _ ↦ (hpos B O).le)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hpos B O).le
    by_cases h4 : J O
    · rw [ite_eq_left (.inl h4 : T O), ite_eq_left h4]
      exact le_add_of_nonneg_right (reach_nonneg _ _ _)
    · by_cases h5 : T O
      · obtain ⟨b, hb, h6⟩ := h5.resolve_left h4
        have h7 : Reach S O B x := by
          have h8 : ∀ v, Reach S O {x} v → Reach S O B v → Reach S O B x := fun v hv ↦ by
            induction hv with
            | start hv => rw [mem_singleton.1 hv]; exact id
            | step _ he hu hw ih => exact fun h ↦ ih (h.step he hw hu)
          exact h8 b (h6.mono (erase_subset e O)) (.start hb)
        rw [ite_eq_left h5, ite_eq_left h7, ite_eq_right h4, zero_add]
      · rw [ite_eq_right h5]
        exact add_nonneg (by split_ifs; norm_num) (reach_nonneg _ _ _)
  have h4 : mean (clusterWeight G S a B) (fun O ↦ if J O then 1 else 0) ≤
      mean (clusterWeight G S a ∅) (fun O ↦ if J O then 1 else 0) + θ := by
    have h5 := mean_wired_sub_le (G := G) (S := S) (B := B) ha
      (f := fun O ↦ if J O then 1 else 0) (fun O ↦ by split_ifs <;> norm_num)
      (fun O ↦ by split_ifs <;> norm_num) (fun O O' hO ↦ by
        beta_reduce
        split_ifs with h5 h6
        exacts [le_rfl, (h6 (h5.mono (erase_subset_erase e hO))).elim, zero_le_one, le_rfl])
      {x} fun O h ↦ by
        have h6 : ∀ v, Reach S O {x} v → ¬Reach S O B v := fun v hv ↦ by
          induction hv with
          | start hv => rw [mem_singleton.1 hv]; exact h x (mem_singleton_self x)
          | step _ he hu hw ih => exact fun h7 ↦ ih (h7.step he hw hu)
        have h7 : ∀ v, Reach S (O.erase e) {x} v →
            Reach S ((O \ touching S B O).erase e) {x} v := fun v hv ↦ by
          induction hv with
          | start hv => exact .start hv
          | @step u w e' hr he' hu hw ih =>
            obtain ⟨h8, h9⟩ := mem_erase.1 he'
            refine .step ih (mem_erase.2 ⟨h8, mem_sdiff.2 ⟨h9, fun h10 ↦ ?_⟩⟩) hu hw
            obtain ⟨v', hv', h11⟩ := mem_touching.1 h10
            exact h6 u (hr.mono (erase_subset e O)) (h11.step h9 hv' hu)
        split_ifs with h8 h9
        exacts [le_rfl, (h9 (h7 y h8)).elim, zero_le_one, le_rfl]
    simpa using h5
  -- the sum
  rw [hmean B T, hmean B J] at h3
  rw [hmean B J, hmean ∅ J] at h4
  rw [hmean B fun O ↦ e ∈ O, hmean ∅ fun O ↦ e ∈ O]
  have h5 : W B (fun O ↦ e ∈ O) / W B (fun _ ↦ True) ≤
      a e / (Nat.card G + a e) + κ * (W B T / W B fun _ ↦ True) := by
    rw [div_le_iff₀ (hW0 B), add_mul, mul_assoc, div_mul_cancel₀ _ (hW0 B).ne']
    refine h1.trans (le_of_eq ?_)
    rw [hκ]
    ring
  have h6 : W ∅ (fun O ↦ e ∈ O) / W ∅ (fun _ ↦ True) =
      a e / (Nat.card G + a e) + κ * (W ∅ J / W ∅ fun _ ↦ True) := by
    rw [div_eq_iff (hW0 ∅).ne', add_mul, mul_assoc, div_mul_cancel₀ _ (hW0 ∅).ne', h2, hκ]
    ring
  have h7 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left h4 θ)) hκ0
  rw [h6]
  linarith

end Bond

end LGT.HomogeneousClusters

end
