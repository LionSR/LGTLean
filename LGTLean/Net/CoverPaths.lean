/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsSlit

/-!
# Paths on the torus and their lifts

The random clusters on the torus `(ℤ/M)^d × ℤ/T` in space and time
(`LGTLean/Net/SpaceTimeTorus.lean`). A path of open bonds lifts to the cover `ℤ^d × ℤ`. Let
`P(x → y)` be the probability that an open path lifts to one from `x` to `y`
(`LGT.SpaceTime.Joined`).

* `LGT.SpaceTime.slitSpins_eq_empty`: if an open path lifts to one from `0` to `M e_i`, then no
  spins fit to the open bonds with a twist that is not trivial in the direction `i`, for any twist
  in time.
* `LGT.SpaceTime.prob_joined_pow_le`: `P(0 → k e_i)^m ≤ P(0 → m k e_i)`, by positive association.
* `LGT.SpaceTime.prob_joined_sq_le`: **`P(0 → z)² ≤ P(0 → 2 z_i e_i)`**, by the reflection of the
  other coordinates. So a decay along one axis in space is one for all points that are far in this
  direction, at all times.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M T : ℕ}

/-! ### The cover -/

/-- The points of the cover of the torus. -/
abbrev Cover (d : ℕ) := (Fin d → ℤ) × ℤ

/-- The step in a direction. -/
def coverStep : Option (Fin d) → Cover d
  | none => (0, 1)
  | some i => (Pi.single i 1, 0)

/-- The projection on the torus. -/
def proj (z : Cover d) : Vertex d M T := (fun i ↦ (z.1 i : ZMod M), (z.2 : ZMod T))

theorem proj_add (y z : Cover d) : (proj (y + z) : Vertex d M T) = proj y + proj z := by
  refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [proj]

theorem proj_neg (y : Cover d) : (proj (-y) : Vertex d M T) = -proj y := by
  refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [proj]

theorem proj_coverStep (o : Option (Fin d)) : (proj (coverStep o) : Vertex d M T) = step o := by
  rcases o with - | i
  · simp only [proj, coverStep, step]
    refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp
  · simp only [proj, coverStep, step]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp

theorem proj_zero : (proj (0 : Cover d) : Vertex d M T) = 0 := by
  refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [proj]

/-- Two points of the cover are the ends of a lift of an open bond. -/
def Adj (O : Finset (Bond d M T)) (y z : Cover d) : Prop :=
  ∃ o, z = y + coverStep o ∧ (proj y, o) ∈ O ∨ y = z + coverStep o ∧ (proj z, o) ∈ O

theorem Adj.symm {O : Finset (Bond d M T)} {y z : Cover d} (h : Adj O y z) : Adj O z y := by
  obtain ⟨o, h⟩ := h
  exact ⟨o, h.symm⟩

theorem Adj.mono {O O' : Finset (Bond d M T)} (h : O ⊆ O') {y z : Cover d} (hy : Adj O y z) :
    Adj O' y z := by
  obtain ⟨o, h1 | h1⟩ := hy
  exacts [⟨o, .inl ⟨h1.1, h h1.2⟩⟩, ⟨o, .inr ⟨h1.1, h h1.2⟩⟩]

/-- **An open path lifts to one in `S` from `x`.** -/
inductive Joined (O : Finset (Bond d M T)) (S : Set (Cover d)) (x : Cover d) : Cover d → Prop
  | start : x ∈ S → Joined O S x x
  | step {y z : Cover d} : Joined O S x y → Adj O y z → z ∈ S → Joined O S x z

namespace Joined

variable {O O' : Finset (Bond d M T)} {S S' : Set (Cover d)} {x y z : Cover d}

theorem mono (h : Joined O S x y) (hO : O ⊆ O') (hS : S ⊆ S') : Joined O' S' x y := by
  induction h with
  | start h => exact .start (hS h)
  | step _ h1 h2 ih => exact ih.step (h1.mono hO) (hS h2)

theorem mem (h : Joined O S x y) : y ∈ S := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

theorem trans (h : Joined O S x y) (h' : Joined O S y z) : Joined O S x z := by
  induction h' with
  | start _ => exact h
  | step _ h1 h2 ih => exact ih.step h1 h2

theorem mem_start (h : Joined O S x y) : x ∈ S := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem symm (h : Joined O S x y) : Joined O S y x := by
  induction h with
  | start h => exact .start h
  | step h1 h2 h3 ih => exact ((Joined.start h3).step h2.symm h1.mem).trans ih

/-- A function that is constant along the open bonds. -/
theorem eq_of_forall {A : Type*} {f : Cover d → A} (hf : ∀ y z, Adj O y z → f y = f z)
    (h : Joined O S x y) : f x = f y := by
  induction h with
  | start h => rfl
  | step _ h1 _ ih => exact ih.trans (hf _ _ h1)

end Joined

variable [NeZero M] [NeZero T]

/-! ### Loops around the torus and twists -/

section Twist

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- The vector of the length `k` in the direction `i`. -/
def axis (i : Fin d) (k : ℤ) : Cover d := (Pi.single i k, 0)

/-- **A loop around the torus excludes the twists** that are not trivial in its direction, with any
twist `k` in time. -/
theorem slitSpins_eq_empty {γ : Fin d → K} {i : Fin d} (hγ : γ i ≠ 1) {O : Finset (Bond d M T)}
    (h : Joined O Set.univ 0 (axis i M)) (k : K) : slitSpins γ (fun _ ↦ k) O = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun g hg ↦ hγ ?_
  have hg := (mem_filter.1 hg).2
  -- the spins on the cover
  set f : Cover d → K := fun z ↦ g (proj z) * (∏ j, γ j ^ (z.1 j / (M : ℤ)))⁻¹ * k ^ (z.2 / (T : ℤ))
    with hf
  have hstep : ∀ (z : Cover d) (o : Option (Fin d)), ((proj z, o) : Bond d M T) ∈ O →
      f z = f (z + coverStep o) := fun z o ho ↦ by
    have h1 := hg _ ho
    simp only [hf, proj_add, proj_coverStep]
    rcases o with - | j
    · simp only [IsSlit, true_and, twist, mul_one] at h1
      have h2 : ∀ j, (z + coverStep none).1 j = z.1 j := fun j ↦ by simp [coverStep]
      have h3 : (z + coverStep none).2 = z.2 + 1 := by simp [coverStep]
      simp only [h2, h3]
      rw [ediv_add_one, zpow_add]
      change (if (z.2 : ZMod T) + 1 = 0 then _ else _) at h1
      split_ifs with h4
      · rw [ite_eq_left h4] at h1
        rw [h1, zpow_one]
        rw [mul_right_comm _ k, mul_assoc _ k, mul_comm k]
      · rw [ite_eq_right h4] at h1
        rw [h1, zpow_zero, mul_one]
    · simp only [IsSlit, reduceCtorEq, false_and, ite_false] at h1
      have h2 : ∀ l, (z + coverStep (some j)).1 l = z.1 l + if l = j then 1 else 0 := fun l ↦ by
        by_cases hl : l = j
        · subst hl; simp [coverStep]
        · simp [coverStep, hl]
      have h3 : (z + coverStep (some j)).2 = z.2 := by simp [coverStep]
      simp only [h2, h3]
      have h4 : ∏ l, γ l ^ ((z.1 l + if l = j then 1 else 0) / (M : ℤ)) =
          (∏ l, γ l ^ (z.1 l / (M : ℤ))) * spaceTwist γ ((proj z : Vertex d M T).1, j) := by
        rw [← mul_prod_erase univ _ (mem_univ j),
          ← mul_prod_erase univ (fun l ↦ γ l ^ (z.1 l / (M : ℤ))) (mem_univ j), ite_eq_left rfl,
          ediv_add_one, zpow_add]
        have h5 : ∏ l ∈ univ.erase j, γ l ^ ((z.1 l + if l = j then 1 else 0) / (M : ℤ)) =
            ∏ l ∈ univ.erase j, γ l ^ (z.1 l / (M : ℤ)) := prod_congr rfl fun l hl ↦ by
          rw [ite_eq_right (ne_of_mem_erase hl), add_zero]
        rw [h5]
        have h6 : spaceTwist γ ((proj z : Vertex d M T).1, j) =
            if (z.1 j : ZMod M) + 1 = 0 then γ j else 1 := rfl
        rw [h6]
        split_ifs
        · rw [zpow_one, mul_right_comm]
        · rw [zpow_zero, mul_one, mul_one]
      rw [h4, ← h1]
      simp only [twist, mul_inv]
      congr 1
      rw [mul_assoc, mul_comm (spaceTwist γ _), mul_assoc, inv_mul_cancel, mul_one]
  have h1 := h.eq_of_forall (f := f) fun y z ⟨o, h2⟩ ↦ by
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    exacts [hstep y o h2, (hstep z o h2).symm]
  have hM : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have h2 : (proj (axis i (M : ℤ)) : Vertex d M T) = proj 0 := by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j = i
    · subst hj; simp [proj, axis]
    · simp [proj, axis, hj]
  have h3 : ∏ j, γ j ^ ((axis i (M : ℤ)).1 j / (M : ℤ)) = γ i := by
    rw [prod_eq_single i (fun j _ hj ↦ by simp [axis, hj]) fun h ↦ (h (mem_univ _)).elim]
    simp [axis, Int.ediv_self hM]
  simp only [hf, h2, h3] at h1
  have h4 : (axis i (M : ℤ)).2 = 0 := rfl
  simp only [h4, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.zero_ediv, zpow_zero,
    prod_const_one, inv_one, mul_one] at h1
  exact inv_eq_one.1 (mul_eq_left.1 h1.symm)

end Twist

/-! ### Probabilities -/

variable (K : Type*) [CommGroup K] [Finite K]

open scoped Classical in
/-- **The probability of an event** for the random clusters on the torus. -/
def prob (q α β τ : ℝ) (P : Finset (Bond d M T) → Prop) : ℝ :=
  mean (clusterWeight K ends (odds q α β τ) ∅) fun O ↦ if P O then 1 else 0

variable {K} {q α β τ : ℝ}

section Prob

variable (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)

include hq hα hβ hτ

theorem prob_mono {P Q : Finset (Bond d M T) → Prop} (h : ∀ O, P O → Q O) :
    prob K q α β τ P ≤ prob K q α β τ Q := by
  classical
  refine mean_mono (clusterWeight_pos (odds_pos hq hα hβ hτ) ∅) fun O ↦ ?_
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h O h1)).elim, zero_le_one, le_rfl]

theorem prob_mem_Icc (P : Finset (Bond d M T) → Prop) : prob K q α β τ P ∈ Set.Icc 0 1 := by
  classical
  exact mean_mem_Icc (clusterWeight_pos (odds_pos hq hα hβ hτ) ∅)
    (fun O ↦ by split_ifs <;> norm_num) fun O ↦ by split_ifs <;> norm_num

/-- **Positive association.** -/
theorem prob_mul_le {P Q : Finset (Bond d M T) → Prop} (hP : ∀ O O', O ⊆ O' → P O → P O')
    (hQ : ∀ O O', O ⊆ O' → Q O → Q O') :
    prob K q α β τ P * prob K q α β τ Q ≤ prob K q α β τ fun O ↦ P O ∧ Q O := by
  classical
  have hm : ∀ {P : Finset (Bond d M T) → Prop}, (∀ O O', O ⊆ O' → P O → P O') →
      Monotone fun O ↦ if P O then (1 : ℝ) else 0 := fun h O O' hO ↦ by
    beta_reduce
    split_ifs with h1 h2
    exacts [le_rfl, (h2 (h O O' hO h1)).elim, zero_le_one, le_rfl]
  have h1 := cov_nonneg (isMonotoneWeight_weight _ _ (odds_pos hq hα hβ hτ)) (hm hP) (hm hQ)
    (μ := clusterWeight K ends (odds (d := d) (M := M) (T := T) q α β τ) ∅)
  rw [cov, sub_nonneg] at h1
  refine h1.trans (le_of_eq ?_)
  unfold prob
  congr 1
  funext O
  by_cases h2 : P O <;> by_cases h3 : Q O <;> simp [h2, h3]

end Prob

/-- **Symmetries.** -/
theorem prob_map (φ : Vertex d M T ≃ Vertex d M T) (ψ : Bond d M T ≃ Bond d M T)
    (hS : ∀ e, ends (ψ e) = (ends e).map φ.toEmbedding) (ho : ∀ e, (ψ e).2 = e.2)
    (P : Finset (Bond d M T) → Prop) :
    prob K q α β τ (fun O : Finset (Bond d M T) ↦ P (O.map ψ.toEmbedding)) = prob K q α β τ P := by
  classical
  have h2 : ∀ F : Finset (Bond d M T) → ℝ,
      ∑ O, F O = ∑ O : Finset (Bond d M T), F (O.map ψ.toEmbedding) := fun F ↦
    (Equiv.sum_comp (Equiv.finsetCongr ψ) F).symm
  have h3 : ∀ O : Finset (Bond d M T), clusterWeight K ends (odds q α β τ) ∅ (O.map ψ.toEmbedding) =
      clusterWeight K ends (odds q α β τ) ∅ O := fun O ↦ by
    have h4 := clusterWeight_map (G := K) (S := ends) (a := odds q α β τ) φ ψ hS
      (fun e ↦ by rw [odds, odds, ho]) ∅ O
    rwa [Finset.map_empty] at h4
  unfold prob mean
  rw [h2 fun O ↦ (if P O then (1 : ℝ) else 0) * _, h2 (clusterWeight K ends (odds q α β τ) ∅)]
  simp only [h3]

/-! ### Translations -/

theorem adj_map_translate (w : Cover d) {O : Finset (Bond d M T)} {y z : Cover d}
    (h : Adj O y z) : Adj (O.map ((Equiv.addRight (proj w)).prodCongr
      (Equiv.refl (Option (Fin d)))).toEmbedding) (y + w) (z + w) := by
  obtain ⟨o, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  · refine ⟨o, .inl ⟨add_right_comm _ _ _, mem_map.2 ⟨_, h, ?_⟩⟩⟩
    exact Prod.ext (proj_add y w).symm rfl
  · refine ⟨o, .inr ⟨add_right_comm _ _ _, mem_map.2 ⟨_, h, ?_⟩⟩⟩
    exact Prod.ext (proj_add z w).symm rfl

theorem joined_map_translate (w : Cover d) {O : Finset (Bond d M T)} {x y : Cover d}
    (h : Joined O Set.univ x y) : Joined (O.map ((Equiv.addRight (proj w)).prodCongr
      (Equiv.refl (Option (Fin d)))).toEmbedding) Set.univ (x + w) (y + w) := by
  induction h with
  | start _ => exact .start (Set.mem_univ _)
  | step _ h1 _ ih => exact ih.step (adj_map_translate w h1) (Set.mem_univ _)

section Bounds

variable (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)

include hq hα hβ hτ

/-- The probability of a connection does not change under translations. -/
theorem prob_joined_le_translate (w x y : Cover d) :
    prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ x y) ≤
      prob K q α β τ fun O : Finset (Bond d M T) ↦ Joined O Set.univ (x + w) (y + w) := by
  rw [← prob_map (K := K) (q := q) (α := α) (β := β) (τ := τ) (Equiv.addRight (proj w))
    ((Equiv.addRight (proj w)).prodCongr (Equiv.refl (Option (Fin d)))) (fun e ↦ ?_) (fun _ ↦ rfl)
    fun O : Finset (Bond d M T) ↦ Joined O Set.univ (x + w) (y + w)]
  · exact prob_mono hq hα hβ hτ fun O h ↦ joined_map_translate w h
  · simp only [ends, map_insert, map_singleton]
    congr 2
    exact add_right_comm _ _ _

/-- **A chain of connections.** -/
theorem prob_joined_pow_le (i : Fin d) (k : ℤ) (m : ℕ) :
    prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (axis i k)) ^ m ≤
      prob K q α β τ fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (axis i (m * k)) := by
  have hadd : ∀ a b : ℤ, axis i a + axis i b = axis i (a + b) := fun a b ↦ by
    simp [axis, Pi.single_add]
  induction m with
  | zero =>
    rw [pow_zero]
    have h1 : axis i ((0 : ℕ) * k) = 0 := by simp [axis]
    rw [h1]
    have h2 : (fun O : Finset (Bond d M T) ↦ Joined O Set.univ (0 : Cover d) 0) = fun _ ↦ True :=
      funext fun O ↦ eq_true (.start (Set.mem_univ _))
    rw [h2, prob]
    simp only [ite_true]
    refine le_of_eq ?_
    rw [mean, eq_comm, div_eq_one_iff_eq]
    · simp only [one_mul]
    · exact (sum_pos (fun O _ ↦ clusterWeight_pos (odds_pos hq hα hβ hτ) ∅ O) univ_nonempty).ne'
  | succ m ih =>
    rw [pow_succ]
    have h0 := (prob_mem_Icc (K := K) hq hα hβ hτ
      fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (axis i k)).1
    have h1 := prob_joined_le_translate (K := K) (M := M) (T := T) hq hα hβ hτ (axis i (m * k)) 0
      (axis i k)
    rw [zero_add, hadd, ← one_add_mul (m : ℤ) k, add_comm (1 : ℤ)] at h1
    refine (mul_le_mul ih h1 h0 (prob_mem_Icc hq hα hβ hτ _).1).trans
      ((prob_mul_le hq hα hβ hτ (fun O O' h h' ↦ h'.mono h subset_rfl)
        fun O O' h h' ↦ h'.mono h subset_rfl).trans (prob_mono hq hα hβ hτ fun O h ↦ ?_))
    have h2 := h.1.trans h.2
    push_cast
    exact h2

end Bounds

/-! ### Reflections -/

/-- The reflection of time and of all coordinates but `i`. -/
def coverFlip (i : Fin d) (z : Cover d) : Cover d := (fun j ↦ if j = i then z.1 j else -z.1 j, -z.2)

/-- The reflection of the torus. -/
def flip (i : Fin d) : Vertex d M T ≃ Vertex d M T where
  toFun z := (fun j ↦ if j = i then z.1 j else -z.1 j, -z.2)
  invFun z := (fun j ↦ if j = i then z.1 j else -z.1 j, -z.2)
  left_inv z := by
    refine Prod.ext (funext fun j ↦ ?_) (neg_neg _)
    by_cases h : j = i <;> simp [h]
  right_inv z := by
    refine Prod.ext (funext fun j ↦ ?_) (neg_neg _)
    by_cases h : j = i <;> simp [h]

theorem flip_flip (i : Fin d) (z : Vertex d M T) : flip i (flip i z) = z := (flip i).left_inv z

theorem flip_sub (i : Fin d) (y z : Vertex d M T) : flip i (y - z) = flip i y - flip i z := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases h : j = i
    · simp [flip, h]
    · simp [flip, h, sub_eq_add_neg, add_comm]
  · simp [flip, sub_eq_add_neg, add_comm]

theorem flip_add (i : Fin d) (y z : Vertex d M T) : flip i (y + z) = flip i y + flip i z := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases h : j = i
    · simp [flip, h]
    · simp [flip, h, add_comm]
  · simp [flip, add_comm]

theorem flip_step (i : Fin d) (o : Option (Fin d)) :
    flip i (step o : Vertex d M T) = if o = some i then step o else -step o := by
  rcases o with - | j
  · refine Prod.ext (funext fun l ↦ ?_) ?_ <;> simp [flip, step]
  · by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl]
      refine Prod.ext (funext fun l ↦ ?_) ?_
      · by_cases hl : l = j
        · simp [flip, hl]
        · simp [flip, step, hl]
      · simp [flip, step]
    · rw [ite_eq_right (by simpa using h)]
      refine Prod.ext (funext fun l ↦ ?_) ?_
      · by_cases hl : l = i
        · subst hl
          simp [flip, step, Ne.symm h]
        · simp [flip, hl]
      · simp [flip, step]

/-- The reflection of the bonds. -/
def bondFlip (i : Fin d) : Bond d M T ≃ Bond d M T where
  toFun e := (if e.2 = some i then flip i e.1 else flip i e.1 - step e.2, e.2)
  invFun e := (if e.2 = some i then flip i e.1 else flip i e.1 - step e.2, e.2)
  left_inv e := by
    refine Prod.ext ?_ rfl
    by_cases h : e.2 = some i
    · simp [h, flip_flip]
    · simp [h, flip_flip, flip_sub, flip_step]
  right_inv e := by
    refine Prod.ext ?_ rfl
    by_cases h : e.2 = some i
    · simp [h, flip_flip]
    · simp [h, flip_flip, flip_sub, flip_step]

theorem ends_bondFlip (i : Fin d) (e : Bond d M T) :
    ends (bondFlip i e) = (ends e).map (flip i).toEmbedding := by
  simp only [ends, map_insert, map_singleton, Equiv.coe_toEmbedding, flip_add, flip_step]
  by_cases h : e.2 = some i
  · simp [bondFlip, h]
  · simp only [bondFlip, Equiv.coe_fn_mk, h, ite_false, sub_add_cancel, ← sub_eq_add_neg]
    exact pair_comm _ _

theorem proj_coverFlip (i : Fin d) (z : Cover d) :
    (proj (coverFlip i z) : Vertex d M T) = flip i (proj z) := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · by_cases h : j = i <;> simp [proj, coverFlip, flip, h]
  · simp [proj, coverFlip, flip]

theorem coverFlip_add_coverStep (i : Fin d) (z : Cover d) (o : Option (Fin d)) :
    coverFlip i (z + coverStep o) =
      if o = some i then coverFlip i z + coverStep o else coverFlip i z - coverStep o := by
  rcases o with - | j
  · refine Prod.ext (funext fun l ↦ ?_) ?_
    · simp [coverFlip, coverStep]
    · simp [coverFlip, coverStep]
      ring
  · by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl]
      refine Prod.ext (funext fun l ↦ ?_) ?_
      · by_cases hl : l = j
        · simp [coverFlip, hl]
        · simp [coverFlip, coverStep, hl]
      · simp [coverFlip, coverStep]
    · rw [ite_eq_right (by simpa using h)]
      refine Prod.ext (funext fun l ↦ ?_) ?_
      · by_cases hl : l = i
        · subst hl
          simp [coverFlip, coverStep, Ne.symm h]
        · simp [coverFlip, hl]
          ring
      · simp [coverFlip, coverStep]

theorem adj_map_flip (i : Fin d) {O : Finset (Bond d M T)} {y z : Cover d} (h : Adj O y z) :
    Adj (O.map (bondFlip i).toEmbedding) (coverFlip i y) (coverFlip i z) := by
  have key : ∀ (y : Cover d) (o : Option (Fin d)), ((proj y, o) : Bond d M T) ∈ O →
      Adj (O.map (bondFlip i).toEmbedding) (coverFlip i y) (coverFlip i (y + coverStep o)) :=
    fun y o ho ↦ by
      have h1 := mem_map_of_mem (bondFlip i).toEmbedding ho
      rw [coverFlip_add_coverStep]
      by_cases h : o = some i
      · rw [ite_eq_left h]
        refine ⟨o, .inl ⟨rfl, ?_⟩⟩
        rw [proj_coverFlip]
        simpa [bondFlip, h] using h1
      · rw [ite_eq_right h]
        refine ⟨o, .inr ⟨(sub_add_cancel _ _).symm, ?_⟩⟩
        rw [sub_eq_add_neg, proj_add, proj_neg, proj_coverStep, proj_coverFlip, ← sub_eq_add_neg]
        simpa [bondFlip, h] using h1
  obtain ⟨o, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
  exacts [key y o h, (key z o h).symm]

theorem joined_map_flip (i : Fin d) {O : Finset (Bond d M T)} {x y : Cover d}
    (h : Joined O Set.univ x y) :
    Joined (O.map (bondFlip i).toEmbedding) Set.univ (coverFlip i x) (coverFlip i y) := by
  induction h with
  | start _ => exact .start (Set.mem_univ _)
  | step _ h1 _ ih => exact ih.step (adj_map_flip i h1) (Set.mem_univ _)

section Bounds

variable (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ)

include hq hα hβ hτ

/-- **A connection to any point is at most as likely as the root of one along an axis**, to twice
the coordinate. -/
theorem prob_joined_sq_le (i : Fin d) (z : Cover d) :
    prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 z) ^ 2 ≤
      prob K q α β τ fun O : Finset (Bond d M T) ↦
        Joined O Set.univ 0 (axis i ((2 * (z.1 i).natAbs : ℕ) : ℤ)) := by
  have h0 := (prob_mem_Icc (K := K) hq hα hβ hτ
    fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 z).1
  -- the reflected path
  have h1 : prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 z) ≤
      prob K q α β τ fun O : Finset (Bond d M T) ↦ Joined O Set.univ z (axis i (2 * z.1 i)) := by
    have h2 : prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 z) ≤
        prob K q α β τ fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (coverFlip i z) := by
      rw [← prob_map (K := K) (q := q) (α := α) (β := β) (τ := τ) (flip i) (bondFlip i)
        (ends_bondFlip i) (fun _ ↦ rfl)
        fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (coverFlip i z)]
      refine prob_mono hq hα hβ hτ fun O h ↦ ?_
      have h3 := joined_map_flip i h
      have h4 : coverFlip i (0 : Cover d) = 0 := by
        refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp [coverFlip]
      rwa [h4] at h3
    refine h2.trans ((prob_joined_le_translate hq hα hβ hτ z _ _).trans (le_of_eq ?_))
    have h3 : coverFlip i z + z = axis i (2 * z.1 i) := by
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · by_cases h : j = i
        · subst h
          simp [coverFlip, axis]
          ring
        · simp [coverFlip, axis, h]
      · simp [coverFlip, axis]
    rw [zero_add, h3]
  have h2 : prob K q α β τ (fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 z) ^ 2 ≤
      prob K q α β τ fun O : Finset (Bond d M T) ↦ Joined O Set.univ 0 (axis i (2 * z.1 i)) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left h1 h0).trans
      ((prob_mul_le hq hα hβ hτ (fun O O' h h' ↦ h'.mono h subset_rfl)
        fun O O' h h' ↦ h'.mono h subset_rfl).trans
          (prob_mono hq hα hβ hτ fun O h ↦ h.1.trans h.2))
  -- the sign
  rcases le_total 0 (z.1 i) with h | h
  · have h3 : ((2 * (z.1 i).natAbs : ℕ) : ℤ) = 2 * z.1 i := by omega
    rwa [h3]
  · have h3 : ((2 * (z.1 i).natAbs : ℕ) : ℤ) = -(2 * z.1 i) := by omega
    rw [h3]
    refine h2.trans ((prob_joined_le_translate hq hα hβ hτ (axis i (-(2 * z.1 i))) _ _).trans
      (prob_mono hq hα hβ hτ fun O h ↦ ?_))
    have h4 : axis i (2 * z.1 i) + axis i (-(2 * z.1 i)) = 0 := by
      simp [axis, ← Pi.single_add]
    rw [zero_add, h4] at h
    exact h.symm

end Bounds

end LGT.SpaceTime

end
