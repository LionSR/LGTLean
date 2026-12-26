/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpaceTimeExcess

/-!
# Order of the dual spins where the finite criterion fails

The dual spins of the `ℤ₂` gauge theory in the plane, on the torus `(ℤ/L)² × ℤ/N`, `N = T (m + 1)`,
with the couplings of the time step `1/(m + 1)` (`LGT.GroupElement.stepPlane`).

If the finite criterion fails at `(a, β)` (`LGT.GroupElement.HasFiniteCriterion`), then for every
`ρ > 1` there is `c > 0` such that at `(ρ a, β/ρ)` the correlations of two dual spins at the same
time and at any fixed distance are at least `c`, if `L` and `T` are large, for all small time steps
(`LGT.GroupElement.exists_box_order`).

*Proof.*

1. In random clusters let all couplings be multiplied by `s ≥ 1`. The sums over the links that leave
   a set increase with `s`, so they are at least `1/2`, and every spin is joined to the hyperplanes
   through the origin with at least a probability `c₁ > 0` (`LGT.Ising.le_joinedWith`,
   `LGT.GroupElement.le_joinedWith_box`).
2. The free energy of the fixed spins on the hyperplanes is at most
   `Λ = L² log 2 + 4 |β| L T` (`LGT.GroupElement.spinSum_walls_le`), and at some `s` between two
   given numbers their effect on neighbours is bounded by `Λ`
   (`LGT.Ising.exists_sum_weighted_excess_le`).
3. This effect spreads to spins at a fixed distance in space with a factor that does not depend on
   the time step (`LGT.GroupElement.boxExcess_step`). It is a sum over `L² N` positions, so the
   correlations without the hyperplanes are at least `c₁² - C Λ/(L² T)`.
4. The couplings multiplied by `s < ρ` are at most those at `(ρ a, β/ρ)`, for small time steps.
-/

open Finset Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising

/-! ### Couplings of random clusters -/

/-- The coupling of the spins for a coupling of the random clusters. -/
def closedWeight (α : ℝ) : ℝ := α / (2 + α)

theorem closedWeight_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ closedWeight α :=
  div_nonneg hα (by linarith)

theorem closedWeight_lt_one {α : ℝ} (hα : 0 ≤ α) : closedWeight α < 1 := by
  rw [closedWeight, div_lt_one (by linarith)]
  linarith

theorem closedWeight_mono {α α' : ℝ} (hα : 0 ≤ α) (h : α ≤ α') :
    closedWeight α ≤ closedWeight α' := by
  rw [closedWeight, closedWeight, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem closedWeight_openWeight {t : ℝ} (ht1 : t < 1) : closedWeight (openWeight t) = t := by
  have h1 : 1 - t ≠ 0 := (sub_pos.2 ht1).ne'
  rw [closedWeight, openWeight]
  have h2 : 2 + 2 * t / (1 - t) = 2 / (1 - t) := by field_simp; ring
  rw [h2]
  field_simp

theorem mul_one_sub_closedWeight {α : ℝ} (hα : 0 ≤ α) :
    α * (1 - closedWeight α) = 2 * closedWeight α := by
  have h1 : 2 + α ≠ 0 := by linarith
  rw [closedWeight]
  field_simp
  ring

theorem openWeight_timeCoupling {r : ℝ} (hr : 0 < r) :
    openWeight (timeCoupling r) = 1 / Real.tanh r - 1 := by
  have h1 := tanh_pos hr
  have h2 := Real.tanh_lt_one r
  have h3 : 1 - timeCoupling r = 2 * Real.tanh r / (1 + Real.tanh r) := by
    rw [timeCoupling]
    field_simp
    ring
  rw [openWeight, h3, timeCoupling]
  field_simp

theorem tanh_le_self {r : ℝ} (hr : 0 ≤ r) : Real.tanh r ≤ r := by
  have h2 : Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos r)]
  -- `r cosh r - sinh r` increases
  have hd : ∀ x : ℝ, HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x :=
    fun x ↦ (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  have hm : MonotoneOn (fun x ↦ x * Real.cosh x - Real.sinh x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact mul_nonneg hx.le (Real.sinh_nonneg_iff.2 hx.le)
  have h3 := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h3
  linarith

theorem div_one_add_le_tanh {r : ℝ} (hr : 0 ≤ r) : r / (1 + r) ≤ Real.tanh r := by
  have h2 : Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos r
  have h5 := Real.exp_pos (-r)
  have h1 : Real.tanh r * (1 + Real.exp (-(2 * r))) = 1 - Real.exp (-(2 * r)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
    linear_combination (Real.exp (-r) / 2 + Real.exp (-r) / 2) * h3
  have h6 : Real.exp (-(2 * r)) * (1 + 2 * r) ≤ 1 := by
    have h7 := Real.add_one_le_exp (2 * r)
    have h8 : Real.exp (-(2 * r)) * Real.exp (2 * r) = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ Real.exp (-(2 * r)) * Real.exp (2 * r) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := h8
  have h7 := Real.exp_pos (-(2 * r))
  rw [div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < 1 + Real.exp (-(2 * r)))
  have h8 : Real.tanh r * (1 + r) * (1 + Real.exp (-(2 * r))) =
      (1 - Real.exp (-(2 * r))) * (1 + r) := by rw [← h1]; ring
  rw [h8]
  nlinarith

/-- The couplings of the random clusters for the time step `1/(m + 1)`. -/
def stepOpen (a β : ℝ) (m : ℕ) (i : Option (Fin 2)) : ℝ := openWeight (stepPlane a β m i)

section Estimates

variable {a β : ℝ}

theorem stepOpen_nonneg (ha : 0 ≤ a) (hβ : β < 0) (m : ℕ) (i : Option (Fin 2)) :
    0 ≤ stepOpen a β m i :=
  openWeight_nonneg (stepPlane_nonneg ha hβ.le m i) (stepPlane_lt_one hβ m i)

theorem closedWeight_stepOpen (hβ : β < 0) (m : ℕ) (i : Option (Fin 2)) :
    closedWeight (stepOpen a β m i) = stepPlane a β m i :=
  closedWeight_openWeight (stepPlane_lt_one hβ m i)

theorem stepOpen_some_ge (m : ℕ) (i : Fin 2) :
    2 * a / (m + 1) ≤ stepOpen a β m (some i) := by
  change _ ≤ openWeight (spaceCoupling (a / (m + 1)))
  rw [openWeight_spaceCoupling]
  have h1 := Real.add_one_le_exp (2 * (a / ((m : ℝ) + 1)))
  have h2 : 2 * (a / ((m : ℝ) + 1)) = 2 * a / (m + 1) := by ring
  linarith

theorem stepOpen_none_eq (hβ : β < 0) (m : ℕ) :
    stepOpen a β m none = 1 / Real.tanh (-(2 * β) / (m + 1)) - 1 :=
  openWeight_timeCoupling (div_pos (by linarith) (by positivity))

theorem stepOpen_none_pos (hβ : β < 0) (m : ℕ) : 0 < stepOpen a β m none := by
  have hr : 0 < -(2 * β) / ((m : ℝ) + 1) := div_pos (by linarith) (by positivity)
  rw [stepOpen_none_eq hβ, sub_pos, one_lt_div (tanh_pos hr)]
  exact Real.tanh_lt_one _

/-- The couplings multiplied by `s < ρ` are at most those at `(ρ a, β/ρ)`. -/
theorem eventually_mul_stepOpen_le (ha : 0 ≤ a) (hβ : β < 0) {s₂ ρ : ℝ} (hs₂ : 1 ≤ s₂)
    (hρ : s₂ < ρ) : ∀ᶠ m : ℕ in atTop, ∀ i, s₂ * stepOpen a β m i ≤
      stepOpen (ρ * a) (β / ρ) m i := by
  have hρ0 : 0 < ρ := by linarith
  have hlim : Tendsto (fun m : ℕ ↦ -(2 * β) / ((m : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 hρ))] with m hm
  have hk : (0 : ℝ) < m + 1 := by positivity
  rintro (- | i)
  · set r := -(2 * β) / ((m : ℝ) + 1) with hr
    have hr0 : 0 < r := div_pos (by linarith) hk
    have hβρ : β / ρ < 0 := div_neg_of_neg_of_pos hβ hρ0
    have h1 : -(2 * (β / ρ)) / ((m : ℝ) + 1) = r / ρ := by rw [hr]; ring
    rw [stepOpen_none_eq hβ, stepOpen_none_eq hβρ, h1, ← hr]
    have h2 : 1 / Real.tanh r - 1 ≤ 1 / r := by
      have h3 := div_one_add_le_tanh hr0.le
      have h4 : 1 / Real.tanh r ≤ 1 / (r / (1 + r)) :=
        one_div_le_one_div_of_le (by positivity) h3
      have h5 : 1 / (r / (1 + r)) = 1 / r + 1 := by field_simp
      linarith
    have h3 : ρ / r ≤ 1 / Real.tanh (r / ρ) := by
      have h4 := one_div_le_one_div_of_le (tanh_pos (by positivity : 0 < r / ρ))
        (tanh_le_self (by positivity : 0 ≤ r / ρ))
      rwa [one_div_div] at h4
    have h4 : s₂ * (1 / r) ≤ ρ / r - 1 := by
      rw [mul_one_div, le_sub_iff_add_le, ← div_self hr0.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hr0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ s₂)]
  · change s₂ * openWeight (spaceCoupling _) ≤ openWeight (spaceCoupling _)
    rw [openWeight_spaceCoupling, openWeight_spaceCoupling]
    set y := Real.exp (2 * (a / ((m : ℝ) + 1))) - 1 with hy
    have hy0 : 0 ≤ y := by
      have h1 := Real.add_one_le_exp (2 * (a / ((m : ℝ) + 1)))
      have h2 : 0 ≤ 2 * (a / ((m : ℝ) + 1)) := by positivity
      linarith
    have h1 := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ y)
      (by linarith : 1 ≤ ρ)
    have h2 : (1 + y) ^ ρ = Real.exp (2 * (ρ * a / ((m : ℝ) + 1))) := by
      rw [hy, add_sub_cancel, ← Real.exp_mul]
      congr 1
      ring
    rw [h2] at h1
    nlinarith

end Estimates

/-! ### The spins are joined to the hyperplanes -/

section Joined

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]

/-- `φ(S, x)` in random clusters. -/
theorem exitWeight_eq {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (S : Finset (Box M)) (x : Box M) :
    exitWeight M (fun i ↦ closedWeight (α i)) S x = ∑ e ∈ leaving (bsrc M) (bdst M) S,
      closedWeight (α e.2) * clusterMean (bsrc M) (bdst M)
        (Ising.inner (bsrc M) (bdst M) S (dirCoupling M α)) ⊤
          (at' x * at' (inEnd (bsrc M) (bdst M) S e)) := by
  refine sum_congr rfl fun e _ ↦ congrArg _ ?_
  refine mean_pair_eq_clusterMean (fun e ↦ ?_) (fun e ↦ ?_) _ _
  · unfold Ising.inner
    split_ifs
    exacts [closedWeight_lt_one (hα e.2), zero_lt_one]
  · unfold Ising.inner
    split_ifs
    · exact mul_one_sub_closedWeight (hα e.2)
    · ring

theorem exitWeight_mono {t t' : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (htt : ∀ i, t i ≤ t' i)
    (ht1 : ∀ i, t' i < 1) (S : Finset (Box M)) (x : Box M) :
    exitWeight M t S x ≤ exitWeight M t' S x := by
  refine sum_le_sum fun e _ ↦ ?_
  have h0 : ∀ e, 0 ≤ Ising.inner (bsrc M) (bdst M) S (dirCoupling M t) e := fun e ↦ by
    unfold Ising.inner
    split_ifs
    exacts [ht e.2, le_rfl]
  have h1 : ∀ e, Ising.inner (bsrc M) (bdst M) S (dirCoupling M t) e ≤
      Ising.inner (bsrc M) (bdst M) S (dirCoupling M t') e := fun e ↦ by
    unfold Ising.inner
    split_ifs
    exacts [htt e.2, le_rfl]
  have h2 : ∀ e, Ising.inner (bsrc M) (bdst M) S (dirCoupling M t') e < 1 := fun e ↦ by
    unfold Ising.inner
    split_ifs
    exacts [ht1 e.2, zero_lt_one]
  refine mul_le_mul (htt e.2) (mean_mono h0 h1 h2 ((isPositive_spin _).mul (isPositive_spin _)))
    (mean_nonneg h0 (fun e ↦ (h1 e).trans (h2 e).le)
      ((isPositive_spin _).mul (isPositive_spin _))) ((ht _).trans (htt _))

/-- **Every spin is joined to the hyperplanes** with a probability that is bounded below, if the
finite criterion fails for all sets in the torus. -/
theorem le_joinedWith_box {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hno : ∀ S : Finset (Box M), Disjoint S (walls M) → ∀ x ∈ S,
      1 / 2 ≤ exitWeight M (fun i ↦ closedWeight (α i)) S x) {s : ℝ} (hs : 1 ≤ s) (x : Box M) :
    min (1 / 2) (1 / 2 * (s - 1) / (2 * s)) ≤
      joinedWith (bsrc M) (bdst M) (dirCoupling M α) (walls M) x s := by
  refine le_joinedWith (src := bsrc M) (dst := bdst M) (c := dirCoupling M α) (B := walls M)
    (fun e ↦ hα e.2) x (s₁ := 1) (s₂ := s) one_pos hs (p := 1 / 2) (by norm_num)
    fun s' hs' S hx hS ↦ ?_
  have hs0 : 0 ≤ s' := zero_le_one.trans hs'.1
  have hα' : ∀ i, 0 ≤ s' * α i := fun i ↦ mul_nonneg hs0 (hα i)
  have h1 := exitWeight_mono (t := fun i ↦ closedWeight (α i))
    (t' := fun i ↦ closedWeight (s' * α i)) (fun i ↦ closedWeight_nonneg (hα i))
    (fun i ↦ closedWeight_mono (hα i) (le_mul_of_one_le_left (hα i) hs'.1))
    (fun i ↦ closedWeight_lt_one (hα' i)) S x
  have h2 := (hno S hS x hx).trans h1
  rw [exitWeight_eq hα'] at h2
  exact h2

end Joined

/-! ### The free energy of the hyperplanes -/

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem card_coordinate_eq_zero (i : Option (Fin 2)) :
    (#{v : Box (sides L N) | v i = 0} : ℝ) = ∏ j ∈ univ.erase i, (sides L N j : ℝ) := by
  have h1 : (#{v : Box (sides L N) | v i = 0} : ℝ) = ∑ v : Box (sides L N),
      ∏ j, if j = i then (if v j = 0 then (1 : ℝ) else 0) else 1 := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun v _ ↦ ?_
    rw [prod_ite_eq' univ i fun j ↦ if v j = 0 then (1 : ℝ) else 0, ite_eq_left (mem_univ i)]
  rw [h1, sum_prod_box fun j z ↦ if j = i then (if z = 0 then (1 : ℝ) else 0) else 1,
    ← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true, sum_ite_eq', mem_univ, one_mul]
  refine prod_congr rfl fun j hj ↦ ?_
  simp only [ite_eq_right (mem_erase.1 hj).1, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one]

/-- **The free energy of the fixed spins on the hyperplanes** is at most `L² log 2 + 2 κ L N`, if
`(2 + α_none)/(1 + α_none) ≤ e^κ`. -/
theorem spinSum_walls_le {α : Option (Fin 2) → ℝ} (hα : ∀ i, 0 ≤ α i) {κ : ℝ} (hκ : 0 ≤ κ)
    (hακ : 2 / (1 + closedWeight (α none)) ≤ Real.exp κ) :
    spinSum (bsrc _) (bdst _) (dirCoupling (sides L N) α) ⊤ (fun _ ↦ 1) ≤
      Real.exp (L ^ 2 * Real.log 2 + 2 * κ * L * N) *
        spinSum (bsrc _) (bdst _) (dirCoupling (sides L N) α) (plus (walls (sides L N)))
          fun _ ↦ 1 := by
  classical
  set R : Finset (Box (sides L N)) := univ.filter fun v ↦ v none = 0 with hR
  set P : Finset (Box (sides L N)) := univ.filter fun v ↦ ∃ i : Fin 2, v (some i) = 0 with hP
  set F : Finset (Box (sides L N) × Option (Fin 2)) := P ×ˢ {none} with hF
  have hmain := spinSum_top_le (src := bsrc (sides L N)) (dst := bdst (sides L N))
    (t := dirCoupling (sides L N) fun i ↦ closedWeight (α i)) (a := dirCoupling (sides L N) α)
    (fun e ↦ closedWeight_nonneg (hα e.2)) (fun e ↦ closedWeight_lt_one (hα e.2))
    (fun e ↦ mul_one_sub_closedWeight (hα e.2)) (B := walls (sides L N)) (R := R) (F := F)
    fun σ hσR hσF b hb ↦ by
      by_cases h0 : b none = 0
      · exact hσR b (mem_filter.2 ⟨mem_univ _, h0⟩)
      obtain ⟨-, i, hi⟩ := mem_filter.1 hb
      rcases i with - | i
      · exact (h0 hi).elim
      -- along a column
      have h1 : ∀ j : ℕ, σ (later (b - Pi.single none (b none)) j) = 1 := fun j ↦ by
        induction j with
        | zero =>
          rw [later_zero]
          refine hσR _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [Pi.sub_apply, Pi.single_eq_same, sub_self]
        | succ j ih =>
          have h2 := hσF (later (b - Pi.single none (b none)) j, none)
            (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, i, ?_⟩, mem_singleton_self _⟩)
          · rw [later_succ]
            exact h2.symm.trans ih
          · change later (b - Pi.single none (b none)) j (some i) = 0
            rw [later, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne (Option.some_ne_none i),
              Pi.single_eq_of_ne (Option.some_ne_none i), sub_zero, add_zero, hi]
      have h2 := h1 (b none).val
      rwa [later, ZMod.natCast_zmod_val, sub_add_cancel] at h2
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hcR : (#R : ℝ) = L ^ 2 := by
      rw [hR, card_coordinate_eq_zero]
      have h1 : (univ : Finset (Option (Fin 2))).erase none = {some 0, some 1} := by decide
      rw [h1, prod_pair (by decide), sq]
      rfl
    have hcF : (#F : ℝ) ≤ 2 * L * N := by
      rw [hF, card_product, card_singleton, mul_one]
      have h1 : P ⊆ (univ.filter fun v : Box (sides L N) ↦ v (some 0) = 0) ∪
          univ.filter fun v : Box (sides L N) ↦ v (some 1) = 0 := fun v hv ↦ by
        obtain ⟨-, i, hi⟩ := mem_filter.1 hv
        fin_cases i
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hi⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hi⟩)
      have h2 : (#P : ℝ) ≤ #{v : Box (sides L N) | v (some 0) = 0} +
          #{v : Box (sides L N) | v (some 1) = 0} := by
        exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
      rw [card_coordinate_eq_zero, card_coordinate_eq_zero] at h2
      have h3 : (univ : Finset (Option (Fin 2))).erase (some 0) = {none, some 1} := by decide
      have h4 : (univ : Finset (Option (Fin 2))).erase (some 1) = {none, some 0} := by decide
      rw [h3, h4, prod_pair (by decide), prod_pair (by decide)] at h2
      change (#P : ℝ) ≤ (N : ℝ) * L + (N : ℝ) * L at h2
      linarith
    have h1 : (∏ f ∈ F, 2 / (1 + dirCoupling (sides L N) (fun i ↦ closedWeight (α i)) f)) ≤
        Real.exp (2 * κ * L * N) := by
      have h2 : ∀ f ∈ F, 2 / (1 + dirCoupling (sides L N) (fun i ↦ closedWeight (α i)) f) ≤
          Real.exp κ := fun f hf ↦ by
        have h3 : f.2 = none := mem_singleton.1 (mem_product.1 hf).2
        change 2 / (1 + closedWeight (α f.2)) ≤ _
        rw [h3]
        exact hακ
      refine (prod_le_prod₀ (fun f _ ↦ div_nonneg zero_le_two ?_) h2).trans ?_
      · have := closedWeight_nonneg (hα f.2)
        change 0 ≤ 1 + closedWeight (α f.2)
        linarith
      · rw [prod_const, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hcF hκ
        linarith
    have h2 : (2 : ℝ) ^ #R = Real.exp (L ^ 2 * Real.log 2) := by
      rw [← hcR, Real.exp_natCast_mul, Real.exp_log two_pos]
    rw [Real.exp_add, ← h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · exact (spinSum_one_pos fun e : Box (sides L N) × Option (Fin 2) ↦ hα e.2).le

/-! ### The effect of the hyperplanes at a fixed distance -/

/-- Steps in one direction. -/
theorem boxExcess_steps {α : Option (Fin 2) → ℝ} {D P : ℝ} (hD : 1 ≤ D)
    (hP : 0 ≤ P) (hstep : ∀ (μ : Fin 2) (δ : Box (sides L N)),
      boxExcess L N α (δ + Pi.single (some μ) 1) ≤ D * (boxExcess L N α δ + P)) (μ : Fin 2)
    {δ : Box (sides L N)} {n : ℕ} (hδ : boxExcess L N α δ ≤ n * D ^ n * P) (j : ℕ) :
    boxExcess L N α (δ + Pi.single (some μ) (j : ZMod (sides L N (some μ)))) ≤
      (n + j : ℕ) * D ^ (n + j) * P := by
  induction j with
  | zero => rwa [Nat.cast_zero, Pi.single_zero, add_zero, add_zero]
  | succ j ih =>
    have h1 : δ + Pi.single (some μ) ((j + 1 : ℕ) : ZMod (sides L N (some μ))) =
        δ + Pi.single (some μ) (j : ZMod (sides L N (some μ))) + Pi.single (some μ) 1 := by
      rw [add_assoc, ← Pi.single_add]
      push_cast
      rfl
    rw [h1]
    refine (hstep μ _).trans ?_
    have h2 : 1 ≤ D ^ (n + j) := one_le_pow₀ hD
    have h3 := mul_le_mul_of_nonneg_left (add_le_add ih (le_mul_of_one_le_left hP h2))
      (zero_le_one.trans hD)
    refine h3.trans (le_of_eq ?_)
    rw [← add_assoc, pow_succ]
    push_cast
    ring

/-- **A step in space**, with explicit constants. Here `k` is the inverse of the time step and
`r = b/k`. -/
theorem boxExcess_step_le {α : Option (Fin 2) → ℝ} (hα : ∀ i, 0 < α i) {a b B k P : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B) (hBk : 2 * (B + 1) ≤ k) (hkN : k ≤ N) (μ : Fin 2)
    (hlo : 2 * a / k ≤ α (some μ)) (hhi : α (some μ) ≤ B / k)
    (hq : (2 + α none) / α none ≤ Real.exp (4 * (b / k)))
    (hP : boxExcess L N α (Pi.single (some μ) 1) + 6 * k * boxExcess L N α (Pi.single none 1) ≤ P)
    (δ : Box (sides L N)) : boxExcess L N α (δ + Pi.single (some μ) 1) ≤
      max (Real.exp (16 * b + 1) / (a / ((B + 1) * (2 + B)))) 1 * (boxExcess L N α δ + P) := by
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ (hα i).le
  have hk : 0 < k := by linarith
  have hk1 : 1 ≤ k := by linarith
  set g : ℝ := a / ((B + 1) * (2 + B)) with hg
  have hg0 : 0 < g := by positivity
  set K : ℕ := ⌊k / (B + 1)⌋₊ with hK
  have hKle : (K : ℝ) ≤ k / (B + 1) := Nat.floor_le (by positivity)
  have hKm : (K : ℝ) ≤ k := hKle.trans (div_le_self hk.le (by linarith))
  have hKge : k / (2 * (B + 1)) ≤ K := by
    have h1 := Nat.lt_floor_add_one (k / (B + 1))
    have h2 : 1 ≤ k / (2 * (B + 1)) := by rwa [one_le_div (by positivity)]
    have h3 : k / (B + 1) = 2 * (k / (2 * (B + 1))) := by field_simp
    rw [← hK] at h1
    linarith
  have hKN : K ≤ N := by exact_mod_cast hKm.trans hkN
  set t := closedWeight (α (some μ)) with ht
  have ht0 : 0 ≤ t := closedWeight_nonneg (hα0 _)
  have ht1 : t ≤ B / k := (div_le_self (hα0 _) (by linarith [hα0 (some μ)])).trans hhi
  have ht2 : 2 * a / k / (2 + B) ≤ t := by
    refine div_le_div₀ (hα0 _) hlo (by linarith [hα0 (some μ)]) ?_
    have h4 : B / k ≤ B := div_le_self hB hk1
    linarith
  have hKt : K * t ≤ 1 := by
    refine (mul_le_mul hKle ht1 ht0 (by positivity)).trans ?_
    have h4 : k / (B + 1) * (B / k) = B / (B + 1) := by field_simp
    rw [h4, div_le_one (by positivity)]
    linarith
  have hKg : g ≤ K * t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul hKge ht2 (by positivity) (Nat.cast_nonneg K))
    rw [hg]
    field_simp
  have h4 := boxExcess_step (L := L) (N := N) hα μ hKN ht0 (mul_one_sub_closedWeight (hα0 _)) hKt
    (Real.one_le_exp (by positivity)) hq δ
  have hY0 : 0 ≤ boxExcess L N α δ := boxExcess_nonneg hα0 _
  have hY'0 : 0 ≤ boxExcess L N α (δ + Pi.single (some μ) 1) := boxExcess_nonneg hα0 _
  have hs0 : 0 ≤ boxExcess L N α (Pi.single (some μ) 1) := boxExcess_nonneg hα0 _
  have ht0' : 0 ≤ boxExcess L N α (Pi.single none 1) := boxExcess_nonneg hα0 _
  generalize boxExcess L N α (δ + Pi.single (some μ) 1) = Y' at *
  generalize boxExcess L N α δ = Y at *
  generalize boxExcess L N α (Pi.single (some μ) 1) = Es at *
  generalize boxExcess L N α (Pi.single none 1) = Et at *
  have h5 : (Real.exp (4 * (b / k)) ^ (2 * K)) ^ 2 * (1 + t) ^ K ≤ Real.exp (16 * b + 1) := by
    have h6 : (Real.exp (4 * (b / k)) ^ (2 * K)) ^ 2 = Real.exp (16 * (b / k * K)) := by
      rw [← pow_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h7 : b / k * K ≤ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      exact mul_le_mul_of_nonneg_left hKm hb.le
    have h8 : (1 + t) ^ K ≤ Real.exp 1 := by
      refine (pow_le_pow_left₀ (by linarith) (show 1 + t ≤ Real.exp t by
        linarith [Real.add_one_le_exp t]) K).trans ?_
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.2 hKt
    rw [h6, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h8 (by positivity) (Real.exp_pos _).le
  have h6 : Y + Es + 6 * K * Et ≤ Y + P := by
    have h7 : 6 * K * Et ≤ 6 * k * Et := mul_le_mul_of_nonneg_right (by linarith) ht0'
    linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have h7 : g * Y' ≤ Real.exp (16 * b + 1) * (Y + P) :=
    (mul_le_mul_of_nonneg_right hKg hY'0).trans (h4.trans
      (mul_le_mul h5 h6 (by positivity) (Real.exp_pos _).le))
  have h8 : Y' ≤ Real.exp (16 * b + 1) / g * (Y + P) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
    linarith
  exact h8.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hY0 hP0))

/-- **The effect on neighbours at some coupling** between two given ones. -/
theorem exists_boxExcess_neighbours {c₀ : Option (Fin 2) → ℝ} (hc₀ : ∀ i, 0 ≤ c₀ i)
    {a A k s₁ s₂ Λ : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hk : 1 ≤ k) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hΛ0 : 0 ≤ Λ) (hlo : ∀ μ : Fin 2, 2 * a / k ≤ c₀ (some μ))
    (hhi : ∀ μ : Fin 2, c₀ (some μ) ≤ A / k) (htime : 1 ≤ c₀ none)
    (hΛ : spinSum (bsrc _) (bdst _) (dirCoupling (sides L N) fun i ↦ s₁ * c₀ i) ⊤ (fun _ ↦ 1) ≤
      Real.exp Λ * spinSum (bsrc _) (bdst _) (dirCoupling (sides L N) fun i ↦ s₁ * c₀ i)
        (plus (walls (sides L N))) fun _ ↦ 1) :
    ∃ s ∈ Set.Ioo s₁ s₂, ∀ μ : Fin 2,
      boxExcess L N (fun i ↦ s * c₀ i) (Pi.single (some μ) 1) +
        6 * k * boxExcess L N (fun i ↦ s * c₀ i) (Pi.single none 1) ≤
          k * (Λ / (s₂ - s₁)) * ((1 + s₂ * A) / a + 12 * (1 + s₂)) := by
  obtain ⟨s, hsI, hsum⟩ := exists_sum_weighted_excess_le (src := bsrc (sides L N))
    (dst := bdst (sides L N)) (c := dirCoupling (sides L N) c₀) (fun e ↦ hc₀ e.2)
    (walls (sides L N)) hs₁ hs hΛ
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := hs₁.trans hsI.1
  have hs₂0 : 0 < s₂ := hs₁.trans hs
  have hα0 : ∀ i, 0 ≤ s * c₀ i := fun i ↦ mul_nonneg hs0.le (hc₀ i)
  set Q : ℝ := Λ / (s₂ - s₁) with hQ
  have hQ0 : 0 ≤ Q := div_nonneg hΛ0 (by linarith)
  have hbond : ∀ i, c₀ i / (2 * (1 + s * c₀ i)) *
      boxExcess L N (fun i ↦ s * c₀ i) (Pi.single i 1) ≤ Q := fun i ↦ by
    have h1 : ∑ e : Box (sides L N) × Option (Fin 2), dirCoupling (sides L N) c₀ e /
        (2 * (1 + s * dirCoupling (sides L N) c₀ e)) * Ising.excess (bsrc _) (bdst _)
          (fun e ↦ s * dirCoupling (sides L N) c₀ e) (plus (walls (sides L N))) ⊤
            (bondHom (bsrc _) (bdst _) e) =
        ∑ i, c₀ i / (2 * (1 + s * c₀ i)) *
          boxExcess L N (fun i ↦ s * c₀ i) (Pi.single i 1) := by
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [boxExcess, mul_sum]
      rfl
    rw [h1] at hsum
    refine (single_le_sum (f := fun i ↦ c₀ i / (2 * (1 + s * c₀ i)) *
      boxExcess L N (fun i ↦ s * c₀ i) (Pi.single i 1)) (fun i _ ↦
        mul_nonneg (div_nonneg (hc₀ i) ?_) (boxExcess_nonneg hα0 _)) (mem_univ i)).trans hsum
    linarith [hα0 i]
  refine ⟨s, hsI, fun μ ↦ ?_⟩
  have h1 := hbond (some μ)
  have h2 := hbond none
  have hEs := boxExcess_nonneg (L := L) (N := N) hα0 (Pi.single (some μ) 1)
  have hEt := boxExcess_nonneg (L := L) (N := N) hα0 (Pi.single none 1)
  generalize boxExcess L N (fun i ↦ s * c₀ i) (Pi.single (some μ) 1) = Es at *
  generalize boxExcess L N (fun i ↦ s * c₀ i) (Pi.single none 1) = Et at *
  have h3 := hlo μ
  have h4 := hhi μ
  have h5 := hα0 (some μ)
  have h6 := hα0 none
  have h7 := hc₀ (some μ)
  have h8 := hc₀ none
  generalize c₀ (some μ) = x at *
  generalize c₀ none = y at *
  have hBs : Es ≤ k * Q * ((1 + s₂ * A) / a) := by
    have e1 : s * x ≤ s₂ * A :=
      mul_le_mul hsI.2.le (h4.trans (div_le_self hA hk)) h7 hs₂0.le
    have e2 : a / (k * (1 + s₂ * A)) ≤ x / (2 * (1 + s * x)) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have e3 : 2 * a ≤ x * k := by rwa [div_le_iff₀ hk0] at h3
      nlinarith [mul_le_mul_of_nonneg_right e3 (by positivity : 0 ≤ 1 + s₂ * A)]
    have e3 := (mul_le_mul_of_nonneg_right e2 hEs).trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at e3
    have e4 : k * Q * ((1 + s₂ * A) / a) = Q * (k * (1 + s₂ * A)) / a := by ring
    rw [e4, le_div_iff₀ ha]
    linarith
  have hBt : Et ≤ 2 * (1 + s₂) * Q := by
    have e1 : 1 / (2 * (1 + s₂)) ≤ y / (2 * (1 + s * y)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hsI.2.le h8]
    have e2 := (mul_le_mul_of_nonneg_right e1 hEt).trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at e2
    linarith
  have hBt' := mul_le_mul_of_nonneg_left hBt (by linarith : 0 ≤ 6 * k)
  have e5 : k * Q * ((1 + s₂ * A) / a + 12 * (1 + s₂)) =
      k * Q * ((1 + s₂ * A) / a) + 6 * k * (2 * (1 + s₂) * Q) := by ring
  rw [e5]
  exact add_le_add hBs hBt'

/-- **From the hyperplanes to the torus**: the correlations at a distance `δ` are at least the
square of the probability to be joined to the hyperplanes, minus the mean effect of these. -/
theorem le_mean_box {α : Option (Fin 2) → ℝ} (hα0 : ∀ i, 0 ≤ α i) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hjoin : ∀ v, c₁ ≤ clusterMean (bsrc _) (bdst _) (dirCoupling (sides L N) α)
      (plus (walls (sides L N))) (at' v)) {δ : Box (sides L N)}
    (hY : boxExcess L N α δ ≤ L ^ 2 * N * (c₁ ^ 2 / 2)) (u : Box (sides L N)) :
    c₁ ^ 2 / 2 ≤ mean (bsrc _) (bdst _) (dirCoupling (sides L N) fun i ↦ closedWeight (α i))
      fun σ ↦ spin {u} σ * spin {u + δ} σ := by
  set f : Box (sides L N) → ℝ := fun u ↦ mean (bsrc _) (bdst _)
    (dirCoupling (sides L N) fun i ↦ closedWeight (α i))
      fun σ ↦ spin {u} σ * spin {u + δ} σ with hf
  have hfconst : ∀ v, f v = f u := fun v ↦ by
    have h1 := mean_box_add (M := sides L N) (fun i ↦ closedWeight (α i)) u (u + δ) (v - u)
    have h2 : u + (v - u) = v := by abel
    have h3 : u + δ + (v - u) = v + δ := by abel
    rw [h2, h3] at h1
    exact h1
  have hlow : ∀ v, c₁ ^ 2 - Ising.excess (bsrc _) (bdst _) (dirCoupling (sides L N) α)
      (plus (walls (sides L N))) ⊤ (at' v * at' (v + δ)) ≤ f v := fun v ↦ by
    have h1 := mean_pair_eq_clusterMean (src := bsrc (sides L N)) (dst := bdst (sides L N))
      (t := dirCoupling (sides L N) fun i ↦ closedWeight (α i)) (a := dirCoupling (sides L N) α)
      (fun e ↦ closedWeight_lt_one (hα0 e.2)) (fun e ↦ mul_one_sub_closedWeight (hα0 e.2))
      v (v + δ)
    have h2 := clusterMean_mul_le (src := bsrc (sides L N)) (dst := bdst (sides L N))
      (D := plus (walls (sides L N))) (a := dirCoupling (sides L N) α) (fun e ↦ hα0 e.2)
      (at' v) (at' (v + δ))
    have h3 := mul_le_mul (hjoin v) (hjoin (v + δ)) hc₁ (hc₁.trans (hjoin v))
    change _ ≤ mean _ _ _ _
    rw [h1, Ising.excess, sq]
    linarith
  have hcard : (Fintype.card (Box (sides L N)) : ℝ) = L ^ 2 * N := by
    have h1 : Fintype.card (Box (sides L N)) = N * L ^ 2 := by
      rw [Fintype.card_pi, Fintype.prod_option, Fin.prod_univ_two, sq]
      simp only [ZMod.card]
      rfl
    rw [h1]
    push_cast
    ring
  have hmean : L ^ 2 * N * c₁ ^ 2 - boxExcess L N α δ ≤ L ^ 2 * N * f u := by
    have h1 := sum_le_sum fun v (_ : v ∈ univ) ↦ hlow v
    rw [sum_sub_distrib, sum_congr rfl fun v _ ↦ hfconst v, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, hcard] at h1
    exact h1
  have hpos : (0 : ℝ) < L ^ 2 * N := by
    have h1 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have h2 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
    positivity
  change _ ≤ f u
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

/-- The size of the torus that is needed. -/
theorem mul_freeEnergy_le {H b c L₀ l T Λ r k : ℝ} (hH : 0 ≤ H) (hb : 0 < b) (hc : 0 < c)
    (hL₀ : 2 * H * (1 + 2 * b) / c ^ 2 ≤ L₀) (hl : L₀ ≤ l) (hl0 : 0 < l) (hT : L₀ ≤ T) (hT0 : 0 < T)
    (hk : 0 < k) (hr : r = b / k)
    (hΛ : Λ = l ^ 2 * Real.log 2 + 2 * r * l * (T * k)) :
    k * (H * Λ) ≤ l ^ 2 * (T * k) * (c ^ 2 / 2) := by
  have h2 : 2 * H * (1 + 2 * b) ≤ c ^ 2 * L₀ := by
    rw [div_le_iff₀ (by positivity)] at hL₀
    linarith
  have h5 : Λ = l ^ 2 * Real.log 2 + 2 * b * l * T := by
    rw [hΛ, hr]
    field_simp
  have h6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h60 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL₀0 : 0 ≤ L₀ := le_trans (by positivity) hL₀
  have h7 : L₀ * Λ ≤ l ^ 2 * T * (1 + 2 * b) := by
    have e1 : L₀ * (l ^ 2 * Real.log 2) ≤ T * (l ^ 2 * 1) :=
      mul_le_mul hT (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity) hT0.le
    have e2 : L₀ * (2 * b * l * T) ≤ l * (2 * b * l * T) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    rw [h5]
    linarith
  have h8 : H * Λ ≤ l ^ 2 * T * (c ^ 2 / 2) := by
    rcases hL₀0.eq_or_lt with h9 | h9
    · have h10 : H * (1 + 2 * b) ≤ 0 := by
        rw [← h9, mul_zero] at h2
        linarith
      have h12 : H = 0 := by
        by_contra h12
        have h13 : 0 < H := lt_of_le_of_ne hH (Ne.symm h12)
        linarith [mul_pos h13 (by linarith : (0 : ℝ) < 1 + 2 * b)]
      rw [h12, zero_mul]
      positivity
    · refine le_of_mul_le_mul_left ?_ h9
      have e1 := mul_le_mul_of_nonneg_left h7 hH
      have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ l ^ 2 * T / 2)
      calc _ = H * (L₀ * Λ) := by ring
        _ ≤ _ := e1
        _ = l ^ 2 * T / 2 * (2 * H * (1 + 2 * b)) := by ring
        _ ≤ _ := e2
        _ = _ := by ring
  calc _ ≤ k * (l ^ 2 * T * (c ^ 2 / 2)) := mul_le_mul_of_nonneg_left h8 hk.le
    _ = _ := by ring

/-- The couplings in time of one time step. -/
theorem stepOpen_none_bounds {a β r : ℝ} (hβ : β < 0) (m : ℕ) (hr : r = -(2 * β) / (m + 1))
    (hr1 : r ≤ 1 / 2) {s : ℝ} (hs : 1 ≤ s) : 1 ≤ stepOpen a β m none ∧
      2 / (1 + closedWeight (s * stepOpen a β m none)) ≤ Real.exp r ∧
        (2 + s * stepOpen a β m none) / (s * stepOpen a β m none) ≤ Real.exp (4 * r) := by
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by positivity)
  have h1 := tanh_pos hr0
  have h2 := tanh_le_self hr0.le
  have htime : stepOpen a β m none = 1 / Real.tanh r - 1 := by rw [stepOpen_none_eq hβ, hr]
  have h3 : closedWeight (stepOpen a β m none) = timeCoupling r := by
    rw [closedWeight_stepOpen hβ, hr]
    rfl
  have h4 : 2 ≤ 1 / Real.tanh r := by
    rw [le_div_iff₀ h1]
    linarith
  set c := stepOpen a β m none
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hsc : c ≤ s * c := le_mul_of_one_le_left hc0 hs
  refine ⟨hc1, ?_, ?_⟩
  · have h5 := closedWeight_mono hc0 hsc
    have h6 : 2 / (1 + timeCoupling r) = 1 + Real.tanh r := by
      rw [timeCoupling]
      field_simp
      ring
    have h7 := timeCoupling_nonneg hr0.le
    calc _ ≤ 2 / (1 + timeCoupling r) :=
          div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
      _ = 1 + Real.tanh r := h6
      _ ≤ _ := by linarith [Real.add_one_le_exp r]
  · have hpos : 0 < s * c := by linarith
    have h5 : (2 + s * c) / (s * c) = 1 + 2 / (s * c) := by field_simp; ring
    have h6 : 1 / (2 * Real.tanh r) ≤ s * c := by
      have h8 : 1 / (2 * Real.tanh r) = 1 / Real.tanh r / 2 := by rw [div_div, mul_comm]
      rw [h8]
      linarith
    have h7 : 2 / (s * c) ≤ 4 * Real.tanh r := by
      refine (div_le_div_of_nonneg_left zero_le_two (by positivity) h6).trans (le_of_eq ?_)
      field_simp
      norm_num
    rw [h5]
    linarith [Real.add_one_le_exp (4 * r)]

/-- The order on one torus, with explicit constants. -/
theorem le_mean_of_criterion_fails {a β s₁ s₂ : ℝ} (ha : 0 < a) (hβ : β < 0) (hs₁ : 1 < s₁)
    (hs : s₁ < s₂) {A c₁ D H G : ℝ} (hA : A = 2 * a * Real.exp (2 * a))
    (hc₁ : c₁ = min (1 / 2) (1 / 2 * (s₁ - 1) / (2 * s₂)))
    (hD : D = max (Real.exp (16 * -(2 * β) + 1) / (a / ((s₂ * A + 1) * (2 + s₂ * A)))) 1)
    (hG : G = (1 + s₂ * A) / a + 12 * (1 + s₂)) (n : ℕ)
    (hH : H = (2 * n : ℕ) * D ^ (2 * n) * G / (s₂ - s₁)) {M T m N : ℕ}
    [NeZero N] (hNr : (N : ℝ) = (T + 1) * (m + 1))
    (hM : 2 * H * (1 + 2 * -(2 * β)) / c₁ ^ 2 ≤ M) (hT : 2 * H * (1 + 2 * -(2 * β)) / c₁ ^ 2 ≤ T)
    (hm : 2 * (s₂ * A + 1) ≤ m + 1) (hmb : 2 * -(2 * β) ≤ m + 1)
    (hcrit : ∀ S : Finset (Box (sides (M + 1) N)), Disjoint S (walls _) →
      ∀ x ∈ S, 1 / 2 ≤ exitWeight _ (stepPlane a β m) S x) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (u : Box (sides (M + 1) N)) :
    ∃ s ∈ Set.Ioo s₁ s₂, c₁ ^ 2 / 2 ≤ mean (bsrc _) (bdst _) (dirCoupling _ fun i ↦
      closedWeight (s * stepOpen a β m i)) fun σ ↦ spin {u} σ * spin {u +
        (Pi.single (some 0) (i : ZMod (sides (M + 1) _ (some 0))) +
          Pi.single (some 1) (j : ZMod (sides (M + 1) _ (some 1))))} σ := by
  have hk : (0 : ℝ) < m + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hb0 : 0 < -(2 * β) := by linarith
  have hA0 : 0 < A := by rw [hA]; positivity
  have hs₂0 : 0 < s₂ := by linarith
  have hG0 : 0 < G := by rw [hG]; positivity
  have hD1 : 1 ≤ D := by rw [hD]; exact le_max_right _ _
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]
    exact lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hH0 : 0 ≤ H := by rw [hH]; exact div_nonneg (by positivity) (by linarith)
  set r : ℝ := -(2 * β) / (m + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ hk]
    linarith
  have hc₀0 : ∀ i, 0 ≤ stepOpen a β m i := stepOpen_nonneg ha.le hβ m
  obtain ⟨htime, hwall, -⟩ := stepOpen_none_bounds (a := a) hβ m hr hr1 hs₁.le
  have hcost := spinSum_walls_le (L := M + 1) (N := N) (α := fun i ↦ s₁ * stepOpen a β m i)
    (fun i ↦ mul_nonneg (by linarith) (hc₀0 i)) hr0.le hwall
  set Λ : ℝ := ((M + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 + 2 * r * (M + 1 : ℕ) * N with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := Real.log_pos one_lt_two
    positivity
  have hhi : ∀ μ : Fin 2, stepOpen a β m (some μ) ≤ A / (m + 1) := fun μ ↦ by
    rw [hA]
    exact openWeight_step_le ha.le m
  obtain ⟨s, hsI, hnb⟩ := exists_boxExcess_neighbours (L := M + 1) (N := N) hc₀0 ha hA0.le hk1
    (by linarith) hs hΛ0 (fun μ ↦ stepOpen_some_ge m μ) hhi htime hcost
  rw [← hG] at hnb
  refine ⟨s, hsI, ?_⟩
  have hs1 : 1 < s := hs₁.trans hsI.1
  have hs0 : 0 < s := by linarith
  set α : Option (Fin 2) → ℝ := fun i ↦ s * stepOpen a β m i with hα
  have hα0 : ∀ i, 0 ≤ α i := fun i ↦ mul_nonneg hs0.le (hc₀0 i)
  have hαpos : ∀ i, 0 < α i := by
    rintro (- | i)
    · exact mul_pos hs0 (stepOpen_none_pos hβ m)
    · exact mul_pos hs0 ((by positivity : 0 < 2 * a / ((m : ℝ) + 1)).trans_le
        (stepOpen_some_ge m i))
  set P : ℝ := (m + 1) * (Λ / (s₂ - s₁)) * G with hP
  have hP0 : 0 ≤ P := by
    have : 0 ≤ Λ / (s₂ - s₁) := div_nonneg hΛ0 (by linarith)
    positivity
  have hkN : (m : ℝ) + 1 ≤ N := by
    rw [hNr]
    exact le_mul_of_one_le_left hk.le (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])
  have hstep : ∀ (μ : Fin 2) (δ : Box (sides (M + 1) N)),
      boxExcess (M + 1) N α (δ + Pi.single (some μ) 1) ≤ D * (boxExcess (M + 1) N α δ + P) :=
    fun μ δ ↦ by
      rw [hD]
      refine boxExcess_step_le hαpos ha hb0 (by positivity) hm hkN μ ?_ ?_ ?_ (hnb μ) δ
      · exact (stepOpen_some_ge m μ).trans (le_mul_of_one_le_left (hc₀0 _) hs1.le)
      · rw [mul_div_assoc]
        exact mul_le_mul hsI.2.le (hhi μ) (hc₀0 _) hs₂0.le
      · exact (stepOpen_none_bounds (a := a) hβ m hr hr1 hs1.le).2.2
  refine le_mean_box hα0 hc₁0.le (fun v ↦ ?_) ?_ u
  · have h1 := le_joinedWith_box hc₀0 (fun S hS x hx ↦ (by
      have h1 : (fun i ↦ closedWeight (stepOpen a β m i)) = stepPlane a β m :=
        funext fun i ↦ closedWeight_stepOpen hβ m i
      rw [h1]
      exact hcrit S hS x hx)) hs1.le v
    refine le_trans ?_ h1
    rw [hc₁]
    refine min_le_min le_rfl (div_le_div₀ ?_ ?_ ?_ ?_) <;> linarith [hsI.1, hsI.2]
  · have hY : boxExcess (M + 1) N α (Pi.single (some 0) (i : ZMod (sides (M + 1) N (some 0))) +
        Pi.single (some 1) (j : ZMod (sides (M + 1) N (some 1)))) ≤
          (2 * n : ℕ) * D ^ (2 * n) * P := by
      have h1 := boxExcess_steps hD1 hP0 hstep 0 (δ := 0) (n := 0) (by
        rw [boxExcess_zero hα0]
        simp) i
      rw [zero_add, zero_add] at h1
      refine (boxExcess_steps hD1 hP0 hstep 1 h1 j).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (by omega))
        (pow_le_pow_right₀ hD1 (by omega)) (by positivity) (Nat.cast_nonneg _)) hP0
    refine hY.trans ?_
    have h1 : (2 * n : ℕ) * D ^ (2 * n) * P = (m + 1) * (H * Λ) := by
      rw [hP, hH]
      ring
    rw [h1, hNr]
    refine mul_freeEnergy_le (L₀ := 2 * H * (1 + 2 * -(2 * β)) / c₁ ^ 2) hH0 hb0 hc₁0 le_rfl
      (hM.trans ?_) (by positivity) (hT.trans ?_) (by positivity) hk hr (by rw [hΛ, hNr])
    · push_cast
      linarith
    · linarith

/-- **Order above the threshold of the finite criterion.** If the criterion fails at `(a, β)`, then
at `(ρ a, β/ρ)`, `ρ > 1`, the correlations of the dual spins at one time and at any fixed distance
are bounded below by one `c > 0`, for large `L` and `T` and all small time steps. -/
theorem exists_box_order {a β ρ : ℝ} (ha : 0 < a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hρ : 1 < ρ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ L₀ : ℕ, ∀ M T : ℕ, L₀ ≤ M → L₀ ≤ T →
      ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) [NeZero N], N = (T + 1) * (m + 1) → ∀ i j : ℕ, i ≤ n → j ≤ n →
        ∀ u : Box (sides (M + 1) N),
          c ≤ mean (bsrc _) (bdst _) (dirCoupling _ (stepPlane (ρ * a) (β / ρ) m)) fun σ ↦
            spin {u} σ * spin {u + (Pi.single (some 0) (i : ZMod (sides (M + 1) _ (some 0))) +
              Pi.single (some 1) (j : ZMod (sides (M + 1) _ (some 1))))} σ := by
  have hρ0 : 0 < ρ := by linarith
  set s₂ : ℝ := (1 + ρ) / 2 with hs₂
  set s₁ : ℝ := (1 + s₂) / 2 with hs₁
  have hs₂1 : 1 < s₂ := by rw [hs₂]; linarith
  have hs₂ρ : s₂ < ρ := by rw [hs₂]; linarith
  have hs₁1 : 1 < s₁ := by rw [hs₁]; linarith
  have hs₁₂ : s₁ < s₂ := by rw [hs₁]; linarith
  set c₁ : ℝ := min (1 / 2) (1 / 2 * (s₁ - 1) / (2 * s₂)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  refine ⟨c₁ ^ 2 / 2, by positivity, fun n ↦ ?_⟩
  set A : ℝ := 2 * a * Real.exp (2 * a) with hA
  set D : ℝ := max (Real.exp (16 * -(2 * β) + 1) / (a / ((s₂ * A + 1) * (2 + s₂ * A)))) 1 with hD
  set H : ℝ := (2 * n : ℕ) * D ^ (2 * n) * ((1 + s₂ * A) / a + 12 * (1 + s₂)) / (s₂ - s₁) with hH
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (2 * H * (1 + 2 * -(2 * β)) / c₁ ^ 2)
  refine ⟨L₀, fun M T hM hT ↦ ?_⟩
  have hcrit : ∀ᶠ m : ℕ in atTop, ∀ S : Finset (Box (sides (M + 1) ((T + 1) * (m + 1)))),
      Disjoint S (walls _) → ∀ x ∈ S, 1 / 2 ≤ exitWeight _ (stepPlane a β m) S x := by
    by_contra h
    refine hno ⟨M, T, (not_eventually.1 h).mono fun m hm ↦ ?_⟩
    push Not at hm
    obtain ⟨S, hS, x, hx, h1⟩ := hm
    exact ⟨S, hS, x, hx, h1.le⟩
  have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hcrit, eventually_mul_stepOpen_le ha.le hβ hs₂1.le hs₂ρ,
    hlim.eventually (eventually_ge_atTop (max (2 * (s₂ * A + 1)) (2 * -(2 * β))))]
    with m hcrit hcomp hm N hNe hN i j hi hj u
  subst hN
  obtain ⟨s, hsI, h1⟩ := le_mean_of_criterion_fails ha hβ hs₁1 hs₁₂ hA hc₁ hD rfl n hH
    (by push_cast; ring) (hL₀.trans (Nat.cast_le.2 hM)) (hL₀.trans (Nat.cast_le.2 hT))
    ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm) hcrit hi hj u
  refine h1.trans ?_
  have hβρ : β / ρ < 0 := div_neg_of_neg_of_pos hβ hρ0
  have hc₀0 := stepOpen_nonneg ha.le hβ m
  have hs0 : 0 ≤ s := by linarith [hsI.1]
  have hα0 : ∀ i, 0 ≤ s * stepOpen a β m i := fun i ↦ mul_nonneg hs0 (hc₀0 i)
  refine mean_mono (fun e ↦ closedWeight_nonneg (hα0 e.2)) (fun e ↦ ?_)
    (fun e ↦ stepPlane_lt_one hβρ m e.2) ((isPositive_spin _).mul (isPositive_spin _))
  change closedWeight (s * stepOpen a β m e.2) ≤ stepPlane (ρ * a) (β / ρ) m e.2
  rw [← closedWeight_stepOpen hβρ]
  exact closedWeight_mono (hα0 _) ((mul_le_mul_of_nonneg_right hsI.2.le (hc₀0 _)).trans
    (hcomp e.2))

end GroupElement

end LGT

end
