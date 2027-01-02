/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Examples.IsingSusceptibility

/-!
# Correlations in space or in time where the finite criterion fails

The quantum Ising model on `(ℤ/L)²` in its ground state. If the finite criterion fails at `(a, β)`,
`b = 2 |β|`, then for all `r < K ≤ L/2` and every integral time `J ≥ 1` one of the following holds
(`LGT.Ising.exists_side_or_long_time`).

* There is a point `y` with a coordinate `± r` such that the spins at `0` and `y` have at equal
  times a correlation of at least `e^{-2bJ}/(96 L² J (a + 1))`.
* There is a point `y` such that the spins at `0` and `y` have at the time distance `J` a
  correlation of at least `1/(8 L²)`.

*Proof.* The sum over the links that leave the box with the sides `2 r + 1` in space and `2 J` in
time is at least `1/2`. The links in space are at the points `y` of the first case, at a time
distance of at most `J`. Two spins at one site have a correlation of at least `e^{-2bt}` after the
time `t`, and the inequality of Griffiths moves the second point to equal times.

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix Filter LGT.FieldResponse
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l N : ℕ} [NeZero l] [NeZero N]

/-! ### The classical model -/

/-- The point `(p, z)` of space-time. -/
abbrev pt (l N : ℕ) (p : Fin 2 → ZMod l) (z : ZMod N) : Box (sides l N) := columnEquiv l N (p, z)

theorem pt_add (p q : Fin 2 → ZMod l) (z z' : ZMod N) :
    pt l N p z + pt l N q z' = pt l N (p + q) (z + z') := by
  funext i
  rcases i with - | μ <;> rfl

theorem timePair_comm (w y : ℝ) (u v : Box (sides l N)) :
    timePair l N w y u v = timePair l N w y v u := by
  rw [timePair, timePair]
  congr 1
  exact funext fun σ ↦ mul_comm _ _

theorem timePair_add (w y : ℝ) (p q d : Fin 2 → ZMod l) (z z' s : ZMod N) :
    timePair l N w y (pt l N (p + d) (z + s)) (pt l N (q + d) (z' + s)) =
      timePair l N w y (pt l N p z) (pt l N q z') := by
  rw [← pt_add, ← pt_add]
  exact mean_box_add _ _ _ _

variable {w y : ℝ}

theorem timePair_nonneg (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) (u v : Box (sides l N)) :
    0 ≤ timePair l N w y u v :=
  mean_nonneg (fun e ↦ (spaceTime_mem hw hw1 hy e.2).1) (fun e ↦ (spaceTime_mem hw hw1 hy e.2).2.le)
    ((isPositive_spin _).mul (isPositive_spin _))

theorem timePair_self (hw : 0 ≤ w) (hy : 0 ≤ y) (u : Box (sides l N)) :
    timePair l N w y u u = 1 := by
  have h1 : ∀ σ : Box (sides l N) → ℤˣ, spin {u} σ * spin {u} σ = 1 := fun σ ↦ by
    rcases spin_eq {u} σ with h | h <;> rw [h] <;> norm_num
  rw [timePair, mean, coupledMean]
  simp only [h1, one_mul]
  exact div_self (circleSum_pos hw hy).ne'

/-- Two spins at one site. -/
theorem pow_le_timePair (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) (p : Fin 2 → ZMod l) (z : ZMod N)
    (n : ℕ) : w ^ n ≤ timePair l N w y (pt l N p z) (pt l N p (z + n)) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, add_zero, timePair_self hw hy]
  | succ n ih =>
    have h1 := timePair_mul_le hw hw1 hy (pt l N p z) (pt l N p (z + n))
      (pt l N p (z + (n + 1 : ℕ)))
    have h2 : w ≤ timePair l N w y (pt l N p (z + n)) (pt l N p (z + (n + 1 : ℕ))) := by
      have h3 := le_mean_bond (src := bsrc (sides l N)) (dst := bdst (sides l N))
        (t := dirCoupling (sides l N) (spaceTime (Real.tanh y) w))
        (fun e ↦ (spaceTime_mem hw hw1 hy e.2).1) (fun e ↦ (spaceTime_mem hw hw1 hy e.2).2.le)
          (pt l N p (z + n), none)
      have h4 : bdst (sides l N) (pt l N p (z + n), none) = pt l N p (z + (n + 1 : ℕ)) := by
        rw [Nat.cast_succ, ← add_assoc]
        exact columnEquiv_add_time p _
      refine h3.trans (le_of_eq (congrArg _ (funext fun σ ↦ ?_)))
      rw [bond, ← spin_mul_spin, h4]
      rfl
    rw [pow_succ]
    exact (mul_le_mul ih h2 hw (timePair_nonneg hw hw1 hy _ _)).trans h1

/-- From different times to equal times. -/
theorem timePair_mul_pow_le (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) (p : Fin 2 → ZMod l)
    {n h : ℕ} (hn : n ≤ h) {z : ZMod N} (hz : z = n ∨ z + n = 0) :
    timePair l N w y (pt l N 0 0) (pt l N p z) * w ^ h ≤
      timePair l N w y (pt l N 0 0) (pt l N p 0) := by
  have h1 : w ^ h ≤ timePair l N w y (pt l N p z) (pt l N p 0) := by
    refine (pow_le_pow_of_le_one hw hw1.le hn).trans ?_
    rcases hz with rfl | hz
    · rw [timePair_comm]
      have h2 := pow_le_timePair (N := N) hw hw1 hy p 0 n
      rwa [zero_add] at h2
    · have h2 := pow_le_timePair hw hw1 hy p z n
      rwa [hz] at h2
  exact (mul_le_mul_of_nonneg_left h1 (timePair_nonneg hw hw1 hy _ _)).trans
    (timePair_mul_le hw hw1 hy _ _ _)

/-- The exit weight of a box, with the sum over the box. -/
theorem exitWeight_centredBox_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ}
    [∀ i, NeZero (M i)] {t : ι → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    {c r : ι → ℕ} (hr : ∀ i, r i < c i) (hM : ∀ i, 2 * c i ≤ M i) (x₀ : Box M) :
    exitWeight M t (centredBox M c r) x₀ ≤ ∑ v ∈ centredBox M c r, ∑ i,
      ((if (v i).val = c i + r i then 1 else 0) + if (v i).val + r i = c i then 1 else 0) * t i *
        mean (bsrc M) (bdst M) (dirCoupling M t) fun σ ↦ spin {x₀} σ * spin {v} σ := by
  classical
  set S := centredBox M c r with hS
  set G : Box M → ℝ := fun v ↦ mean (bsrc M) (bdst M) (dirCoupling M t)
    fun σ ↦ spin {x₀} σ * spin {v} σ with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v ↦ mean_nonneg (fun e ↦ ht0 e.2) (fun e ↦ (ht1 e.2).le)
    ((isPositive_spin _).mul (isPositive_spin _))
  have h1 : exitWeight M t S x₀ ≤ ∑ e ∈ leaving (bsrc M) (bdst M) S,
      (fun v i ↦ t i * G v) (inEnd (bsrc M) (bdst M) S e) e.2 := by
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (ht0 e.2)
    refine mean_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ht1 e.2)
      ((isPositive_spin _).mul (isPositive_spin _)) <;> unfold Ising.inner <;> split_ifs
    exacts [ht0 e.2, le_rfl, le_rfl, ht0 e.2]
  rw [sum_leaving_box S fun v i ↦ t i * G v] at h1
  have hterm : ∀ v i, 0 ≤ t i * G v := fun v i ↦ mul_nonneg (ht0 i) (hG0 v)
  refine h1.trans (sum_le_sum fun v hv ↦ sum_le_sum fun i _ ↦ ?_)
  obtain ⟨h2, h3⟩ := centredBox_step hr hM hv i
  rw [mul_assoc, add_mul]
  refine add_le_add ?_ ?_
  · by_cases h : v + Pi.single i 1 ∈ S
    · rw [ite_eq_left h]
      exact mul_nonneg (by split_ifs <;> norm_num) (hterm v i)
    · rw [ite_eq_right h, ite_eq_left (h2 h), one_mul]
  · by_cases h : v - Pi.single i 1 ∈ S
    · rw [ite_eq_left h]
      exact mul_nonneg (by split_ifs <;> norm_num) (hterm v i)
    · rw [ite_eq_right h, ite_eq_left (h3 h), one_mul]

theorem card_window_le (N c h : ℕ) [NeZero N] :
    ((univ.filter fun z : ZMod N ↦ z.val ≤ c + h ∧ c ≤ z.val + h).card : ℝ) ≤ 2 * h + 1 := by
  have h1 : (univ.filter fun z : ZMod N ↦ z.val ≤ c + h ∧ c ≤ z.val + h).card ≤
      (Finset.Icc (c - h) (c + h)).card :=
    card_le_card_of_injOn ZMod.val (fun z hz ↦ by
      have h2 := (mem_filter.1 (mem_coe.1 hz)).2
      exact mem_coe.2 (mem_Icc.2 ⟨by omega, h2.1⟩)) (ZMod.val_injective N).injOn
  rw [Nat.card_Icc] at h1
  have h3 : c + h + 1 - (c - h) ≤ 2 * h + 1 := by omega
  exact_mod_cast h1.trans h3

theorem card_time_le (N c : ℕ) [NeZero N] :
    ∑ z : ZMod N, (if z.val = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have h1 : (univ.filter fun z : ZMod N ↦ z.val = c).card ≤ 1 :=
    card_le_one.2 fun z hz z' hz' ↦ ZMod.val_injective N
      ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)
  exact_mod_cast h1

/-- **The exit weight of a box** if its correlations in space and in time are small. -/
theorem exitWeight_le_of_small (hw : 0 < w) (hw1 : w < 1) (hy : 0 ≤ y) {K r h c : ℕ} (hr : r < K)
    (hK : 2 * K ≤ l) (hh : h < c) (hc : 2 * c ≤ N) {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ)
    (hside : ∀ p : Fin 2 → ZMod l, (∃ μ, p μ = r ∨ p μ = -r) →
      timePair l N w y (pt l N 0 0) (pt l N p 0) ≤ α)
    (htop : ∀ p : Fin 2 → ZMod l, timePair l N w y (pt l N 0 0) (pt l N p h) ≤ τ) :
    exitWeight (sides l N) (spaceTime (Real.tanh y) w)
      (centredBox (sides l N) (sides K c) (sides r h)) (pt l N (fun _ ↦ K) c) ≤
        4 * l ^ 2 * (2 * h + 1) * Real.tanh y * (α / w ^ h) + 2 * l ^ 2 * τ := by
  classical
  set S := centredBox (sides l N) (sides K c) (sides r h) with hS
  set x₀ := pt l N (fun _ ↦ (K : ZMod l)) (c : ZMod N) with hx₀
  set G : Box (sides l N) → ℝ := timePair l N w y x₀ with hG
  have hty : 0 ≤ Real.tanh y := tanh_nonneg hy
  have hwh : 0 < w ^ h := pow_pos hw h
  have hβ : 0 ≤ α / w ^ h := div_nonneg hα hwh.le
  -- the correlations from the centre
  have hshift : ∀ (p : Fin 2 → ZMod l) (z : ZMod N), G (pt l N p z) =
      timePair l N w y (pt l N 0 0) (pt l N (p - fun _ ↦ (K : ZMod l)) (z - c)) := fun p z ↦ by
    have h1 := timePair_add (l := l) (N := N) w y 0 (p - fun _ ↦ (K : ZMod l))
      (fun _ ↦ (K : ZMod l)) 0 (z - c) c
    rw [zero_add, zero_add, sub_add_cancel, sub_add_cancel] at h1
    exact h1
  have hval : ∀ {n : ℕ} [NeZero n] (x : ZMod n), ((x.val : ℕ) : ZMod n) = x := fun x ↦
    ZMod.natCast_zmod_val x
  have hG0 : ∀ v, 0 ≤ G v := fun v ↦ timePair_nonneg hw.le hw1 hy _ _
  have hsideG : ∀ (p : Fin 2 → ZMod l) (z : ZMod N), z.val ≤ c + h ∧ c ≤ z.val + h → ∀ μ,
      ((p μ).val = K + r ∨ (p μ).val + r = K) → G (pt l N p z) ≤ α / w ^ h := by
    intro p z hz μ hμ
    rw [hshift, le_div_iff₀ hwh]
    refine le_trans ?_ (hside (p - fun _ ↦ (K : ZMod l)) ⟨μ, ?_⟩)
    · rcases le_total c z.val with h1 | h1
      · refine timePair_mul_pow_le hw.le hw1 hy _ (n := z.val - c) (by omega) (.inl ?_)
        rw [Nat.cast_sub h1, hval]
      · refine timePair_mul_pow_le hw.le hw1 hy _ (n := c - z.val) (by omega) (.inr ?_)
        rw [Nat.cast_sub h1, hval]
        ring
    · rw [Pi.sub_apply, ← hval (p μ)]
      rcases hμ with h1 | h1
      · left
        rw [h1]
        push_cast
        ring
      · right
        rw [← h1]
        push_cast
        ring
  have htopG : ∀ (p : Fin 2 → ZMod l) (z : ZMod N), (z.val = c + h ∨ z.val + h = c) →
      G (pt l N p z) ≤ τ := by
    intro p z hz
    rw [hshift]
    set q := p - fun _ ↦ (K : ZMod l) with hq
    rcases hz with h1 | h1
    · have h2 : z - c = (h : ZMod N) := by
        rw [← hval z, h1]
        push_cast
        ring
      rw [h2]
      exact htop q
    · have h2 : z - c = -(h : ZMod N) := by
        rw [← hval z, ← h1]
        push_cast
        ring
      have h3 := timePair_add (l := l) (N := N) w y q 0 (-q) (-(h : ZMod N)) 0 h
      rw [add_neg_cancel, neg_add_cancel, zero_add, zero_add] at h3
      rw [h2, timePair_comm, ← h3]
      exact htop (-q)
  -- the sum over the box
  have h1 := exitWeight_centredBox_le_sum (M := sides l N) (t := spaceTime (Real.tanh y) w)
    (fun i ↦ (spaceTime_mem hw.le hw1 hy i).1) (fun i ↦ (spaceTime_mem hw.le hw1 hy i).2)
    (c := sides K c) (r := sides r h) (fun i ↦ by rcases i with - | i; exacts [hh, hr])
    (fun i ↦ by rcases i with - | i; exacts [hc, hK]) x₀
  refine h1.trans ?_
  set W : ZMod N → ℝ := fun z ↦ if z.val ≤ c + h ∧ c ≤ z.val + h then 1 else 0 with hW
  set E : ZMod N → ℝ := fun z ↦ (if z.val = c + h then 1 else 0) +
    if z.val + h = c then 1 else 0 with hE
  have hE1 : ∀ z, z.val ≠ c + h → z.val + h ≠ c → E z = 0 := fun z h1 h2 ↦ by
    simp only [hE]
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  have h2 : ∀ v ∈ S, ∑ i, ((if (v i).val = sides K c i + sides r h i then 1 else 0) +
      if (v i).val + sides r h i = sides K c i then 1 else 0) *
        spaceTime (Real.tanh y) w i * mean (bsrc _) (bdst _) (dirCoupling (sides l N)
          (spaceTime (Real.tanh y) w)) (fun σ ↦ spin {x₀} σ * spin {v} σ) ≤
      E (v none) * τ + W (v none) * (4 * Real.tanh y * (α / w ^ h)) := by
    intro v hv
    have hin := (mem_filter.1 hv).2
    have hz : (v none).val ≤ c + h ∧ c ≤ (v none).val + h := hin none
    have hW1 : W (v none) = 1 := ite_eq_left hz
    have hv' : pt l N (fun μ ↦ v (some μ)) (v none) = v := (columnEquiv l N).apply_symm_apply v
    rw [Fintype.sum_option, hW1, one_mul]
    refine add_le_add ?_ ?_
    · change E (v none) * w * G v ≤ _
      by_cases h3 : (v none).val = c + h ∨ (v none).val + h = c
      · have h4 := htopG (fun μ ↦ v (some μ)) (v none) h3
        rw [hv'] at h4
        have h5 : 0 ≤ E (v none) := by
          simp only [hE]
          split_ifs <;> norm_num
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ h5
        calc w * G v ≤ 1 * G v := mul_le_mul_of_nonneg_right hw1.le (hG0 v)
          _ ≤ τ := by rw [one_mul]; exact h4
      · push Not at h3
        have h5 : E (v none) = 0 := hE1 _ h3.1 h3.2
        rw [h5]
        simp
    · have h3 : ∀ μ : Fin 2, ((if (v (some μ)).val = K + r then (1 : ℝ) else 0) +
          if (v (some μ)).val + r = K then 1 else 0) * Real.tanh y * G v ≤
            2 * Real.tanh y * (α / w ^ h) := fun μ ↦ by
        by_cases h3 : (v (some μ)).val = K + r ∨ (v (some μ)).val + r = K
        · have h4 := hsideG (fun μ ↦ v (some μ)) (v none) hz μ h3
          rw [hv'] at h4
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hty) h4 (hG0 v) (by positivity)
          split_ifs <;> norm_num
        · push Not at h3
          rw [ite_eq_right h3.1, ite_eq_right h3.2]
          simp only [add_zero, zero_mul]
          positivity
      refine (sum_le_sum fun μ _ ↦ h3 μ).trans (le_of_eq ?_)
      rw [Fin.sum_univ_two]
      ring
  refine (sum_le_sum h2).trans ?_
  have hE0 : ∀ z, 0 ≤ E z := fun z ↦ by simp only [hE]; split_ifs <;> norm_num
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by simp only [hW]; split_ifs <;> norm_num
  refine (sum_le_univ_sum_of_nonneg fun v ↦ add_nonneg (mul_nonneg (hE0 _) hτ)
    (mul_nonneg (hW0 _) (by positivity))).trans ?_
  have hcard : ∀ f : ZMod N → ℝ, ∑ v : Box (sides l N), f (v none) = l ^ 2 * ∑ z, f z := by
    intro f
    rw [← Equiv.sum_comp (columnEquiv l N), Fintype.sum_prod_type]
    change ∑ _p : Fin 2 → ZMod l, ∑ z, f z = _
    rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [hcard fun z ↦ E z * τ + W z * (4 * Real.tanh y * (α / w ^ h)), sum_add_distrib, ← sum_mul,
    ← sum_mul]
  have h3 : ∑ z, E z ≤ 2 := by
    simp only [hE]
    rw [sum_add_distrib]
    have h4 := card_time_le N (c + h)
    have h5 := card_time_le N (c - h)
    have h6 : ∀ z : ZMod N, (if z.val + h = c then (1 : ℝ) else 0) =
        if z.val = c - h then 1 else 0 := fun z ↦ by
      congr 1
      exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    simp only [h6]
    linarith
  have h4 : ∑ z, W z ≤ 2 * h + 1 := by
    simp only [hW]
    rw [sum_boole]
    exact card_window_le N c h
  have h5 := mul_le_mul_of_nonneg_right h3 hτ
  have h6 := mul_le_mul_of_nonneg_right h4
    (by positivity : 0 ≤ 4 * Real.tanh y * (α / w ^ h))
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) (sq_nonneg (l : ℝ))
  refine h7.trans (le_of_eq ?_)
  ring

/-! ### The paths and the classical model -/

/-- The spin at a vertex. -/
def oneSign (p : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) : ℝ := sgn (U p)

theorem pathTwo_eq_mean (n : ℕ) (w y : ℝ) (k : Fin (n + 1))
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (F : (Box (sides l (n + 1)) → ℤˣ) → ℝ)
    (hF : ∀ ω, F (pathSpins n ω) = Φ (fun p ↦ ω p 0) * Ψ fun p ↦ ω p k) :
    pathTwo l n w y k Φ Ψ = mean (bsrc (sides l (n + 1))) (bdst (sides l (n + 1)))
      (dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh y) w)) F := by
  rw [pathTwo, mean, coupledMean]
  congr 1
  · refine Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ ?_
    rw [hF, mul_comm]
    rfl
  · exact Fintype.sum_equiv (pathSpins n) _ _ fun ω ↦ rfl

theorem spin_pathSpins_pt (n : ℕ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) (p : Fin 2 → ZMod l)
    (z : ZMod (n + 1)) : spin {pt l (n + 1) p z} (pathSpins n ω) = sgn (ω p z) := by
  rw [spin, prod_singleton]
  rfl

theorem natCast_eq_mk {n k : ℕ} (hk : k < n + 1) :
    ((k : ℕ) : ZMod (n + 1)) = (⟨k, hk⟩ : Fin (n + 1)) :=
  Fin.ext (ZMod.val_natCast_of_lt hk)

theorem pathTwo_one (n : ℕ) (w y : ℝ) {k : ℕ} (hk : k < n + 1) (p q : Fin 2 → ZMod l) :
    pathTwo l n w y ⟨k, hk⟩ (oneSign p) (oneSign q) =
      timePair l (n + 1) w y (pt l (n + 1) p 0) (pt l (n + 1) q (k : ZMod (n + 1))) := by
  rw [timePair]
  refine pathTwo_eq_mean n w y _ _ _ _ fun ω ↦ ?_
  rw [spin_pathSpins_pt, spin_pathSpins_pt, natCast_eq_mk hk]
  rfl

/-- **Four spins** at two times, by the inequality of Griffiths. -/
theorem sq_pathTwo_le (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) {n k : ℕ} (hk : k < n + 1)
    (d p p' : Fin 2 → ZMod l) :
    pathTwo l n w y ⟨k, hk⟩ (oneSign 0) (oneSign d) ^ 2 ≤
      pathTwo l n w y ⟨k, hk⟩ (pairSign p p') (pairSign (d + p) (d + p')) := by
  have h1 : ∀ q : Fin 2 → ZMod l, pathTwo l n w y ⟨k, hk⟩ (oneSign 0) (oneSign d) =
      timePair l (n + 1) w y (pt l (n + 1) q 0) (pt l (n + 1) (d + q) (k : ZMod (n + 1))) :=
    fun q ↦ by
      have h2 := timePair_add (l := l) (N := n + 1) w y 0 d q 0 (k : ZMod (n + 1)) 0
      rw [zero_add, add_zero, add_zero] at h2
      rw [pathTwo_one, h2]
  have h2 : pathTwo l n w y ⟨k, hk⟩ (pairSign p p') (pairSign (d + p) (d + p')) =
      mean (bsrc (sides l (n + 1))) (bdst (sides l (n + 1)))
        (dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh y) w)) (fun σ ↦
          (spin {pt l (n + 1) p 0} σ * spin {pt l (n + 1) (d + p) (k : ZMod (n + 1))} σ) *
          (spin {pt l (n + 1) p' 0} σ * spin {pt l (n + 1) (d + p') (k : ZMod (n + 1))} σ)) := by
    refine pathTwo_eq_mean n w y _ _ _ _ fun ω ↦ ?_
    rw [spin_pathSpins_pt, spin_pathSpins_pt, spin_pathSpins_pt, spin_pathSpins_pt,
      natCast_eq_mk hk, pairSign, pairSign]
    change sgn (ω p 0) * sgn (ω (d + p) ⟨k, hk⟩) *
      (sgn (ω p' 0) * sgn (ω (d + p') ⟨k, hk⟩)) = _
    ring
  rw [sq, h2]
  nth_rw 1 [h1 p]
  rw [h1 p']
  set t := dirCoupling (sides l (n + 1)) (spaceTime (Real.tanh y) w) with ht
  have h3 := sum_mul_sum_le (src := bsrc (sides l (n + 1))) (dst := bdst (sides l (n + 1)))
    (t := t) (fun e ↦ (spaceTime_mem hw hw1 hy e.2).1)
      (fun e ↦ (spaceTime_mem hw hw1 hy e.2).2.le)
    ((isPositive_spin {pt l (n + 1) p 0}).mul
      (isPositive_spin {pt l (n + 1) (d + p) (k : ZMod (n + 1))}))
    ((isPositive_spin {pt l (n + 1) p' 0}).mul
      (isPositive_spin {pt l (n + 1) (d + p') (k : ZMod (n + 1))}))
  have hZ : 0 < ∑ σ, Ising.weight (bsrc (sides l (n + 1))) (bdst (sides l (n + 1))) t σ :=
    circleSum_pos hw hy
  change (∑ σ, _ * Ising.weight _ _ t σ) / (∑ σ, Ising.weight _ _ t σ) *
    ((∑ σ, _ * Ising.weight _ _ t σ) / ∑ σ, Ising.weight _ _ t σ) ≤
      (∑ σ, _ * Ising.weight _ _ t σ) / ∑ σ, Ising.weight _ _ t σ
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  refine (mul_le_mul_of_nonneg_right h3 hZ.le).trans (le_of_eq ?_)
  ring

/-! ### The ground state -/

/-- **Four spins at two times in the ground state.** -/
theorem sq_groundTwo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀) {J : ℕ} (hJ : 0 < J)
    (d p p' : Fin 2 → ZMod l) :
    groundTwo l a b i₀ J (oneSign 0) (oneSign d) ^ 2 ≤
      groundTwo l a b i₀ J (pairSign p p') (pairSign (d + p) (d + p')) := by
  refine le_of_tendsto_of_tendsto ((tendsto_thermalTwo hb hi₀ J _ _).pow 2)
    (tendsto_thermalTwo hb hi₀ J _ _) ?_
  filter_upwards [eventually_gt_atTop J] with T hT
  exact le_of_tendsto_of_tendsto' ((tendsto_pathTwo a b hJ hT _ _).pow 2)
    (tendsto_pathTwo a b hJ hT _ _) fun m ↦ sq_pathTwo_le (stepTime_pos b m).le
      (stepTime_lt_one hb m) (by positivity) _ d p p'

/-- **Correlations in space or in time** where the finite criterion fails. -/
theorem exists_side_or_long_time {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hno : ¬ HasFiniteCriterion a β) (l : ℕ) [NeZero l] {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues i₀)
    {K r J : ℕ} (hr : r < K) (hK : 2 * K ≤ l) (hJ : 0 < J) :
    (∃ p : Fin 2 → ZMod l, (∃ μ, p μ = r ∨ p μ = -r) ∧
      Real.exp (-(2 * -(2 * β) * J)) / (96 * l ^ 2 * J * (a + 1)) ≤
        groundPair l a (-(2 * β)) i₀ 0 p) ∨
    ∃ d : Fin 2 → ZMod l, 1 / (8 * l ^ 2) ≤
      groundTwo l a (-(2 * β)) i₀ J (oneSign 0) (oneSign d) := by
  by_contra! hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set α := Real.exp (-(2 * b * J)) / (96 * l ^ 2 * J * (a + 1)) with hα
  set τ : ℝ := 1 / (8 * l ^ 2) with hτ
  have hα0 : 0 < α := by positivity
  have hτ0 : 0 < τ := by positivity
  -- a long circle
  have hT1 : ∀ᶠ T : ℕ in atTop, ∀ p : Fin 2 → ZMod l, (∃ μ, p μ = r ∨ p μ = -r) →
      thermalPair l a b T 0 p < α := eventually_all.2 fun p ↦ by
    by_cases h : ∃ μ, p μ = r ∨ p μ = -r
    · filter_upwards [(tendsto_thermalPair hb hi₀ 0 p).eventually_lt_const (hcon1 p h)]
        with T hT _ using hT
    · exact .of_forall fun T h' ↦ (h h').elim
  have hT2 : ∀ᶠ T : ℕ in atTop, ∀ d : Fin 2 → ZMod l,
      thermalTwo l a b T J (oneSign 0) (oneSign d) < τ := eventually_all.2 fun d ↦
    (tendsto_thermalTwo hb hi₀ J _ _).eventually_lt_const (hcon2 d)
  obtain ⟨T, hT1, hT2, hT⟩ := (hT1.and (hT2.and (eventually_ge_atTop (2 * (J + 1))))).exists
  have hT0 : 0 < T := by omega
  have hJT : J < T := by omega
  -- small steps
  have hm1 : ∀ᶠ m : ℕ in atTop, ∀ p : Fin 2 → ZMod l, (∃ μ, p μ = r ∨ p μ = -r) →
      timePair l (T * (m + 1) - 1 + 1) (stepTime b m) (a / (m + 1))
        (columnEquiv l _ (0, 0)) (columnEquiv l _ (p, 0)) < α := eventually_all.2 fun p ↦ by
    by_cases h : ∃ μ, p μ = r ∨ p μ = -r
    · filter_upwards [(tendsto_timePair a b hT0 0 p).eventually_lt_const (hT1 p h)]
        with m hm _ using hm
    · exact .of_forall fun m h' ↦ (h h').elim
  have hm2 : ∀ᶠ m : ℕ in atTop, ∀ d : Fin 2 → ZMod l, ∀ hk : J * (m + 1) < T * (m + 1) - 1 + 1,
      pathTwo l (T * (m + 1) - 1) (stepTime b m) (a / (m + 1)) ⟨J * (m + 1), hk⟩ (oneSign 0)
        (oneSign d) < τ := eventually_all.2 fun d ↦ by
    filter_upwards [(tendsto_pathTwo a b hJ hJT (oneSign 0) (oneSign d)).eventually_lt_const
      (hT2 d)] with m hm _ using hm
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT0.ne'
  have hm3 : ∀ᶠ m : ℕ in atTop, ¬ ∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))),
      Disjoint S (walls _) ∧ ∃ x₀ ∈ S, exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2 :=
    not_frequently.1 fun h2 ↦ hno ⟨M, R, h2⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := (hm1.and (hm2.and hm3)).exists
  have hNe := time_eq hT0 m
  have key : ∀ (N : ℕ) [NeZero N], N = (R + 1) * (m + 1) →
      (∀ p : Fin 2 → ZMod (M + 1), (∃ μ, p μ = r ∨ p μ = -r) →
        timePair (M + 1) N (stepTime b m) (a / (m + 1)) (pt (M + 1) N 0 0) (pt (M + 1) N p 0) ≤ α) →
      (∀ p : Fin 2 → ZMod (M + 1), timePair (M + 1) N (stepTime b m) (a / (m + 1))
        (pt (M + 1) N 0 0) (pt (M + 1) N p ((J * (m + 1) : ℕ) : ZMod N)) ≤ τ) → False := by
    intro N _ hN hside htop
    subst hN
    have hcN : 2 * ((J + 1) * (m + 1)) ≤ (R + 1) * (m + 1) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hT
    have hhc : J * (m + 1) < (J + 1) * (m + 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J) (by omega)
    have hmp : (0 : ℝ) < m + 1 := by positivity
    have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
    have h1 := exitWeight_le_of_small (stepTime_pos b m) (stepTime_lt_one hb m) hy hr hK hhc hcN
      hα0.le hτ0.le hside htop
    have hpow : stepTime b m ^ (J * (m + 1)) = Real.exp (-(2 * b * J)) := by
      rw [stepTime, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      field_simp
    have h2 : 4 * ((M + 1 : ℕ) : ℝ) ^ 2 * (2 * (J * (m + 1) : ℕ) + 1) *
        Real.tanh (a / (m + 1)) * (α / stepTime b m ^ (J * (m + 1))) ≤ 1 / 8 := by
      have h3 : α / stepTime b m ^ (J * (m + 1)) =
          1 / (96 * ((M + 1 : ℕ) : ℝ) ^ 2 * J * (a + 1)) := by
        rw [hpow, hα, div_right_comm, div_self (Real.exp_pos _).ne']
      have h4 : (2 * ((J * (m + 1) : ℕ) : ℝ) + 1) * Real.tanh (a / (m + 1)) ≤ 3 * J * (a + 1) := by
        have h5 := mul_le_mul_of_nonneg_left (tanh_le_self hy)
          (by positivity : 0 ≤ 2 * ((J * (m + 1) : ℕ) : ℝ) + 1)
        refine h5.trans ?_
        rw [mul_div_assoc', div_le_iff₀ hmp]
        push_cast
        have h6 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h7 : 1 ≤ (J : ℝ) * (m + 1) := by nlinarith
        have h8 := mul_le_mul_of_nonneg_right (by linarith : 2 * ((J : ℝ) * (m + 1)) + 1 ≤
          3 * (J * (m + 1))) ha
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ J) hmp.le]
      rw [h3]
      calc _ = (2 * ((J * (m + 1) : ℕ) : ℝ) + 1) * Real.tanh (a / (m + 1)) *
            (1 / (24 * J * (a + 1))) := by
              have : a + 1 ≠ 0 := by positivity
              field_simp
              ring
        _ ≤ 3 * J * (a + 1) * (1 / (24 * J * (a + 1))) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 / 8 := by
              have : a + 1 ≠ 0 := by positivity
              field_simp
              norm_num
    have h3 : 2 * ((M + 1 : ℕ) : ℝ) ^ 2 * τ = 1 / 4 := by
      rw [hτ]
      field_simp
      norm_num
    refine hm3 ⟨centredBox _ (sides K ((J + 1) * (m + 1))) (sides r (J * (m + 1))),
      disjoint_left.2 fun v hv hv' ↦ ?_, pt _ _ (fun _ ↦ K) (((J + 1) * (m + 1) : ℕ) : ZMod _),
        mem_filter.2 ⟨mem_univ _, fun i ↦ ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := (mem_filter.1 hv').2
      have h4 := ((mem_filter.1 hv).2 i).2
      rw [hi, ZMod.val_zero] at h4
      rcases i with - | i
      · change (J + 1) * (m + 1) ≤ 0 + J * (m + 1) at h4
        omega
      · change K ≤ 0 + r at h4
        omega
    · rcases i with - | i
      · have h4 : (((J + 1) * (m + 1) : ℕ) : ZMod ((R + 1) * (m + 1))).val = (J + 1) * (m + 1) :=
          ZMod.val_natCast_of_lt (by omega)
        change (((J + 1) * (m + 1) : ℕ) : ZMod ((R + 1) * (m + 1))).val ≤ _ + J * (m + 1) ∧
          (J + 1) * (m + 1) ≤ (((J + 1) * (m + 1) : ℕ) : ZMod ((R + 1) * (m + 1))).val + _
        rw [h4]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · have h4 : ((K : ℕ) : ZMod (M + 1)).val = K := ZMod.val_natCast_of_lt (by omega)
        change ((K : ℕ) : ZMod (M + 1)).val ≤ K + r ∧ K ≤ ((K : ℕ) : ZMod (M + 1)).val + r
        rw [h4]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · rw [stepPlane_eq, ← hbdef]
      refine h1.trans ?_
      linarith
  refine key ((R + 1) * (m + 1) - 1 + 1) hNe (fun p hp ↦ (hm1 p hp).le) fun p ↦ ?_
  have hk : J * (m + 1) < (R + 1) * (m + 1) - 1 + 1 := by
    rw [hNe]
    exact Nat.mul_lt_mul_of_pos_right hJT (by omega)
  have h1 := (hm2 p hk).le
  rwa [pathTwo_one] at h1

end LGT.Ising

end
