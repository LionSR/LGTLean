/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChargeTension
import LGTLean.Net.CutBoxes
import LGTLean.Net.FlatGradient
import LGTLean.Net.InnerCells

/-!
# Small clusters fit twists that are flat near them

Twists `c` of the bonds in space of the torus `(ℤ/M)^d`, and the random clusters in space and time.

* `LGT.SpaceTime.exists_local_gradient`: twists that are flat at the squares of a ball are a
  gradient in the ball, if it does not wrap around the torus.
* `LGT.SpaceTime.fitsTwist_of_small`: **let `ℓ p` be a number for every site `p` such that `c` is
  flat in the ball with the radius `ℓ p` around `p`. If no vertex over a site with `ℓ p > n₀` is
  joined to the distance `ℓ p`, and no bond in space begins at a site with `ℓ p ≤ n₀`, then the open
  bonds fit the twists.** For a cluster is in the ball of one of its vertices, or it has no bond in
  space.
* `LGT.SpaceTime.prod_mean_le_mean_prod`: positive association for several decreasing functions.
* `LGT.SpaceTime.exp_neg_le_mean_fitsTwist`: **so the probability that the open bonds fit the
  twists is at least `e^{-k W}` for `k` units of time**, if `W` is a bound for the sum over the
  sites of the costs of these conditions, which are all decreasing.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M T : ℕ} [NeZero M] [NeZero T] {K : Type*} [CommGroup K]

/-! ### Gradients in a ball -/

/-- The twists are flat at the squares at `q`. -/
def FlatAt (c : (Fin d → ZMod M) × Fin d → K) (q : Fin d → ZMod M) : Prop :=
  ∀ i j, c (q, i) * c (q + Pi.single i 1, j) = c (q, j) * c (q + Pi.single j 1, i)

/-- The nearest point of an interval. -/
def clampTo (r : ℕ) (a : ℤ) : ℤ := max (-r) (min a r)

theorem clampTo_add_one {r : ℕ} (a : ℤ) : clampTo r (a + 1) =
    if -(r : ℤ) ≤ a ∧ a < r then clampTo r a + 1 else clampTo r a := by
  unfold clampTo
  split_ifs <;> omega

/-- **Twists that are flat in a ball are a gradient there.** -/
theorem exists_local_gradient {c : (Fin d → ZMod M) × Fin d → K} {p : Fin d → ZMod M} {r : ℕ}
    (hr : 2 * r + 2 < M) (hflat : ∀ q, siteDist p q ≤ r → FlatAt c q) :
    ∃ H : (Fin d → ZMod M) → K, ∀ q k, siteDist p q ≤ r → siteDist p (q + Pi.single k 1) ≤ r →
      H q * c (q, k) = H (q + Pi.single k 1) := by
  classical
  -- the point of the ball for a point of the lattice
  let π : (Fin d → ℤ) → Fin d → ZMod M := fun z i ↦ p i + (clampTo r (z i) : ℤ)
  let A : (Fin d → ℤ) → Fin d → Prop := fun z k ↦ -(r : ℤ) ≤ z k ∧ z k < r
  let φ : (Fin d → ℤ) → Fin d → K := fun z k ↦ if A z k then c (π z, k) else 1
  have hπ : ∀ z k, π (z + Pi.single k 1) = if A z k then π z + Pi.single k 1 else π z :=
    fun z k ↦ by
      funext i
      by_cases hi : i = k
      · subst hi
        have h1 := clampTo_add_one (r := r) (z i)
        simp only [π, Pi.add_apply, Pi.single_eq_same, h1]
        by_cases hA : A z i
        · rw [ite_eq_left hA, ite_eq_left hA, Pi.add_apply, Pi.single_eq_same]
          push_cast
          ring
        · rw [ite_eq_right hA, ite_eq_right hA]
      · have h1 : (z + Pi.single k 1 : Fin d → ℤ) i = z i := by simp [hi]
        by_cases hA : A z k
        · rw [ite_eq_left hA]; simp [π, hi]
        · rw [ite_eq_right hA]; simp [π, hi]
  have hA : ∀ z k l, k ≠ l → (A (z + Pi.single k 1) l ↔ A z l) := fun z k l hkl ↦ by
    have h1 : (z + Pi.single k 1 : Fin d → ℤ) l = z l := by simp [hkl.symm]
    simp only [A, h1]
  have hdist : ∀ z, siteDist p (π z) ≤ r := fun z ↦ Finset.sup_le fun i _ ↦ by
    have h1 : p i - π z i = ((-(clampTo r (z i)) : ℤ) : ZMod M) := by
      simp only [π]; push_cast; ring
    rw [h1]
    refine (ZMod.natAbs_min_of_le_div_two M _ (-(clampTo r (z i))) (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)).trans ?_
    unfold clampTo
    omega
  have hφ : ∀ z i j, φ z i * φ (z + Pi.single i 1) j = φ z j * φ (z + Pi.single j 1) i := by
    intro z i j
    by_cases hij : i = j
    · rw [hij]
    simp only [φ, hA z i j hij, hA z j i (Ne.symm hij), hπ]
    by_cases h1 : A z i <;> by_cases h2 : A z j
    · simp only [h1, h2, ite_true]
      exact hflat _ (hdist z) i j
    · simp only [h1, h2, ite_true, ite_false, mul_one, one_mul]
    · simp only [h1, h2, ite_true, ite_false, mul_one, one_mul]
    · simp only [h1, h2, ite_false]
  obtain ⟨h, hh⟩ := FlatGradient.exists_gradient hφ
  refine ⟨fun q ↦ (h fun i ↦ (q i - p i).valMinAbs)⁻¹, fun q k hq hqk ↦ ?_⟩
  set z : Fin d → ℤ := fun i ↦ (q i - p i).valMinAbs with hz
  have hle : ∀ q, siteDist p q ≤ r → ∀ i, (q i - p i).valMinAbs.natAbs ≤ r := fun q hq i ↦ by
    rw [natAbs_valMinAbs_sub_comm]
    exact (le_sup (f := fun i ↦ (p i - q i).valMinAbs.natAbs) (mem_univ i)).trans hq
  have hstep : (fun i ↦ ((q + Pi.single k 1 : Fin d → ZMod M) i - p i).valMinAbs) =
      z + Pi.single k 1 := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same, hz]
      rw [← valMinAbs_add_one (n := r + 1) (by omega) (Nat.lt_succ_of_le (hle q hq i))]
      congr 1
      ring
    · simp [hz, hi]
  have hπz : π z = q := by
    funext i
    have h1 := hle q hq i
    have h2 : clampTo r (z i) = z i := by
      unfold clampTo
      simp only [hz]
      omega
    simp only [π, h2]
    rw [hz]
    simp only [ZMod.coe_valMinAbs]
    ring
  have hAz : A z k := by
    have h1 := hle q hq k
    have h2 := hle _ hqk k
    have h3 := congrFun hstep k
    simp only [Pi.add_apply, Pi.single_eq_same] at h2 h3
    rw [h3] at h2
    simp only [hz] at h2
    constructor <;> simp only [hz] <;> omega
  have h1 := hh z k
  simp only [φ, ite_eq_left hAz, hπz] at h1
  simp only [hstep]
  rw [h1, inv_mul_eq_div, div_div, mul_comm, ← div_div, div_self', one_div]

/-! ### Clusters -/

/-- **Spins cluster by cluster.** -/
theorem fitsTwist_of_local {c : (Fin d → ZMod M) × Fin d → K} {O : Finset (Bond d M T)}
    (h : ∀ v : Vertex d M T, ∃ g : Vertex d M T → K, ∀ e ∈ O, Reach ends O {v} e.1 →
      g e.1 * linkTwist c e = g (e.1 + step e.2)) : FitsTwist c O := by
  let R : Setoid (Vertex d M T) :=
    ⟨fun x y ↦ Reach ends O {x} y, fun x ↦ .start (mem_singleton_self x),
      fun h ↦ reach_symm h (.start (mem_singleton_self _)), fun {x y z} h h' ↦ by
        have h1 := reach_symm h (.start (mem_singleton_self y))
        exact reach_symm (reach_symm h' (.start (mem_singleton_self z))) h⟩
  let r : Vertex d M T → Vertex d M T := fun v ↦ (Quotient.mk R v).out
  have hr : ∀ v, Reach ends O {r v} v := fun v ↦ Quotient.mk_out (s := R) v
  have hr' : ∀ v w, Reach ends O {v} w → r v = r w := fun v w h ↦
    congrArg Quotient.out (Quotient.sound (s := R) h)
  choose g hg using h
  refine ⟨fun v ↦ g (r v) v, fun e he ↦ ?_⟩
  have h1 : r e.1 = r (e.1 + step e.2) := hr' _ _ (.step (.start (mem_singleton_self _)) he
    (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl)))
  dsimp only
  rw [← h1]
  exact hg _ e he (hr e.1)

/-- **Small clusters fit the twists.** See the module docstring. -/
theorem fitsTwist_of_small {c : (Fin d → ZMod M) × Fin d → K} {ℓ : (Fin d → ZMod M) → ℕ} {n₀ : ℕ}
    (hℓ : ∀ p, 2 * ℓ p + 2 < M) (hflat : ∀ p, n₀ < ℓ p → ∀ q, siteDist p q ≤ ℓ p → FlatAt c q)
    {τ : ℝ} {O : Finset (Bond d M T)}
    (hfar : ∀ v : Vertex d M T, n₀ < ℓ v.1 → ¬Reach ends O (far (dist τ) v (ℓ v.1)) v)
    (hnear : ∀ (v : Vertex d M T) i, ℓ v.1 ≤ n₀ → (v, some i) ∉ O) : FitsTwist c O := by
  refine fitsTwist_of_local fun v ↦ ?_
  by_cases h : ∃ w, Reach ends O {v} w ∧ n₀ < ℓ w.1
  · obtain ⟨w, hw, hwℓ⟩ := h
    obtain ⟨H, hH⟩ := exists_local_gradient (hℓ w.1) (hflat w.1 hwℓ)
    -- the cluster is in the ball
    have hball : ∀ u, Reach ends O {v} u → siteDist w.1 u.1 ≤ ℓ w.1 := fun u hu ↦ by
      have h1 : u ∉ far (dist τ) w (ℓ w.1) := fun h1 ↦ hfar w hwℓ (by
        have h2 : Reach ends O {u} v := reach_symm hu (.start (mem_singleton_self u))
        have h3 : Reach ends O {v} u := hu
        exact reach_symm (reach_symm hw (.start (mem_singleton_self w)))
          (reach_symm h3 (.start h1)))
      rw [mem_far, dist, len, not_le] at h1
      have h2 := (le_max_left _ _).trans_lt h1
      exact (Nat.cast_lt.1 h2).le
    refine ⟨fun u ↦ H u.1, fun e he hr ↦ ?_⟩
    have h2 : Reach ends O {v} (e.1 + step e.2) :=
      hr.step he (mem_ends.2 (.inl rfl)) (mem_ends.2 (.inr rfl))
    obtain ⟨u, - | i⟩ := e
    · simp [linkTwist, step]
    · exact hH u.1 i (hball _ hr) (hball _ h2)
  · push Not at h
    refine ⟨1, fun e he hr ↦ ?_⟩
    obtain ⟨u, - | i⟩ := e
    · simp [linkTwist]
    · exact (hnear u i (h u hr) he).elim

/-! ### Positive association -/

/-- **Positive association** for several decreasing functions. -/
theorem prod_mean_le_mean_prod {E ι : Type*} [Fintype E] [DecidableEq E] {μ : Finset E → ℝ}
    (H : IsMonotoneWeight μ) (hμ : ∀ O, 0 < μ O) (s : Finset ι) {f : ι → Finset E → ℝ}
    (hf : ∀ i ∈ s, Antitone (f i)) (h0 : ∀ i ∈ s, ∀ O, 0 ≤ f i O) :
    ∏ i ∈ s, mean μ (f i) ≤ mean μ fun O ↦ ∏ i ∈ s, f i O := by
  classical
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  induction s using Finset.induction_on with
  | empty => simp [mean, div_self hZ.ne']
  | insert i s hi ih =>
    have ih' := ih (fun j hj ↦ hf j (mem_insert_of_mem hj)) fun j hj ↦ h0 j (mem_insert_of_mem hj)
    simp only [prod_insert hi]
    have h1 : Monotone fun O ↦ -f i O := fun O O' h ↦ neg_le_neg (hf i (mem_insert_self _ _) h)
    have h2 : Monotone fun O ↦ -∏ j ∈ s, f j O := fun O O' h ↦ neg_le_neg
      (prod_le_prod₀ (fun j hj ↦ h0 j (mem_insert_of_mem hj) _)
        fun j hj ↦ hf j (mem_insert_of_mem hj) h)
    have h3 := cov_nonneg H h1 h2
    have hneg : ∀ g : Finset E → ℝ, mean μ (fun O ↦ -g O) = -mean μ g := fun g ↦ by
      simp only [mean, neg_mul, sum_neg_distrib, neg_div]
    rw [cov, hneg, hneg, neg_mul_neg, sub_nonneg] at h3
    simp only [neg_mul_neg] at h3
    refine le_trans (mul_le_mul_of_nonneg_left ih' ?_) h3
    exact div_nonneg (sum_nonneg fun O _ ↦ mul_nonneg (h0 i (mem_insert_self _ _) O) (hμ O).le)
      hZ.le

/-! ### The probability -/

/-- The complement of an event. -/
theorem mean_ite_not {E : Type*} [Fintype E] [DecidableEq E] {μ : Finset E → ℝ} (hμ : ∀ O, 0 < μ O)
    (P : Finset E → Prop) [DecidablePred P] :
    mean μ (fun O ↦ if P O then 0 else 1) = 1 - mean μ fun O ↦ if P O then 1 else 0 := by
  have hZ : 0 < ∑ O, μ O := sum_pos (fun O _ ↦ hμ O) univ_nonempty
  rw [mean, mean, eq_sub_iff_add_eq, ← add_div, ← sum_add_distrib, div_eq_one_iff_eq hZ.ne']
  exact sum_congr rfl fun O _ ↦ by split_ifs <;> ring

/-- A bond is closed with at least the probability one minus its odds. -/
theorem one_sub_le_mean_closed {E : Type*} [Fintype E] [DecidableEq E] {𝒢 : Type*} [CommGroup 𝒢]
    [Finite 𝒢] {Q : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ} (ha : ∀ e, 0 < a e) (e : E) :
    1 - a e ≤ mean (weight Q a D) fun O ↦ if e ∈ O then 0 else 1 := by
  rw [mean_ite_not (weight_pos ha) fun O ↦ e ∈ O]
  linarith [mean_mem_le (K := Q) (D := D) ha e]

variable [Fintype K] [DecidableEq K]

open scoped Classical in
/-- **The open bonds fit the twists** with at least an exponentially small probability. See the
module docstring. -/
theorem exp_neg_le_mean_fitsTwist {k r : ℕ} [NeZero k] [NeZero r] {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hr : 2 * α ≤ r) {c : (Fin d → ZMod M) × Fin d → K} {ℓ : (Fin d → ZMod M) → ℕ}
    {n₀ : ℕ} (hℓ : ∀ p, 2 * ℓ p + 2 < M)
    (hflat : ∀ p, n₀ < ℓ p → ∀ q, siteDist p q ≤ ℓ p → FlatAt c q) {w : (Fin d → ZMod M) → ℝ}
    (hnear : ∀ p, ℓ p ≤ n₀ → 2 * α * d ≤ w p)
    (hfar : ∀ p, n₀ < ℓ p → ∀ t : ZMod (k * r), Real.exp β * radiusProb K ends (dist (r : ℝ))
      (odds (Fintype.card K) α β r) (ℓ p - 1) (p, t) ≤ 1 - Real.exp (-w p)) {W : ℝ}
    (hW : ∑ p, w p ≤ W) :
    Real.exp (-(k * W)) ≤ mean (clusterWeight K ends
      (odds (d := d) (M := M) (T := k * r) (Fintype.card K) α β r) ∅)
        fun O ↦ if FitsTwist c O then 1 else 0 := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hr1 : 0 < r := NeZero.pos r
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr1
  have ha := odds_pos (d := d) (M := M) (T := k * r) hq hα hβ hr0
  set μ := clusterWeight K ends (odds (d := d) (M := M) (T := k * r) (Fintype.card K) α β r) ∅
    with hμdef
  have hμ : ∀ O, 0 < μ O := clusterWeight_pos ha ∅
  have hm : IsMonotoneWeight μ := isMonotoneWeight_weight _ _ ha
  -- the conditions near the charges
  let near : (Fin d → ZMod M) × ZMod k → ℕ × Fin d → Finset (Bond d M (k * r)) → ℝ := fun x j O ↦
    if ((x.1, slabTime r x.2 j.1), some j.2) ∈ O then 0 else 1
  -- the conditions far from them
  let long : (Fin d → ZMod M) × ZMod k → Finset (Bond d M (k * r)) → Prop := fun x O ↦
    ∃ i < r, Reach ends O (far (dist (r : ℝ)) ((x.1, ((x.2.val * r : ℕ) : ZMod (k * r)) + (i : ℕ)) :
      Vertex d M (k * r)) (ℓ x.1)) (x.1, ((x.2.val * r : ℕ) : ZMod (k * r)) + (i : ℕ))
  let f : (Fin d → ZMod M) × ZMod k → Finset (Bond d M (k * r)) → ℝ := fun x O ↦
    if ℓ x.1 ≤ n₀ then ∏ j ∈ range r ×ˢ univ, near x j O else if long x O then 0 else 1
  have hnear_anti : ∀ x j, Antitone (near x j) := fun x j O O' h ↦ by
    simp only [near]
    split_ifs with h1 h2 h2
    exacts [le_rfl, zero_le_one, (h1 (h h2)).elim, le_rfl]
  have hnear0 : ∀ x j O, 0 ≤ near x j O := fun x j O ↦ by
    simp only [near]; split_ifs <;> norm_num
  have hf0 : ∀ x O, 0 ≤ f x O := fun x O ↦ by
    simp only [f]
    split_ifs
    exacts [prod_nonneg fun j _ ↦ hnear0 x j O, le_rfl, zero_le_one]
  have hfa : ∀ x, Antitone (f x) := fun x O O' h ↦ by
    simp only [f]
    by_cases hx : ℓ x.1 ≤ n₀
    · simp only [hx, ite_true]
      exact prod_le_prod₀ (fun j _ ↦ hnear0 x j O') fun j _ ↦ hnear_anti x j h
    · simp only [hx, ite_false]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact zero_le_one
      · obtain ⟨i, hi, h2⟩ := h2
        exact (h1 ⟨i, hi, h2.mono h⟩).elim
      · exact le_rfl
  -- one condition
  have hone : ∀ x, Real.exp (-w x.1) ≤ mean μ (f x) := fun x ↦ by
    by_cases hx : ℓ x.1 ≤ n₀
    · have h1 : f x = fun O ↦ ∏ j ∈ range r ×ˢ univ, near x j O := funext fun O ↦ by
        simp only [f, hx, ite_true]
      rw [h1]
      refine le_trans ?_ (prod_mean_le_mean_prod hm hμ _ (fun j _ ↦ hnear_anti x j)
        fun j _ ↦ hnear0 x j)
      have h2 : ∀ j ∈ range r ×ˢ (univ : Finset (Fin d)),
          Real.exp (-(2 * α / r)) ≤ mean μ (near x j) := fun j _ ↦ by
        have h3 := one_sub_le_mean_closed (Q := fun e ↦ constOn K (ends e)) (D := constOn K ∅) ha
          ((x.1, slabTime r x.2 j.1), some j.2)
        have h4 : odds (Fintype.card K) α β r (((x.1, slabTime r x.2 j.1), some j.2) :
            Bond d M (k * r)) = α / r := by simp [odds]
        rw [h4] at h3
        refine le_trans ?_ h3
        -- `e^{-2x} ≤ 1 - x` for `x ≤ 1/2`
        set y := α / r with hy
        have hy0 : 0 ≤ y := by positivity
        have hy1 : y ≤ 1 / 2 := by
          rw [hy, div_le_iff₀ hr0]
          linarith
        rw [mul_div_assoc, ← hy, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
        refine le_trans ?_ (Real.add_one_le_exp (2 * y))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      refine le_trans ?_ (prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) h2)
      rw [prod_const, card_product, card_range, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      have h3 : ((r * d : ℕ) : ℝ) * -(2 * α / r) = -(2 * α * d) := by
        push_cast
        field_simp
      rw [h3]
      exact neg_le_neg (hnear _ hx)
    · have hx' : n₀ < ℓ x.1 := not_le.1 hx
      have h1 : mean μ (f x) = 1 - mean μ fun O ↦ if long x O then 1 else 0 := by
        rw [← mean_ite_not hμ]
        congr 1
        funext O
        simp only [f, hx, ite_false]
      have h2 := mean_column_le (K := K) (T := k * r) hα hβ hr1 x.1 ((x.2.val * r : ℕ) : ZMod _)
        (ℓ x.1 - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ x.1)] at h2
      have h3 := hfar x.1 hx' ((x.2.val * r : ℕ) : ZMod (k * r))
      have h4 : mean μ (fun O ↦ if long x O then 1 else 0) ≤ 1 - Real.exp (-w x.1) := by
        refine le_trans (le_of_eq ?_) (h2.trans h3)
        congr 1
      rw [h1]
      linarith
  -- all conditions
  have h1 := prod_mean_le_mean_prod hm hμ univ (fun x _ ↦ hfa x) fun x _ ↦ hf0 x
  have h2 : Real.exp (-(k * W)) ≤ ∏ x : (Fin d → ZMod M) × ZMod k, mean μ (f x) := by
    refine le_trans ?_ (prod_le_prod₀ (fun x _ ↦ (Real.exp_pos (-w x.1)).le) fun x _ ↦ hone x)
    rw [← Real.exp_sum, Fintype.sum_prod_type]
    refine Real.exp_le_exp.2 ?_
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_neg_distrib, mul_neg, ← mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg k))
  refine h2.trans (h1.trans (mean_mono hμ fun O ↦ ?_))
  by_cases hO : ∀ x, f x O ≠ 0
  · have hfit : FitsTwist c O := by
      refine fitsTwist_of_small (τ := r) hℓ hflat (fun v hv hv' ↦ ?_) fun v i hv hv' ↦ ?_
      · obtain ⟨n, j, hj, h⟩ := exists_slabTime v.2
        refine hO (v.1, n) ?_
        have h3 : long (v.1, n) O := ⟨j, hj, by
          have h4 : ((v.1, ((n.val * r : ℕ) : ZMod (k * r)) + (j : ℕ)) : Vertex d M (k * r)) =
              v := Prod.ext rfl (by rw [h, slabTime]; push_cast; ring)
          simp only
          rwa [h4]⟩
        simp only [f, not_le.2 hv, ite_false, h3, ite_true]
      · obtain ⟨n, j, hj, h⟩ := exists_slabTime v.2
        refine hO (v.1, n) ?_
        simp only [f, hv, ite_true]
        refine prod_eq_zero (i := (j, i)) (mem_product.2 ⟨mem_range.2 hj, mem_univ _⟩) ?_
        simp only [near]
        have h4 : ((v.1, slabTime r n j) : Vertex d M (k * r)) = v := Prod.ext rfl h.symm
        rw [h4, ite_eq_left hv']
    rw [ite_eq_left hfit]
    refine prod_le_one₀ (fun x _ ↦ hf0 x O) fun x _ ↦ ?_
    simp only [f]
    split_ifs
    · refine prod_le_one₀ (fun j _ ↦ hnear0 x j O) fun j _ ↦ ?_
      simp only [near]
      split_ifs <;> norm_num
    · exact zero_le_one
    · exact le_rfl
  · push Not at hO
    obtain ⟨x, hx⟩ := hO
    rw [prod_eq_zero (mem_univ x) hx]
    split_ifs <;> norm_num

end LGT.SpaceTime

end
