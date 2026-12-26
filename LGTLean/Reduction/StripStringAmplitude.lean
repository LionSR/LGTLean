/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ArcWeight
import LGTLean.Reduction.MatchingSum
import LGTLean.Reduction.StripStringBreaking

/-!
# A bound of the amplitudes in a string of fermions with any number of colours

The chains of Young diagrams between two static charges are grouped by the numbers of quarks at the
sites, up to `N` at each site. The bound of the norm of the amplitudes with given numbers is, as for
one colour, a sum over perfect matchings of the quarks at the even and at the odd positions
(`LGT.StripString.amplitude`); several quarks at one site are counted as different.

* `LGT.StripString.energy_ge_matching`: the energy of a chain is at least the sum over the pairs of
  any matching of `L - a₀ d`, `d` the distance, `a₀` the energy of the flux of one box. The diagram
  of a link can only be trivial if the quarks to its left do not balance.
* `LGT.StripString.inflow_le`: the hops need a part of this energy.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace StripString

open StripPaths ArcWeight

noncomputable section

variable {N m : ℕ} {q : ℕ → ℕ}

/-! ### Numbers of quarks -/

/-- The quarks at the positions `2 i`, with a label for each. -/
def evens (m : ℕ) (q : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (m + 1)).sigma fun i ↦ range (q (2 * i))

/-- The quarks at the positions `2 j + 1`, with a label for each. -/
def odds (m : ℕ) (q : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (m + 1)).sigma fun j ↦ range (q (2 * j + 1))

theorem mem_evens {x : Σ _ : ℕ, ℕ} : x ∈ evens m q ↔ x.1 < m + 1 ∧ x.2 < q (2 * x.1) := by
  rw [evens, mem_sigma, mem_range, mem_range]

theorem mem_odds {x : Σ _ : ℕ, ℕ} : x ∈ odds m q ↔ x.1 < m + 1 ∧ x.2 < q (2 * x.1 + 1) := by
  rw [odds, mem_sigma, mem_range, mem_range]

/-- One quark more at both ends of the link `e`. -/
def bump (e : ℕ) (q : ℕ → ℕ) (p : ℕ) : ℕ := q p + if p = e ∨ p = e + 1 then 1 else 0

/-- One quark less at both ends of the link `e`. -/
def drop (e : ℕ) (q : ℕ → ℕ) (p : ℕ) : ℕ := q p - if p = e ∨ p = e + 1 then 1 else 0

theorem bump_drop {e : ℕ} (h : 1 ≤ q e) (h' : 1 ≤ q (e + 1)) : bump e (drop e q) = q := by
  funext p
  rw [bump, drop]
  split_ifs with hp
  · rcases hp with rfl | rfl <;> omega
  · rfl

theorem evens_bump {e : ℕ} (he : e < 2 * m + 1) :
    evens m (bump e q) = insert ⟨(e + 1) / 2, q (2 * ((e + 1) / 2))⟩ (evens m q) := by
  ext ⟨i, c⟩
  rw [mem_insert, mem_evens, mem_evens, bump]
  simp only [Sigma.mk.injEq, heq_eq_eq]
  by_cases hi : i = (e + 1) / 2
  · subst hi
    rw [ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right (by omega)]
    omega

theorem odds_bump {e : ℕ} (he : e < 2 * m + 1) :
    odds m (bump e q) = insert ⟨e / 2, q (2 * (e / 2) + 1)⟩ (odds m q) := by
  ext ⟨i, c⟩
  rw [mem_insert, mem_odds, mem_odds, bump]
  simp only [Sigma.mk.injEq, heq_eq_eq]
  by_cases hi : i = e / 2
  · subst hi
    rw [ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right (by omega)]
    omega

theorem card_evens_add : #(evens m q) + #(odds m q) = ∑ p ∈ range (2 * m + 2), q p := by
  rw [evens, odds, card_sigma, card_sigma, show 2 * m + 2 = 2 * (m + 1) by ring,
    sum_range_two_mul]
  simp only [card_range]

/-! ### The bound -/

/-- **The bound of the amplitudes** with the numbers `q`: the sum over the matchings. -/
def amplitude (m : ℕ) (L a θ : ℝ) (q : ℕ → ℕ) : ℝ :=
  matchingSum (fun x y : Σ _ : ℕ, ℕ ↦ pairWeight m L a θ x.1 y.1) (evens m q) (odds m q)

variable {L a θ : ℝ}

/-- The sums over the hops into the numbers `q`. -/
def inflow (m : ℕ) (L a θ : ℝ) (q : ℕ → ℕ) : ℝ := ∑ e ∈ range (2 * m + 1),
  (amplitude m L a θ (bump e q) +
    if 1 ≤ q e ∧ 1 ≤ q (e + 1) then amplitude m L a θ (drop e q) else 0)

/-- The part of the energy of a matching that the hops need. -/
def demand (m : ℕ) (L a : ℝ) (π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)) : ℝ :=
  a / 25 + ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) + a / 25)

theorem amplitude_nonneg (h : IsNear m L a θ) (q : ℕ → ℕ) : 0 ≤ amplitude m L a θ q :=
  matchingSum_nonneg fun _ _ ↦ (h.pairWeight_pos _ _).le

/-- **The hops need a part of the energy of the pairs.** -/
theorem inflow_le (h : IsNear m L a θ) (q : ℕ → ℕ) :
    θ * inflow m L a θ q ≤ ∑ π ∈ matchings (evens m q) (odds m q),
      (∏ p ∈ π, pairWeight m L a θ p.1.1 p.2.1) * demand m L a π := by
  set E := evens m q with hE
  set O := odds m q with hO
  set U : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun x y ↦ pairWeight m L a θ x.1 y.1 with hU
  set P : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun x y ↦ matchingSum U (E.erase x) (O.erase y)
    with hP
  have hU0 : ∀ x y, 0 ≤ U x y := fun x y ↦ (h.pairWeight_pos _ _).le
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y ↦ matchingSum_nonneg hU0
  have hf0 : 0 ≤ amplitude m L a θ q := amplitude_nonneg h q
  let lo : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℕ := fun x y ↦ min (2 * x.1) (2 * y.1 + 1)
  let hi : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℕ := fun x y ↦ max (2 * x.1) (2 * y.1 + 1)
  -- one hop
  have h1 : ∀ e ∈ range (2 * m + 1), (amplitude m L a θ (bump e q) +
      if 1 ≤ q e ∧ 1 ≤ q (e + 1) then amplitude m L a θ (drop e q) else 0) ≤
        weight m L a θ 0 * amplitude m L a θ q + ∑ x ∈ E, ∑ y ∈ O, P x y *
          ((if hi x y = lo x y + 1 ∧ e = lo x y then 1 else 0) +
            shift m L a θ (lo x y) (hi x y) e) := fun e he ↦ by
    have he := mem_range.1 he
    have h2 : amplitude m L a θ (bump e q) = weight m L a θ 0 * amplitude m L a θ q +
        ∑ x ∈ E, ∑ y ∈ O, P x y * shift m L a θ (lo x y) (hi x y) e := by
      rw [amplitude, evens_bump he, odds_bump he, matchingSum_insert
        (fun g ↦ lt_irrefl _ (mem_evens.1 g).2) fun g ↦ lt_irrefl _ (mem_odds.1 g).2]
      congr 1
      · rw [pairWeight_link, amplitude]
      · exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
          simp only [hP]
          rw [pairWeight_mul_pairWeight]
    have hterm : ∀ x y, 0 ≤ P x y * (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) :=
      fun x y ↦ mul_nonneg (hP0 x y) (by split_ifs <;> norm_num)
    have h3 : (if 1 ≤ q e ∧ 1 ≤ q (e + 1) then amplitude m L a θ (drop e q) else 0) ≤
        ∑ x ∈ E, ∑ y ∈ O, P x y * (if hi x y = lo x y + 1 ∧ e = lo x y then 1 else 0) := by
      split_ifs with h4
      · have h5 := bump_drop h4.1 h4.2
        set x₀ : Σ _ : ℕ, ℕ := ⟨(e + 1) / 2, drop e q (2 * ((e + 1) / 2))⟩ with hx₀
        set y₀ : Σ _ : ℕ, ℕ := ⟨e / 2, drop e q (2 * (e / 2) + 1)⟩ with hy₀
        have h6 : E = insert x₀ (evens m (drop e q)) := by rw [hE, ← evens_bump he, h5]
        have h7 : O = insert y₀ (odds m (drop e q)) := by rw [hO, ← odds_bump he, h5]
        have h8 : P x₀ y₀ = amplitude m L a θ (drop e q) := by
          simp only [hP]
          rw [h6, h7, erase_insert fun g ↦ lt_irrefl _ (mem_evens.1 g).2,
            erase_insert fun g ↦ lt_irrefl _ (mem_odds.1 g).2, amplitude]
        have h9 : hi x₀ y₀ = lo x₀ y₀ + 1 ∧ e = lo x₀ y₀ := by
          simp only [hi, lo, hx₀, hy₀]
          omega
        refine le_trans ?_ (single_le_sum (f := fun x ↦ ∑ y ∈ O, P x y * _)
          (fun x _ ↦ sum_nonneg fun y _ ↦ hterm x y) (h6 ▸ mem_insert_self _ _ : x₀ ∈ E))
        refine le_trans ?_ (single_le_sum (fun y _ ↦ hterm _ y)
          (h7 ▸ mem_insert_self _ _ : y₀ ∈ O))
        rw [ite_eq_left h9, mul_one, h8]
      · exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ hterm x y
    rw [h2]
    simp only [mul_add, sum_add_distrib]
    linarith
  -- the sum over the hops for one pair
  have h2 : ∀ x ∈ E, ∀ y ∈ O, θ * ∑ e ∈ range (2 * m + 1),
      ((if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) +
        shift m L a θ (lo x y) (hi x y) e) ≤ U x y *
          (2 / 5 * cost m L a (len (2 * x.1) (2 * y.1 + 1) / 2) + a / 25) := fun x hx y hy ↦ by
    have g1 := (mem_evens.1 hx).1
    have g2 := (mem_odds.1 hy).1
    have h3 := h.sum_shift_all_le (p := lo x y) (q := hi x y) (by simp only [hi, lo]; omega)
      (by simp only [hi, lo]; omega) (by simp only [hi]; omega)
    have h4 : ∑ e ∈ range (2 * m + 1), (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) ≤
        if hi x y = lo x y + 1 then 1 else 0 := by
      by_cases g3 : hi x y = lo x y + 1
      · rw [ite_eq_left g3, sum_congr rfl fun e _ ↦ (by simp only [g3, true_and] :
          (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) =
            if e = lo x y then 1 else 0), sum_ite_eq']
        split_ifs <;> norm_num
      · rw [ite_eq_right g3, sum_eq_zero fun e _ ↦ ite_eq_right fun g ↦ g3 g.1]
    have h5 : hi x y - lo x y = len (2 * x.1) (2 * y.1 + 1) := by
      simp only [hi, lo, len]
      omega
    rw [h5] at h3
    have h6 := mul_le_mul_of_nonneg_left h4 h.hop_pos.le
    simp only [hU]
    rw [sum_add_distrib, mul_add, pairWeight, mul_comm (arc m L a θ _)]
    linarith
  have h3 : (2 * m + 1 : ℕ) * (θ * weight m L a θ 0) ≤ a / 25 :=
    h.create_le.trans (by linarith [h.pos])
  calc _ ≤ θ * ∑ e ∈ range (2 * m + 1), (weight m L a θ 0 * amplitude m L a θ q +
        ∑ x ∈ E, ∑ y ∈ O, P x y * ((if hi x y = lo x y + 1 ∧ e = lo x y then 1 else 0) +
          shift m L a θ (lo x y) (hi x y) e)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum h1) h.hop_pos.le
    _ = (2 * m + 1 : ℕ) * (θ * weight m L a θ 0) * amplitude m L a θ q +
        ∑ x ∈ E, ∑ y ∈ O, P x y * (θ * ∑ e ∈ range (2 * m + 1),
          ((if hi x y = lo x y + 1 ∧ e = lo x y then 1 else 0) +
            shift m L a θ (lo x y) (hi x y) e)) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add]
        congr 1
        · ring
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [← mul_sum]
          ring
    _ ≤ a / 25 * amplitude m L a θ q + ∑ x ∈ E, ∑ y ∈ O, P x y * (U x y *
          (2 / 5 * cost m L a (len (2 * x.1) (2 * y.1 + 1) / 2) + a / 25)) :=
        add_le_add (mul_le_mul_of_nonneg_right h3 hf0) (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦
          mul_le_mul_of_nonneg_left (h2 x hx y hy) (hP0 x y))
    _ = _ := by
        have h4 := sum_matchings_mul (U := U) (E := E) (O := O)
          fun x y ↦ 2 / 5 * cost m L a (len (2 * x.1) (2 * y.1 + 1) / 2) + a / 25
        simp only [demand, mul_add (∏ p ∈ _, _), sum_add_distrib (s := matchings E O)]
        rw [h4, amplitude, matchingSum, mul_comm, sum_mul]
        congr 1
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [hP]; ring

/-! ### The energy -/

/-- The numbers of quarks of a chain, at the positions that start with the vertex `1`. -/
def quarksAt (x : ℕ → Finset (Fin N)) (p : ℕ) : ℕ := quarks x (p + 1)

variable [NeZero N] {x : Chains N m}

omit [NeZero N] in
/-- The deviation of the numbers to the left of a link. -/
theorem sum_excess_eq (x : ℕ → Finset (Fin N)) {e : ℕ} (he : e < 2 * m + 1) :
    ∑ w ∈ Ico 1 (e + 2), excess x w =
      ∑ y ∈ odds m (quarksAt x), (if 2 * y.1 + 1 ≤ e then 1 else 0) -
        ∑ y ∈ evens m (quarksAt x), (if 2 * y.1 ≤ e then 1 else 0) := by
  have h1 : ∀ p, excess x (p + 1) = if p % 2 = 0 then -(quarksAt x p : ℤ) else quarksAt x p :=
    fun p ↦ by
      have h2 := card_le x (p + 1)
      rw [excess, card_fill, quarksAt, quarks]
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [ite_eq_left (show (p + 1) % 2 = 1 by omega),
          ite_eq_left (show (p + 1) % 2 = 1 by omega), ite_eq_left h]
        omega
      · rw [ite_eq_right (show ¬(p + 1) % 2 = 1 by omega),
          ite_eq_right (show ¬(p + 1) % 2 = 1 by omega), ite_eq_right (show ¬p % 2 = 0 by omega)]
        simp
  have h2 : ∑ w ∈ Ico 1 (e + 2), excess x w =
      ∑ p ∈ range (2 * (m + 1)), if p ≤ e then excess x (p + 1) else 0 := by
    rw [sum_Ico_eq_sum_range, ← sum_filter]
    refine sum_congr ?_ fun p _ ↦ by rw [add_comm]
    ext p
    simp only [mem_range, mem_filter]
    omega
  rw [h2, sum_range_two_mul, evens, odds, sum_sigma, sum_sigma, add_comm, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [h1, ite_eq_right (show ¬(2 * j + 1) % 2 = 0 by omega)]
    split_ifs <;> simp
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [h1, ite_eq_left (show 2 * j % 2 = 0 by omega)]
    split_ifs <;> simp

/-- The links with a trivial diagram are covered by the pairs of any matching. -/
theorem card_trivial_le (hN : 2 ≤ N) (hx : x ∈ sector N m)
    {π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)}
    (hπ : IsMatching (evens m (quarksAt x.val)) (odds m (quarksAt x.val)) π) :
    ((#{e ∈ range (2 * m + 1) | ∀ r s, count x.val (e + 2) r = count x.val (e + 2) s} : ℕ) : ℤ) ≤
      ∑ p ∈ π, (len (2 * p.1.1) (2 * p.2.1 + 1) : ℤ) := by
  have h1 : ∀ p ∈ π, 2 * p.1.1 ≤ 2 * m + 1 ∧ 2 * p.2.1 + 1 ≤ 2 * m + 1 := fun p hp ↦ by
    obtain ⟨g1, g2⟩ := hπ.mem p hp
    have g1 := (mem_evens.1 g1).1
    have g2 := (mem_odds.1 g2).1
    omega
  rw [← sum_congr rfl fun p hp ↦ sum_between (h1 p hp).1 (h1 p hp).2, sum_comm, card_eq_sum_ones,
    sum_filter, Nat.cast_sum]
  refine sum_le_sum fun e he ↦ ?_
  split_ifs with h
  · have h2 : (N : ℤ) ∣ 1 + ∑ w ∈ Ico 1 (e + 2), excess x.val w :=
      dvd_of_const hx.1 (by omega) h
    have h3 : ∑ w ∈ Ico 1 (e + 2), excess x.val w ≠ 0 := fun g ↦ by
      rw [g, add_zero] at h2
      have := Int.le_of_dvd one_pos h2
      omega
    rw [sum_excess_eq x.val (mem_range.1 he),
      hπ.sum_column fun y ↦ if 2 * y.1 + 1 ≤ e then (1 : ℤ) else 0,
      hπ.sum_row fun y ↦ if 2 * y.1 ≤ e then (1 : ℤ) else 0, ← sum_sub_distrib] at h3
    have h4 := Int.one_le_abs h3
    have h5 := h4.trans (abs_sum_le_sum_abs _ _)
    refine le_trans (by simp) (h5.trans (le_of_eq (sum_congr rfl fun p _ ↦ abs_sub_comm _ _)))
  · exact sum_nonneg fun _ _ ↦ abs_nonneg _

omit [NeZero N] in
/-- The number of quarks is twice that of the pairs. -/
theorem quarkNumber_eq_two_mul {π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)} {x : ℕ → Finset (Fin N)}
    (hπ : IsMatching (evens m (quarksAt x)) (odds m (quarksAt x)) π) :
    quarkNumber m x = 2 * #π := by
  have h1 : quarkNumber m x = ∑ p ∈ range (2 * m + 2), quarksAt x p := by
    rw [quarkNumber, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun p _ ↦ by rw [quarksAt, add_comm]
  have h2 : #(odds m (quarksAt x)) = #π := by
    have := hπ.sum_column fun _ ↦ 1
    simpa using this
  rw [h1, ← card_evens_add, h2, hπ.card_eq]
  ring

/-- **The energy of a chain** is at least that of the pairs of any matching. -/
theorem energy_ge_matching (hN : 2 ≤ N) (hx : x ∈ sector N m) {a a₀ M : ℝ} (ha : 0 ≤ a)
    (ha₀ : a * boxEnergy N = a₀) (ha' : 0 < a₀) {π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)}
    (hπ : IsMatching (evens m (quarksAt x.val)) (odds m (quarksAt x.val)) π) :
    2 * M * #π ≤ electric m a x.val + M * quarkNumber m x.val ∧
      2 * M * #π + (2 * m + 1 : ℕ) * a₀ -
        a₀ * ∑ p ∈ π, (len (2 * p.1.1) (2 * p.2.1 + 1) : ℝ) ≤
          electric m a x.val + M * quarkNumber m x.val := by
  classical
  have h1 := electric_nonneg ha x
  have h2 : (quarkNumber m x.val : ℝ) = 2 * #π := by exact_mod_cast quarkNumber_eq_two_mul hπ
  have h3 : (2 * m + 1 : ℕ) * a₀ - a₀ * ∑ p ∈ π, (len (2 * p.1.1) (2 * p.2.1 + 1) : ℝ) ≤
      electric m a x.val := by
    set Z := {e ∈ range (2 * m + 1) | ∀ r s, count x.val (e + 2) r = count x.val (e + 2) s} with hZ
    have h4 : (#Z : ℝ) ≤ ∑ p ∈ π, (len (2 * p.1.1) (2 * p.2.1 + 1) : ℝ) := by
      exact_mod_cast card_trivial_le hN hx hπ
    have h5 : electric m a x.val =
        ∑ e ∈ range (2 * m + 1), a * linkEnergy N (count x.val (e + 2)) := by
      rw [electric, sum_Ico_eq_sum_range]
      exact sum_congr rfl fun e _ ↦ by rw [Nat.add_comm 2 e]
    have h6 : (2 * m + 1 : ℕ) * a₀ - a₀ * #Z = ∑ e ∈ range (2 * m + 1),
        (a₀ - if ∀ r s, count x.val (e + 2) r = count x.val (e + 2) s then a₀ else 0) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_const,
        nsmul_eq_mul]
      ring
    refine le_trans ?_ (h6.trans_le (h5 ▸ sum_le_sum fun e he ↦ ?_))
    · have := mul_le_mul_of_nonneg_left h4 ha'.le
      linarith
    · have he := mem_range.1 he
      have h7 := count_antitone (x.property.anti (e + 2))
      split_ifs with h
      · rw [sub_self]
        exact mul_nonneg ha (linkEnergy_nonneg h7)
      · push Not at h
        rw [sub_zero, ← ha₀]
        exact mul_le_mul_of_nonneg_left (linkEnergy_ge h7 h) ha
  rw [h2]
  constructor <;> linarith

/-- **The energy suffices** if the matching is neither empty nor a single pair at the two ends. -/
theorem demand_le {a₀ θ' W : ℝ} (h : IsNear m L a₀ θ') {π : Finset ((Σ _ : ℕ, ℕ) × Σ _ : ℕ, ℕ)}
    {q : ℕ → ℕ} (hπ : IsMatching (evens m q) (odds m q) π) (h1 : L * #π ≤ W + (2 * m + 1 : ℕ) * a₀)
    (h2 : L * #π - a₀ * ∑ p ∈ π, (len (2 * p.1.1) (2 * p.2.1 + 1) : ℝ) ≤ W) (h0 : 1 ≤ #π)
    (h3 : #π = 1 → ∀ p ∈ π, len (2 * p.1.1) (2 * p.2.1 + 1) ≠ 2 * m + 1) :
    demand m L a₀ π ≤ W := by
  have ha := h.pos
  have hL := h.mass_ge
  have hr : (1 : ℝ) ≤ #π := by exact_mod_cast h0
  have hpar : ∀ p ∈ π, len (2 * p.1.1) (2 * p.2.1 + 1) ≤ 2 * m + 1 := fun p hp ↦ by
    obtain ⟨g1, g2⟩ := hπ.mem p hp
    have g1 := (mem_evens.1 g1).1
    have g2 := (mem_odds.1 g2).1
    simp only [len]
    omega
  rw [demand]
  by_cases hk : ∃ p ∈ π, len (2 * p.1.1) (2 * p.2.1 + 1) = 2 * m + 1
  · obtain ⟨p, hp, hp'⟩ := hk
    have h4 : (2 : ℝ) ≤ #π := by
      have : #π ≠ 1 := fun g ↦ h3 g p hp hp'
      exact_mod_cast (by omega : 2 ≤ #π)
    have h5 : ∑ p ∈ π, (2 / 5 * cost m L a₀ (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) + a₀ / 25) ≤
        #π * (2 / 5 * L + a₀ / 25) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ ↦ by
        linarith [h.cost_le (len (2 * p.1.1) (2 * p.2.1 + 1) / 2)]
    have h6 := h.le
    push_cast at h1
    nlinarith
  · push Not at hk
    have h5 : ∑ p ∈ π, (2 / 5 * cost m L a₀ (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) + a₀ / 25 +
        a₀ / 25) ≤ ∑ p ∈ π, (L - a₀ * len (2 * p.1.1) (2 * p.2.1 + 1)) :=
      sum_le_sum fun p hp ↦ by
        have g1 := hpar p hp
        have g2 := hk p hp
        have g3 : 2 * (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) + 1 =
            len (2 * p.1.1) (2 * p.2.1 + 1) := by
          simp only [len]
          omega
        have g4 := h.cost_ge (len (2 * p.1.1) (2 * p.2.1 + 1) / 2)
        have g5 : cost m L a₀ (len (2 * p.1.1) (2 * p.2.1 + 1) / 2) =
            L - a₀ * len (2 * p.1.1) (2 * p.2.1 + 1) := by
          rw [cost, ite_eq_left (by omega)]
          congr 2
          exact_mod_cast g3
        rw [← g5]
        linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum] at h5
    nlinarith

end

end StripString

end LGT
