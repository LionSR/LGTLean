/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.NormNum.BigOperators

/-!
# The weights of the pairs of quarks in a string

A pair of quarks at the distance `2 s + 1` on a chain with `2 m + 1` links has the energy
`L - a (2 s + 1)`: the masses `L` minus the flux between the quarks. `LGT.ArcWeight.weight` is a
bound of its amplitude in the string,

`4 (θ / L)^(2 s + 1) 10^s C_s Π_{1 ≤ j ≤ s} L / (L - a (2 j + 1))`,

with the Catalan number `C_s`; at the distance `2 m + 1`, where the energy vanishes, the last factor
is one.

* `LGT.ArcWeight.IsNear.sum_antidiagonal_le`: two pairs merge to one. The recursion of the
  Catalan numbers is used here.
* `LGT.ArcWeight.IsNear.sum_shift_le`: the sum over all hops that replace a pair by two others.
* `LGT.ArcWeight.IsNear.weight_last_le`: the weight at the full distance is at most
  `(7 θ / M)^(2 m + 1) / 2`, `L = 2 M`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

namespace LGT

namespace ArcWeight

noncomputable section

variable {m : ℕ} {L a θ : ℝ}

/-- The energy of a pair at the distance `2 s + 1`; at the full distance the masses alone. -/
def cost (m : ℕ) (L a : ℝ) (s : ℕ) : ℝ := if s < m then L - a * (2 * s + 1) else L

/-- The product of the inverse energies. -/
def growth (m : ℕ) (L a : ℝ) (s : ℕ) : ℝ := ∏ j ∈ range s, L / cost m L a (j + 1)

/-- The weight of a pair at the distance `2 s + 1`. -/
def weight (m : ℕ) (L a θ : ℝ) (s : ℕ) : ℝ :=
  4 * (θ / L) ^ (2 * s + 1) * 10 ^ s * catalan s * growth m L a s

/-- The parameters near the resonance `L = (2 m + 1) a`. -/
structure IsNear (m : ℕ) (L a θ : ℝ) : Prop where
  one_le : 1 ≤ m
  pos : 0 < a
  hop_pos : 0 < θ
  hop_le : θ ≤ a / 20
  le : (2 * m + 1) * a - a / 10 ≤ L
  ge : L ≤ (2 * m + 1) * a + a / 10

theorem growth_succ (s : ℕ) : growth m L a (s + 1) = growth m L a s * (L / cost m L a (s + 1)) :=
  prod_range_succ _ _

theorem catalan_succ_le (s : ℕ) : (catalan (s + 1) : ℝ) ≤ 4 * catalan s := by
  have h1 := succ_mul_catalan_eq_centralBinom s
  have h2 := succ_mul_catalan_eq_centralBinom (s + 1)
  have h3 := Nat.succ_mul_centralBinom_succ s
  rw [← h1, ← h2] at h3
  have h4 : ((s : ℝ) + 1) * ((s + 1 + 1) * catalan (s + 1)) =
      2 * (2 * s + 1) * ((s + 1) * catalan s) := by exact_mod_cast h3
  have h5 : ((s : ℝ) + 2) * catalan (s + 1) = 2 * (2 * s + 1) * catalan s := by
    have h6 : (s : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ h6 ?_
    linear_combination h4
  have h7 : (0 : ℝ) ≤ catalan s := Nat.cast_nonneg _
  have h8 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h8
  nlinarith

namespace IsNear

variable (h : IsNear m L a θ)
include h

theorem mass_ge : 29 / 10 * a ≤ L := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  nlinarith [h.le, h.pos]

theorem mass_pos : 0 < L := by linarith [h.mass_ge, h.pos]

theorem cost_ge (s : ℕ) : 19 / 10 * a ≤ cost m L a s := by
  rw [cost]
  split_ifs with hs
  · have h1 : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
    nlinarith [h.le, h.pos]
  · linarith [h.mass_ge, h.pos]

theorem cost_pos (s : ℕ) : 0 < cost m L a s := by linarith [h.cost_ge s, h.pos]

theorem cost_le (s : ℕ) : cost m L a s ≤ L := by
  rw [cost]
  split_ifs
  · have : 0 ≤ a * (2 * s + 1) := mul_nonneg h.pos.le (by positivity)
    linarith
  · rfl

theorem factor_ge (s : ℕ) : 1 ≤ L / cost m L a s :=
  (one_le_div (h.cost_pos s)).2 (h.cost_le s)

theorem factor_le (s : ℕ) : L / cost m L a s ≤ L / (19 / 10 * a) :=
  div_le_div_of_nonneg_left h.mass_pos.le (by linarith [h.pos]) (h.cost_ge s)

theorem growth_pos (s : ℕ) : 0 < growth m L a s :=
  prod_pos fun _ _ ↦ div_pos h.mass_pos (h.cost_pos _)

theorem growth_le_succ (s : ℕ) : growth m L a s ≤ growth m L a (s + 1) := by
  rw [growth_succ]
  exact le_mul_of_one_le_right (h.growth_pos s).le (h.factor_ge _)

/-- Two pairs have together at most the product of one pair with the length of both. -/
theorem growth_mul_le (s : ℕ) {t : ℕ} (ht : s + t < m) :
    growth m L a s * growth m L a t ≤ growth m L a (s + t) := by
  induction t with
  | zero => simp [growth]
  | succ t ih =>
    have h1 := ih (by omega)
    rw [growth_succ, ← add_assoc, growth_succ, ← mul_assoc]
    refine mul_le_mul h1 ?_ (by linarith [h.factor_ge (t + 1)]) (h.growth_pos _).le
    refine div_le_div_of_nonneg_left h.mass_pos.le (h.cost_pos _) ?_
    rw [cost, cost, ite_eq_left (by omega), ite_eq_left (by omega)]
    have h2 : 0 ≤ a * s := mul_nonneg h.pos.le (Nat.cast_nonneg _)
    push_cast
    linarith

theorem ratio_pos : 0 < θ / L := div_pos h.hop_pos h.mass_pos

theorem weight_pos (s : ℕ) : 0 < weight m L a θ s := by
  have h1 := h.ratio_pos
  have h2 := h.growth_pos s
  have h3 : (0 : ℝ) < catalan s := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h4 ↦ ?_)
    have h5 := succ_mul_catalan_eq_centralBinom s
    rw [h4, mul_zero] at h5
    exact (Nat.centralBinom_pos s).ne h5
  rw [weight]
  positivity

omit h in
theorem weight_zero : weight m L a θ 0 = 4 * (θ / L) := by
  simp [weight, growth]

omit h in
theorem weight_mul (s t : ℕ) : weight m L a θ s * weight m L a θ t =
    16 * (θ / L) ^ (2 * (s + t) + 2) * 10 ^ (s + t) * (catalan s * catalan t) *
      (growth m L a s * growth m L a t) := by
  rw [weight, weight]
  ring

/-- **Two pairs merge to one**, with the energy of the resulting pair. -/
theorem sum_antidiagonal_le {s : ℕ} (hs : s + 1 ≤ m) :
    θ * ∑ p ∈ antidiagonal s, weight m L a θ p.1 * weight m L a θ p.2 ≤
      2 / 5 * cost m L a (s + 1) * weight m L a θ (s + 1) := by
  have hy := h.ratio_pos
  have h1 : ∑ p ∈ antidiagonal s, weight m L a θ p.1 * weight m L a θ p.2 ≤
      16 * (θ / L) ^ (2 * s + 2) * 10 ^ s * catalan (s + 1) * growth m L a s := by
    rw [catalan_succ', Nat.cast_sum, mul_sum, sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    have hp := mem_antidiagonal.1 hp
    rw [weight_mul, hp, Nat.cast_mul]
    have h2 := h.growth_mul_le p.1 (t := p.2) (by omega)
    rw [hp] at h2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 h.hop_pos.le).trans (le_of_eq ?_)
  have hc := (h.cost_pos (s + 1)).ne'
  have hL := h.mass_pos.ne'
  rw [weight, growth_succ]
  calc _ = 16 * (θ / L) ^ (2 * s + 2) * 10 ^ s * catalan (s + 1) * growth m L a s *
        (θ / L * L) := by rw [div_mul_cancel₀ _ hL]; ring
    _ = 16 * (θ / L) ^ (2 * s + 2) * 10 ^ s * catalan (s + 1) * growth m L a s *
        (θ / L * (L / cost m L a (s + 1) * cost m L a (s + 1))) := by rw [div_mul_cancel₀ _ hc]
    _ = _ := by ring

/-- Two pairs that overlap in one link. -/
theorem sum_antidiagonal_pos_le {s : ℕ} (hs : s ≤ m) :
    ∑ p ∈ antidiagonal s with p.1 ≠ 0 ∧ p.2 ≠ 0, weight m L a θ p.1 * weight m L a θ p.2 ≤
      16 * (θ / L) * (L / (19 / 10 * a)) * weight m L a θ s := by
  have hy := h.ratio_pos
  have hR : 0 < L / (19 / 10 * a) := div_pos h.mass_pos (by linarith [h.pos])
  have hg := h.growth_pos s
  have h1 : ∑ p ∈ antidiagonal s with p.1 ≠ 0 ∧ p.2 ≠ 0,
      weight m L a θ p.1 * weight m L a θ p.2 ≤
        ∑ p ∈ antidiagonal s, 16 * (θ / L) ^ (2 * s + 2) * 10 ^ s * (catalan p.1 * catalan p.2) *
          (growth m L a s * (L / (19 / 10 * a))) := by
    refine (sum_le_sum fun p hp ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun p _ _ ↦ by positivity)
    obtain ⟨hp, hp1, hp2⟩ := mem_filter.1 hp
    have hp := mem_antidiagonal.1 hp
    rw [weight_mul, hp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hp2
    rw [ht, Nat.succ_eq_add_one, growth_succ, ← mul_assoc]
    refine mul_le_mul ?_ (h.factor_le _) (by linarith [h.factor_ge (t + 1)]) hg.le
    refine (h.growth_mul_le p.1 (t := t) (by omega)).trans ?_
    have h2 := h.growth_le_succ (p.1 + t)
    rwa [show p.1 + t + 1 = s by omega] at h2
  refine h1.trans ?_
  rw [← sum_mul, ← mul_sum]
  have h2 : ∑ p ∈ antidiagonal s, ((catalan p.1 : ℝ) * catalan p.2) = catalan (s + 1) := by
    rw [catalan_succ', Nat.cast_sum]
    exact sum_congr rfl fun p _ ↦ (Nat.cast_mul _ _).symm
  rw [h2]
  calc _ ≤ 16 * (θ / L) ^ (2 * s + 2) * 10 ^ s * (4 * catalan s) *
        (growth m L a s * (L / (19 / 10 * a))) := by
        gcongr
        exact catalan_succ_le s
    _ = _ := by
        rw [weight]
        ring

/-- The weight decreases with the distance. -/
theorem weight_succ_le (s : ℕ) : weight m L a θ (s + 1) ≤ 1 / 50 * weight m L a θ s := by
  have hy := h.ratio_pos
  have hg := h.growth_pos s
  have ha := h.pos
  have hL := h.mass_pos
  have h1 : 40 * (θ / L) ^ 2 * (L / (19 / 10 * a)) ≤ 1 / 50 := by
    rw [div_pow, show 40 * (θ ^ 2 / L ^ 2) * (L / (19 / 10 * a)) = 400 * θ ^ 2 / (19 * a * L) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : θ ^ 2 ≤ (a / 20) ^ 2 := pow_le_pow_left₀ h.hop_pos.le h.hop_le 2
    nlinarith [h.mass_ge]
  calc weight m L a θ (s + 1) = 4 * (θ / L) ^ (2 * s + 3) * 10 ^ (s + 1) * catalan (s + 1) *
        (growth m L a s * (L / cost m L a (s + 1))) := by rw [weight, growth_succ]; rfl
    _ ≤ 4 * (θ / L) ^ (2 * s + 3) * 10 ^ (s + 1) * (4 * catalan s) *
        (growth m L a s * (L / (19 / 10 * a))) := by
        have h2 := h.factor_ge (s + 1)
        have h3 := h.factor_le (s + 1)
        have h4 := catalan_succ_le s
        gcongr
    _ = 40 * (θ / L) ^ 2 * (L / (19 / 10 * a)) * weight m L a θ s := by
        rw [weight]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (h.weight_pos s).le

theorem weight_add_le (s t : ℕ) :
    weight m L a θ (s + t) ≤ (1 / 50) ^ t * weight m L a θ s := by
  induction t with
  | zero => simp
  | succ t h2 =>
    have h1 := h.weight_succ_le (s + t)
    rw [← add_assoc, pow_succ]
    linarith

end IsNear

/-! ### The sum over the hops -/

/-- The distance of two sites. -/
def len (p q : ℕ) : ℕ := (p - q) + (q - p)

/-- The weight of a pair at the distance `n`, for odd `n`. -/
def arc (m : ℕ) (L a θ : ℝ) (n : ℕ) : ℝ := weight m L a θ (n / 2)

/-- The hop on the link `v` creates two quarks, and the pair at `p`, `q` is replaced by the two
pairs of a new quark and an old one of the other parity. -/
def shift (m : ℕ) (L a θ : ℝ) (p q v : ℕ) : ℝ :=
  if v % 2 = p % 2 then arc m L a θ (len v q) * arc m L a θ (len (v + 1) p)
    else arc m L a θ (len v p) * arc m L a θ (len (v + 1) q)

/-- The weight of the pair of the quarks at `2 i` and `2 j + 1`. -/
def pairWeight (m : ℕ) (L a θ : ℝ) (i j : ℕ) : ℝ := arc m L a θ (len (2 * i) (2 * j + 1))

/-- The new pair of neighbours after the hop on the link `v`. -/
theorem pairWeight_link (v : ℕ) : pairWeight m L a θ ((v + 1) / 2) (v / 2) = weight m L a θ 0 := by
  rw [pairWeight, arc, len]
  congr 1
  omega

/-- The two pairs that replace the pair of `2 x` and `2 y + 1` after the hop on the link `v`. -/
theorem pairWeight_mul_pairWeight (v x y : ℕ) :
    pairWeight m L a θ ((v + 1) / 2) y * pairWeight m L a θ x (v / 2) =
      shift m L a θ (min (2 * x) (2 * y + 1)) (max (2 * x) (2 * y + 1)) v := by
  rw [shift, pairWeight, pairWeight]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;>
    rcases Nat.lt_or_ge (2 * x) (2 * y + 1) with h6 | h6
  · rw [min_eq_left h6.le, max_eq_right h6.le, ite_eq_left (by omega)]
    congr 2 <;> simp only [len] <;> omega
  · rw [min_eq_right h6, max_eq_left h6, ite_eq_right (by omega)]
    congr 2 <;> simp only [len] <;> omega
  · rw [min_eq_left h6.le, max_eq_right h6.le, ite_eq_right (by omega), mul_comm]
    congr 2 <;> simp only [len] <;> omega
  · rw [min_eq_right h6, max_eq_left h6, ite_eq_left (by omega), mul_comm]
    congr 2 <;> simp only [len] <;> omega

/-- The numbers at the even and at the odd positions. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → M) :
    ∑ v ∈ range (2 * n), G v = ∑ i ∈ range n, G (2 * i) + ∑ i ∈ range n, G (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

/-- The links between two sites. -/
theorem sum_between {p q n : ℕ} (hp : p ≤ n) (hq : q ≤ n) :
    ∑ e ∈ range n, |(if p ≤ e then (1 : ℤ) else 0) - if q ≤ e then 1 else 0| = len p q := by
  have h1 : ∀ e ∈ range n, |(if p ≤ e then (1 : ℤ) else 0) - if q ≤ e then 1 else 0| =
      if e ∈ Ico (min p q) (max p q) then 1 else 0 := fun e _ ↦ by
    simp only [mem_Ico]
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl h1, sum_ite_mem, inter_eq_right.2 fun e he ↦ ?_, sum_const, Nat.card_Ico,
    len]
  · simp only [nsmul_eq_mul, mul_one]
    omega
  · have := mem_Ico.1 he
    exact mem_range.2 (by omega)

theorem sum_pow_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 50) :
    ∀ n : ℕ, ∑ v ∈ range n, x ^ (v + 1) ≤ 1 / 49
  | 0 => by norm_num
  | n + 1 => by
    rw [sum_range_succ']
    have h1 := sum_pow_le hx hx' n
    have h2 : ∑ v ∈ range n, x ^ (v + 1 + 1) = x * ∑ v ∈ range n, x ^ (v + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ ↦ by ring
    rw [h2, zero_add, pow_one]
    nlinarith

namespace IsNear

variable (h : IsNear m L a θ)
include h

theorem arc_pos (n : ℕ) : 0 < arc m L a θ n := h.weight_pos _

theorem shift_nonneg (p q v : ℕ) : 0 ≤ shift m L a θ p q v := by
  rw [shift]
  split_ifs <;> exact mul_nonneg (h.arc_pos _).le (h.arc_pos _).le

/-- The product of two weights far from the pair. -/
theorem weight_mul_weight_le (s t u n : ℕ) (hn : t + u = n) :
    weight m L a θ t * weight m L a θ (s + u) ≤
      weight m L a θ 0 * weight m L a θ s * (1 / 50) ^ n := by
  have h1 := h.weight_add_le 0 t
  have h2 := h.weight_add_le s u
  rw [zero_add] at h1
  calc _ ≤ ((1 / 50) ^ t * weight m L a θ 0) * ((1 / 50) ^ u * weight m L a θ s) :=
        mul_le_mul h1 h2 (h.weight_pos _).le (mul_nonneg (by positivity) (h.weight_pos _).le)
    _ = _ := by rw [← hn, pow_add]; ring

/-- The hops to the left of the pair. -/
theorem sum_left_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) :
    ∑ v ∈ range (p - 1), shift m L a θ p q v ≤
      weight m L a θ 0 * arc m L a θ (q - p) * (1 / 49) := by
  have h1 : ∀ v ∈ range (p - 1), shift m L a θ p q v ≤
      weight m L a θ 0 * arc m L a θ (q - p) * (1 / 50) ^ (p - 1 - 1 - v + 1) := fun v hv ↦ by
    have hv := mem_range.1 hv
    rw [shift, arc, arc, arc, arc, arc]
    split_ifs with hp
    · have h2 := h.weight_mul_weight_le ((q - p) / 2) (len (v + 1) p / 2)
        ((p - v) / 2) (p - 1 - 1 - v + 1) (by rw [len]; omega)
      rw [show (q - p) / 2 + (p - v) / 2 = len v q / 2 by rw [len]; omega] at h2
      rwa [mul_comm (weight m L a θ (len v q / 2))]
    · have h2 := h.weight_mul_weight_le ((q - p) / 2) (len v p / 2)
        ((p - v - 1) / 2) (p - 1 - 1 - v + 1) (by rw [len]; omega)
      rwa [show (q - p) / 2 + (p - v - 1) / 2 = len (v + 1) q / 2 by rw [len]; omega] at h2
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_range_reflect (fun v ↦ ((1 : ℝ) / 50) ^ (v + 1)) (p - 1)]
  exact mul_le_mul_of_nonneg_left (sum_pow_le (by norm_num) le_rfl _)
    (mul_nonneg (h.weight_pos _).le (h.arc_pos _).le)

/-- The hops to the right of the pair. -/
theorem sum_right_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) (n : ℕ) :
    ∑ v ∈ Ico (q + 1) n, shift m L a θ p q v ≤
      weight m L a θ 0 * arc m L a θ (q - p) * (1 / 49) := by
  rw [sum_Ico_eq_sum_range]
  have h1 : ∀ v ∈ range (n - (q + 1)), shift m L a θ p q (q + 1 + v) ≤
      weight m L a θ 0 * arc m L a θ (q - p) * (1 / 50) ^ (v + 1) := fun v _ ↦ by
    rw [shift, arc, arc, arc, arc, arc]
    split_ifs with hp
    · have h2 := h.weight_mul_weight_le ((q - p) / 2) (len (q + 1 + v) q / 2)
        ((v + 2) / 2) (v + 1) (by rw [len]; omega)
      rwa [show (q - p) / 2 + (v + 2) / 2 = len (q + 1 + v + 1) p / 2 by rw [len]; omega] at h2
    · have h2 := h.weight_mul_weight_le ((q - p) / 2) (len (q + 1 + v + 1) q / 2)
        ((v + 1) / 2) (v + 1) (by rw [len]; omega)
      rw [show (q - p) / 2 + (v + 1) / 2 = len (q + 1 + v) p / 2 by rw [len]; omega] at h2
      rwa [mul_comm (weight m L a θ (len (q + 1 + v) p / 2))]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pow_le (by norm_num) le_rfl _)
    (mul_nonneg (h.weight_pos _).le (h.arc_pos _).le)

/-- The hops inside the pair at an odd distance from its left end divide it into two. -/
theorem sum_inside_odd_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) (hq : q ≤ 2 * m + 1) :
    θ * (if q = p + 1 then 1 else 0) +
      θ * ∑ v ∈ Ioo p (q - 1) with v % 2 ≠ p % 2, shift m L a θ p q v ≤
        2 / 5 * cost m L a ((q - p) / 2) * arc m L a θ (q - p) := by
  by_cases h1 : q = p + 1
  · subst h1
    have h2 : Ioo p (p + 1 - 1) = ∅ := by simp
    have h3 : (p + 1 - p) / 2 = 0 := by omega
    rw [ite_eq_left rfl, h2, filter_empty, sum_empty, mul_zero, add_zero, mul_one, arc, h3,
      weight_zero, cost, ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one h.one_le)]
    have hL := h.mass_pos
    rw [show 2 / 5 * (L - a * (2 * (0 : ℕ) + 1)) * (4 * (θ / L)) =
      θ * (8 / 5 * (L - a) / L) by push_cast; field_simp; ring]
    refine le_mul_of_one_le_right h.hop_pos.le ((one_le_div hL).2 ?_)
    linarith [h.mass_ge, h.pos]
  · rw [ite_eq_right h1, mul_zero, zero_add]
    obtain ⟨s, hs⟩ : ∃ s, q = p + 2 * s + 3 := ⟨(q - p - 3) / 2, by omega⟩
    have h2 := h.sum_antidiagonal_le (s := s) (by omega)
    rw [arc, show (q - p) / 2 = s + 1 by omega]
    refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) h.hop_pos.le) h2
    refine sum_nbij' (fun v ↦ ((v - p) / 2, (q - v - 1) / 2)) (fun c ↦ p + 2 * c.1 + 1)
      (fun v hv ↦ ?_) (fun c hc ↦ ?_) (fun v hv ↦ ?_) (fun c hc ↦ ?_) fun v hv ↦ ?_
    · simp only [mem_filter, mem_Ioo] at hv
      exact mem_antidiagonal.2 (by simp only; omega)
    · have := mem_antidiagonal.1 hc
      simp only [mem_filter, mem_Ioo]
      omega
    · simp only [mem_filter, mem_Ioo] at hv
      omega
    · have := mem_antidiagonal.1 hc
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · simp only [mem_filter, mem_Ioo] at hv
      rw [shift, ite_eq_right hv.2, arc, arc, len, len]
      congr 2 <;> omega

/-- The hops inside the pair at an even distance from its left end. -/
theorem sum_inside_even_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) (hq : q ≤ 2 * m + 1) :
    ∑ v ∈ Ioo p (q - 1) with v % 2 = p % 2, shift m L a θ p q v ≤
      16 * (θ / L) * (L / (19 / 10 * a)) * arc m L a θ (q - p) := by
  rw [arc]
  refine le_trans (le_of_eq ?_) (h.sum_antidiagonal_pos_le (s := (q - p) / 2) (by omega))
  refine sum_nbij' (fun v ↦ ((v - p) / 2, (q - v) / 2)) (fun c ↦ p + 2 * c.1)
    (fun v hv ↦ ?_) (fun c hc ↦ ?_) (fun v hv ↦ ?_) (fun c hc ↦ ?_) fun v hv ↦ ?_
  · simp only [mem_filter, mem_Ioo] at hv
    simp only [mem_filter, mem_antidiagonal]
    omega
  · simp only [mem_filter, mem_antidiagonal] at hc
    simp only [mem_filter, mem_Ioo]
    omega
  · simp only [mem_filter, mem_Ioo] at hv
    omega
  · simp only [mem_filter, mem_antidiagonal] at hc
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · simp only [mem_filter, mem_Ioo] at hv
    rw [shift, ite_eq_left hv.2, arc, arc, len, len, mul_comm]
    congr 2 <;> omega

/-- **All hops that change a pair**: its annihilation, if it is one of neighbours, and the
replacement by two pairs. They are bounded by a part of its energy. -/
theorem sum_shift_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) (hq : q ≤ 2 * m + 1) :
    θ * (if q = p + 1 then 1 else 0) +
      θ * ∑ v ∈ range (2 * m + 1) with v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q,
        shift m L a θ p q v ≤
          (2 / 5 * cost m L a ((q - p) / 2) + a / 40) * arc m L a θ (q - p) := by
  have h1 := h.sum_left_le hpq hodd
  have h2 := h.sum_right_le hpq hodd (2 * m + 1)
  have h3 := h.sum_inside_odd_le hpq hodd hq
  have h4 := h.sum_inside_even_le hpq hodd hq
  have h5 : ∑ v ∈ range (2 * m + 1) with v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q,
      shift m L a θ p q v ≤ ∑ v ∈ range (p - 1), shift m L a θ p q v +
        (∑ v ∈ Ioo p (q - 1) with v % 2 = p % 2, shift m L a θ p q v +
          ∑ v ∈ Ioo p (q - 1) with v % 2 ≠ p % 2, shift m L a θ p q v) +
            ∑ v ∈ Ico (q + 1) (2 * m + 1), shift m L a θ p q v := by
    rw [sum_filter_add_sum_filter_not, ← sum_union, ← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_) fun v _ _ ↦ h.shift_nonneg p q v
      simp only [mem_filter, mem_range] at hv
      simp only [mem_union, mem_range, mem_Ioo, mem_Ico]
      omega
    · refine disjoint_left.2 fun v hv hv' ↦ ?_
      simp only [mem_union, mem_range, mem_Ioo, mem_Ico] at hv hv'
      omega
    · refine disjoint_left.2 fun v hv hv' ↦ ?_
      simp only [mem_range, mem_Ioo] at hv hv'
      omega
  have ha := h.pos
  have hL := h.mass_pos
  have hu := h.arc_pos (q - p)
  have h6 : θ ^ 2 ≤ (a / 20) ^ 2 := pow_le_pow_left₀ h.hop_pos.le h.hop_le 2
  have h7 : θ * (16 * (θ / L) * (L / (19 / 10 * a))) ≤ a / 45 := by
    rw [show θ * (16 * (θ / L) * (L / (19 / 10 * a))) = 160 * θ ^ 2 / (19 * a) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h8 : θ * weight m L a θ 0 ≤ a / 290 := by
    rw [weight_zero, show θ * (4 * (θ / L)) = 4 * θ ^ 2 / L by ring,
      div_le_div_iff₀ hL (by norm_num)]
    nlinarith [h.mass_ge]
  set A := arc m L a θ (q - p)
  have h9 := mul_le_mul_of_nonneg_left h5 h.hop_pos.le
  have h10 := mul_le_mul_of_nonneg_left h1 h.hop_pos.le
  have h11 := mul_le_mul_of_nonneg_left h2 h.hop_pos.le
  have h12 := mul_le_mul_of_nonneg_left h4 h.hop_pos.le
  have h13 := mul_le_mul_of_nonneg_right h7 hu.le
  have h14 := mul_le_mul_of_nonneg_right h8 hu.le
  have h15 : 0 < a * A := mul_pos ha hu
  rw [mul_add, mul_add, mul_add] at h9
  linarith

theorem pairWeight_pos (i j : ℕ) : 0 < pairWeight m L a θ i j := h.arc_pos _

/-- The same with the hops at the sites of the pair itself, where a second quark can be created if
there are more colours. -/
theorem sum_shift_all_le {p q : ℕ} (hpq : p < q) (hodd : (q - p) % 2 = 1) (hq : q ≤ 2 * m + 1) :
    θ * (if q = p + 1 then 1 else 0) + θ * ∑ v ∈ range (2 * m + 1), shift m L a θ p q v ≤
      (2 / 5 * cost m L a ((q - p) / 2) + a / 25) * arc m L a θ (q - p) := by
  have h1 := h.sum_shift_le hpq hodd hq
  have hu := h.arc_pos (q - p)
  have hw := h.weight_pos 0
  have h2 : ∑ v ∈ range (2 * m + 1) with ¬(v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q),
      shift m L a θ p q v ≤ 4 * (weight m L a θ 0 * arc m L a θ (q - p)) := by
    have h3 : ∀ v ∈ (range (2 * m + 1)).filter fun v ↦
        ¬(v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q),
          shift m L a θ p q v ≤ weight m L a θ 0 * arc m L a θ (q - p) := fun v hv ↦ by
      have hv := (mem_filter.1 hv).2
      refine le_of_eq ?_
      have hz : ∀ n, n / 2 = 0 → arc m L a θ n = weight m L a θ 0 := fun n hn ↦ by rw [arc, hn]
      have hc : ∀ n, n = q - p → arc m L a θ n = arc m L a θ (q - p) := fun n hn ↦ by rw [hn]
      rw [shift]
      rcases (by omega : v = p ∨ v + 1 = p ∨ v = q ∨ v + 1 = q) with rfl | rfl | rfl | rfl
      · rw [ite_eq_left rfl, hc (len v q) (by simp only [len]; omega),
          hz (len (v + 1) v) (by simp only [len]; omega), mul_comm]
      · rw [ite_eq_right (by omega), hz _ (by simp only [len]; omega),
          hc _ (by simp only [len]; omega)]
      · rw [ite_eq_right (by omega), hc (len v p) (by simp only [len]; omega),
          hz (len (v + 1) v) (by simp only [len]; omega), mul_comm]
      · rw [ite_eq_left (by omega), hz _ (by simp only [len]; omega),
          hc _ (by simp only [len]; omega)]
    refine (sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hw.le hu.le)
    have h4 : #((range (2 * m + 1)).filter fun v ↦ ¬(v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q)) ≤
        #({p, p - 1, q, q - 1} : Finset ℕ) := card_le_card fun v hv ↦ by
      have hv := (mem_filter.1 hv).2
      simp only [mem_insert, mem_singleton]
      omega
    exact_mod_cast h4.trans card_le_four
  have h5 : θ * weight m L a θ 0 ≤ a / 290 := by
    rw [weight_zero, show θ * (4 * (θ / L)) = 4 * θ ^ 2 / L by ring,
      div_le_div_iff₀ h.mass_pos (by norm_num)]
    have h6 : θ ^ 2 ≤ (a / 20) ^ 2 := pow_le_pow_left₀ h.hop_pos.le h.hop_le 2
    nlinarith [h.mass_ge, h.pos]
  rw [← sum_filter_add_sum_filter_not (range (2 * m + 1)) fun v ↦
    v ≠ p ∧ v + 1 ≠ p ∧ v ≠ q ∧ v + 1 ≠ q]
  have h6 := mul_le_mul_of_nonneg_left h2 h.hop_pos.le
  have h7 := mul_le_mul_of_nonneg_right h5 hu.le
  have h8 := mul_pos h.pos hu
  linarith

/-- The hops that create a pair of neighbours. -/
theorem create_le : (2 * m + 1 : ℕ) * (θ * weight m L a θ 0) ≤ a / 40 := by
  have ha := h.pos
  have hL := h.mass_pos
  have h6 : θ ^ 2 ≤ (a / 20) ^ 2 := pow_le_pow_left₀ h.hop_pos.le h.hop_le 2
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  rw [weight_zero, show ((2 * m + 1 : ℕ) : ℝ) * (θ * (4 * (θ / L))) =
    4 * θ ^ 2 * (2 * m + 1 : ℕ) / L by ring, div_le_div_iff₀ hL (by norm_num)]
  push_cast
  have h2 : θ ^ 2 * (2 * m + 1) ≤ (a / 20) ^ 2 * (2 * m + 1) := by gcongr
  nlinarith [h.le, mul_pos ha ha]

/-! ### The weight at the full distance -/

theorem growth_last_le : growth m L a m ≤ 7 / 4 * (49 / 10) ^ m := by
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h.one_le; omega⟩
  have ha := h.pos
  have hL := h.mass_pos
  set c : ℝ := 20 / 19 * (m + 1) with hc
  have hc0 : 0 < c := by positivity
  have h1 : growth m L a m = ∏ j ∈ range n, L / cost m L a (j + 1) := by
    nth_rw 2 [hn]
    rw [growth_succ, cost, ite_eq_right (by omega), div_self hL.ne', mul_one, growth]
  have h2 : growth m L a m ≤ ∏ j ∈ range n, c / (j + 1) := by
    rw [h1, ← prod_range_reflect]
    refine prod_le_prod₀ (fun j _ ↦ (div_pos hL (h.cost_pos _)).le) fun j hj ↦ ?_
    have hj := mem_range.1 hj
    have h3 : 19 / 10 * a * (j + 1) ≤ cost m L a (n - 1 - j + 1) := by
      have h4 : n - 1 - j + 1 + j + 1 = m := by omega
      have h5 : ((n - 1 - j + 1 : ℕ) : ℝ) + j + 1 = m := by exact_mod_cast h4
      rw [cost, ite_eq_left (by omega)]
      have h6 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      nlinarith [h.le, mul_nonneg ha.le h6]
    have h4 : L ≤ 2 * a * (m + 1) := by linarith [h.ge]
    have h5 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (h.cost_pos _) h5]
    calc L * (j + 1) ≤ 2 * a * (m + 1) * (j + 1) := by gcongr
      _ = c * (19 / 10 * a * (j + 1)) := by rw [hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc0.le
  have h3 : ∏ j ∈ range n, c / ((j : ℝ) + 1) = c ^ n / n.factorial := by
    rw [prod_div_distrib, prod_const, card_range, ← prod_range_add_one_eq_factorial, Nat.cast_prod]
    push_cast
    rfl
  rw [h3] at h2
  refine h2.trans ((Real.pow_div_factorial_le_exp c hc0.le n).trans ?_)
  have h4 : Real.exp (20 / 19) ≤ 287 / 100 := by
    have h5 : Real.exp (20 / 19) = Real.exp 1 * Real.exp (1 / 19) := by
      rw [← Real.exp_add]
      norm_num
    have h6 : Real.exp (1 / 19) ≤ 19 / 18 := by
      have h7 := Real.one_sub_le_exp_neg (1 / 19)
      rw [Real.exp_neg] at h7
      have h8 := Real.exp_pos (1 / 19)
      have h9 := (le_inv_comm₀ (by norm_num) h8).1 h7
      norm_num at h9 ⊢
      exact h9
    rw [h5]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos (1 / 19)]
  have h5 : Real.exp c = Real.exp (20 / 19) ^ (m + 1) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hc]
    push_cast
    ring
  rw [h5]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h4 _).trans ?_
  rw [hn]
  clear * -
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ (49 / 10 : ℝ)]
    have : (0 : ℝ) < (287 / 100) ^ (n + 1 + 1) := by positivity
    linarith

/-- **The weight at the full distance**, with `L = 2 M`. -/
theorem weight_last_le {M : ℝ} (hM : L = 2 * M) :
    weight m L a θ m ≤ 1 / 2 * (7 * θ / M) ^ (2 * m + 1) := by
  have hy := h.ratio_pos
  have h1 := h.growth_last_le
  have h2 : (catalan m : ℝ) ≤ 4 ^ m := by
    clear * -
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      linarith [catalan_succ_le m]
  have h3 : 7 * θ / M = 14 * (θ / L) := by
    rw [hM]
    ring
  rw [h3, weight]
  calc 4 * (θ / L) ^ (2 * m + 1) * 10 ^ m * catalan m * growth m L a m ≤
      4 * (θ / L) ^ (2 * m + 1) * 10 ^ m * 4 ^ m * (7 / 4 * (49 / 10) ^ m) := by
        have := h.growth_pos m
        gcongr
    _ = _ := by
        rw [mul_pow, pow_succ (14 : ℝ), pow_mul (14 : ℝ), show (14 : ℝ) ^ 2 = 10 * 4 * (49 / 10) by
          norm_num, mul_pow, mul_pow]
        ring

end IsNear

end

end ArcWeight

end LGT
