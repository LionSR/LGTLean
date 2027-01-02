/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Storage

/-!
# Prices for the elementary divisors at one prime

The entries `i` start at zero, so the cyclic order is `p^(i+1)`.
The input to the recursion is input minus storage multiplicity.
Prices are in base-`p` digits. The real variables allow averages over phases.

There are three descriptions of the number. At each depth one may count
unfilled digits in increasing order of length, or take the largest cumulative
shortfall over an initial interval. After summing in depth, one gets the
maximum value of the linear price functionals. At zero its meaning for
winding observations follows from the exact theorem without extra memory.

Only the zero-cost comparison is proved operationally here, in the
algebraic sense of `Stores`. A positive value is an arithmetic quantity.
-/

open Finset
noncomputable section

namespace LGT.Ribbons.Prices

/-- Two places are needed per unmatched input factor. Each spare shorter
factor fills one place. -/
def demand (b : ℝ) : ℝ := max b (2 * b)

/-- Discard the shortest length. -/
def tail (b : ℕ → ℝ) : ℕ → ℝ := fun i => b (i + 1)

/-- The largest initial shortfall, with the empty interval allowed. -/
def shortfall : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, b => max 0 (demand (b 0) + shortfall n (tail b))

/-- The sum of the unfilled lengths, in base-`p` digits. -/
def cost : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, b => shortfall (n + 1) b + cost n (tail b)

/-- At one depth, use all available factors of sufficient length before
using a shorter one. The last argument is the initial supply. -/
def unfilled : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, b, s => max 0 (demand (b 0) - s) +
      unfilled n (tail b) (max 0 (s - demand (b 0)))

variable {n : ℕ} {b : ℕ → ℝ}

theorem shortfall_nonneg (n : ℕ) (b : ℕ → ℝ) : 0 ≤ shortfall n b := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

theorem unfilled_eq (n : ℕ) (b : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    unfilled n b s = max 0 (shortfall n b - s) := by
  induction n generalizing b s with
  | zero => simp [shortfall, unfilled, hs]
  | succ n ih =>
    have hmax (x y : ℝ) : max x y - s = max (x - s) (y - s) := by
      simp only [sub_eq_add_neg, max_add]
    rw [unfilled, ih _ (le_max_left _ _), shortfall, hmax]
    have hn := shortfall_nonneg n (tail b)
    rcases le_total s (demand (b 0)) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_zero,
        max_eq_right hn,
        max_eq_right (by linarith : 0 - s ≤ demand (b 0) + shortfall n (tail b) - s),
        max_eq_right (by linarith)]
      ring
    rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_add,
      ← max_assoc, max_eq_left (by linarith : 0 - s ≤ 0)]
    congr 1
    ring

/-- The largest cumulative shortfall in an initial interval. -/
theorem shortfall_isGreatest (n : ℕ) (b : ℕ → ℝ) :
    IsGreatest {v | ∃ k ≤ n, ∑ i ∈ range k, demand (b i) = v} (shortfall n b) := by
  induction n generalizing b with
  | zero =>
    constructor
    · exact ⟨0, le_rfl, by simp [shortfall]⟩
    rintro v ⟨k, hk, rfl⟩
    simp [shortfall, Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    rw [shortfall]
    constructor
    · rcases le_total (demand (b 0) + shortfall n (tail b)) 0 with h | h
      · exact ⟨0, Nat.zero_le _, by rw [max_eq_left h]; simp⟩
      obtain ⟨k, hk, hv⟩ := (ih (tail b)).1
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      rw [sum_range_succ', max_eq_right h, ← hv, add_comm]
      rfl
    rintro v ⟨k, hk, rfl⟩
    cases k with
    | zero => rw [sum_range_zero]; exact le_max_left _ _
    | succ k =>
      rw [sum_range_succ', add_comm]
      exact le_max_of_le_right (add_le_add_right
        ((ih (tail b)).2 ⟨k, Nat.le_of_succ_le_succ hk, rfl⟩) _)

theorem cost_sum (n : ℕ) (b : ℕ → ℝ) :
    cost n b = ∑ i ∈ range n, shortfall (n - i) (fun j => b (j + i)) := by
  induction n generalizing b with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, ih, sum_range_succ', add_comm]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero, tail, Nat.add_assoc]

/-- The admissible prices, starting from an arbitrary previous height.
The factors `log p` are absorbed by using base-`p` digits. -/
def Allowed (n : ℕ) (u : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, z 0 = u ∧ ∀ i < n,
    0 ≤ z (i + 1) ∧ z (i + 1) ≤ z i + 1 ∧ z (i + 1) ≤ x i ∧ x i ≤ 2 * z (i + 1)

def prices (n : ℕ) (u : ℝ) (b : ℕ → ℝ) : Set ℝ :=
  {v | ∃ x, Allowed n u x ∧ ∑ i ∈ range n, x i * b i = v}

private def prepend (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => f i

private theorem prices_succ {u v : ℝ} :
    v ∈ prices (n + 1) u b ↔
      ∃ z x y : ℝ, 0 ≤ z ∧ z ≤ u + 1 ∧ z ≤ x ∧ x ≤ 2 * z ∧
        y ∈ prices n z (tail b) ∧ y + x * b 0 = v := by
  constructor
  · rintro ⟨x, ⟨z, rfl, hz⟩, rfl⟩
    obtain ⟨hz₀, hz₁, hl, hr⟩ := hz 0 (Nat.zero_lt_succ n)
    exact ⟨z 1, x 0, _, hz₀, hz₁, hl, hr,
      ⟨tail x, ⟨tail z, rfl, fun i hi => hz (i + 1) (Nat.succ_lt_succ hi)⟩, rfl⟩,
      (sum_range_succ' (fun i => x i * b i) n).symm⟩
  rintro ⟨z, x, _, hz₀, hz₁, hl, hr, ⟨f, ⟨g, rfl, hg⟩, rfl⟩, rfl⟩
  refine ⟨prepend x f, ⟨prepend u g, rfl, ?_⟩, ?_⟩
  · rintro (_ | i) hi
    · exact ⟨hz₀, hz₁, hl, hr⟩
    exact hg i (Nat.lt_of_succ_lt_succ hi)
  rw [sum_range_succ']
  rfl

private theorem one_price (t : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    IsGreatest {v | ∃ x, z ≤ x ∧ x ≤ 2 * z ∧ x * t = v} (z * demand t) := by
  rcases le_total t 0 with ht | ht
  · rw [demand, max_eq_left (show 2 * t ≤ t by linarith)]
    refine ⟨⟨z, le_rfl, by linarith, rfl⟩, ?_⟩
    rintro y ⟨x, hl, -, rfl⟩
    exact mul_le_mul_of_nonpos_right hl ht
  rw [demand, max_eq_right (show t ≤ 2 * t by linarith),
    show z * (2 * t) = 2 * z * t by ring]
  refine ⟨⟨2 * z, by linarith, le_rfl, rfl⟩, ?_⟩
  rintro y ⟨x, -, hr, rfl⟩
  exact mul_le_mul_of_nonneg_right hr ht

private theorem restart (v : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    IsGreatest {w | ∃ z, 0 ≤ z ∧ z ≤ u + 1 ∧ z * v = w}
      ((u + 1) * max 0 v) := by
  rcases le_total v 0 with hv | hv
  · rw [max_eq_left hv, mul_zero]
    refine ⟨⟨0, le_rfl, by linarith, zero_mul _⟩, ?_⟩
    rintro w ⟨z, hz, -, rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos hz hv
  rw [max_eq_right hv]
  refine ⟨⟨u + 1, by linarith, le_rfl, rfl⟩, ?_⟩
  rintro w ⟨z, -, hz, rfl⟩
  exact mul_le_mul_of_nonneg_right hz hv

/-- The extra value of starting at height `u` is exactly `u` times
the largest initial shortfall. In particular a maximizing price exists. -/
theorem dual_from (n : ℕ) (b : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    IsGreatest (prices n u b) (cost n b + u * shortfall n b) := by
  induction n generalizing b u with
  | zero =>
    simp only [cost, shortfall, mul_zero, add_zero]
    refine ⟨⟨fun _ => 0, ⟨fun _ => u, rfl, by simp⟩, sum_range_zero _⟩, ?_⟩
    rintro y ⟨x, -, rfl⟩
    simp
  | succ n ih =>
    rw [cost, shortfall]
    have h := restart (demand (b 0) + shortfall n (tail b)) hu
    constructor
    · obtain ⟨z, hz, hz', he⟩ := h.1
      obtain ⟨x, hl, hr, hx⟩ := (one_price (b 0) hz).1
      exact prices_succ.mpr ⟨z, x, _, hz, hz', hl, hr, (ih (tail b) hz).1, by
        rw [hx]; linarith⟩
    intro w hw
    obtain ⟨z, x, y, hz, hz', hl, hr, hy, rfl⟩ := prices_succ.mp hw
    have hu₁ := (one_price (b 0) hz).2 ⟨x, hl, hr, rfl⟩
    have hu₂ := (ih (tail b) hz).2 hy
    have hu₃ := h.2 ⟨z, hz, hz', rfl⟩
    linarith

/-- The total shortfall is the maximum over all admissible prices. -/
theorem dual (n : ℕ) (b : ℕ → ℝ) :
    IsGreatest (prices n 0 b) (cost n b) := by
  simpa only [zero_mul, add_zero] using dual_from n b (le_refl (0 : ℝ))

theorem cost_nonneg (n : ℕ) (b : ℕ → ℝ) : 0 ≤ cost n b := by
  rw [cost_sum]
  exact sum_nonneg fun _ _ => shortfall_nonneg _ _

/-- Zero price is equivalent to the absence of every elementary deficit. -/
theorem cost_eq_zero : cost n b = 0 ↔ ∀ i < n, b i ≤ 0 := by
  induction n generalizing b with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost]
    constructor
    · intro h
      have h₁ := shortfall_nonneg (n + 1) b
      have h₂ := cost_nonneg n (tail b)
      have ht := (ih (b := tail b)).mp (by linarith)
      rintro (_ | i) hi
      · have hb := le_max_right (0 : ℝ) (demand (b 0) + shortfall n (tail b))
        rw [shortfall] at h
        exact le_trans (le_max_left (b 0) (2 * b 0) : b 0 ≤ demand (b 0))
          (le_trans (le_add_of_nonneg_right (shortfall_nonneg n (tail b)))
            (le_trans hb (by linarith)))
      exact ht i (Nat.lt_of_succ_lt_succ hi)
    intro h
    have ht := (ih (b := tail b)).mpr (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    have hz : shortfall n (tail b) = 0 := by
      cases n with
      | zero => rfl
      | succ k =>
        rw [cost] at ht
        linarith [shortfall_nonneg (k + 1) (tail b), cost_nonneg k (tail (tail b))]
    have h₀ := h 0 (Nat.zero_lt_succ n)
    rw [ht, add_zero, shortfall, hz, add_zero, max_eq_left]
    exact max_le h₀ (by linarith)

/-- The subadditivity that allows joint storage of two stacks to be cheaper. -/
theorem subadditive (n : ℕ) (b c : ℕ → ℝ) :
    cost n (fun i => b i + c i) ≤ cost n b + cost n c := by
  obtain ⟨x, hx, h⟩ := (dual n (fun i => b i + c i)).1
  rw [← h]
  simp only [mul_add, sum_add_distrib]
  exact add_le_add ((dual n b).2 ⟨x, hx, rfl⟩) ((dual n c).2 ⟨x, hx, rfl⟩)

/-- Cost of taking an intermediate storage group. -/
theorem triangle (n : ℕ) (a b c : ℕ → ℝ) :
    cost n (fun i => c i - a i) ≤
    cost n (fun i => b i - a i) + cost n (fun i => c i - b i) := by
  refine le_trans (le_of_eq ?_) (subadditive n (fun i => b i - a i) (fun i => c i - b i))
  congr 1
  funext i
  ring

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The multiplicity difference for factors of order `p^(k+1)`. -/
def difference (A : Factors G) (B : Factors H) (p k : ℕ) : ℝ :=
  (B.mult p k : ℝ) - A.mult p k

variable [Fintype G] [Fintype H] [DecidableEq (Double G)] [DecidableEq (Double H)]

theorem stores_iff_free (A : Factors G) (B : Factors H) :
    Stores G H ↔ ∀ p, Nat.Prime p → ∀ n, cost n (difference A B p) = 0 := by
  rw [stores_iff_mult_le A B]
  simp only [cost_eq_zero, difference, sub_nonpos, Nat.cast_le]
  exact ⟨fun h p hp _ i _ => h p hp i, fun h p hp k => h p hp _ k (Nat.lt_succ_self k)⟩

/-- The arithmetic criterion needs only primes and lengths in the input.
The upper cutoff here is a convenient finite bound on all of its lengths. -/
theorem stores_iff_free_finite (A : Factors G) (B : Factors H) :
    Stores G H ↔ ∀ i : B.ι,
      cost (∑ j, (B.k j + 1)) (difference A B (B.p i)) = 0 := by
  refine ⟨fun h i => (stores_iff_free A B).mp h _ (B.prime i) _, fun h => ?_⟩
  rw [stores_iff_mult_le A B]
  intro p _ k
  by_cases hb : B.mult p k = 0
  · rw [hb]
    exact Nat.zero_le _
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨-, hp, hk⟩ := mem_filter.mp hi
  have hh : k < ∑ j, (B.k j + 1) := by
    rw [← hk]
    exact single_le_sum (f := fun j => B.k j + 1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have he := cost_eq_zero.mp (h i) k hh
  simpa only [difference, hp, sub_nonpos, Nat.cast_le] using he

end LGT.Ribbons.Prices
