/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Storage

/-!
# A cost function on multiplicities of elementary divisors

Fix a prime `p`. For finite abelian groups `H` (to be stored) and `G` (the storage), let `b i` be
the number of cyclic factors of order `p^(i+1)` of `H` minus that of `G`. This file studies a
function `cost n b` of finitely many real numbers `b 0, …, b (n-1)`. Put `demand t = max t (2t)`,
so that a missing factor counts twice and a spare one once, and

    shortfall n b = max over k ≤ n of ∑ i < k, demand (b i),
    cost n b = ∑ i < n, shortfall (n - i) (b i, b (i+1), …).

The same number is the maximum of a linear functional: call `x` admissible if there are heights
`z 0 = 0, z 1, …` with `0 ≤ z (i+1) ≤ z i + 1` and `z (i+1) ≤ x i ≤ 2 z (i+1)`. Then

    cost n b = max over admissible x of ∑ i < n, x i · b i.

It follows that `cost` is subadditive and satisfies a triangle inequality for three groups. It is
nonnegative, and zero if and only if `b i ≤ 0` for all `i < n`. By the theorem on `Stores`, the
storage `G` carries the winding observables of `H` if and only if the cost is zero for all primes
and all `n`.

Real arguments allow averages. A positive value of the cost is an arithmetic quantity here; no
statement on the additional memory needed to store `H` is proved.

The maximum formula is proved by induction on `n`, with an arbitrary initial height `z 0 = u ≥ 0`:
the maximum is then `cost n b + u · shortfall n b`.

## Main definitions

* `LGT.Ribbons.Prices.demand`, `LGT.Ribbons.Prices.shortfall`, `LGT.Ribbons.Prices.cost`,
  `LGT.Ribbons.Prices.unfilled`, `LGT.Ribbons.Prices.Allowed`, `LGT.Ribbons.Prices.prices`.

## Main results

* `LGT.Ribbons.Prices.dual`: the maximum formula.
* `LGT.Ribbons.Prices.subadditive`, `LGT.Ribbons.Prices.triangle`,
  `LGT.Ribbons.Prices.cost_eq_zero`.
* `LGT.Ribbons.Prices.stores_iff_free`, `LGT.Ribbons.Prices.stores_iff_free_finite`: zero cost and
  `Stores`.
-/

open Finset
noncomputable section

namespace LGT.Ribbons.Prices

/-- `max b (2b)`: twice a positive number, and a nonpositive number itself. -/
def demand (b : ℝ) : ℝ := max b (2 * b)

/-- The sequence without its first term. -/
def tail (b : ℕ → ℝ) : ℕ → ℝ := fun i => b (i + 1)

/-- The maximum over `k ≤ n` of `∑ i < k, demand (b i)`, defined by recursion; the empty sum makes
it nonnegative. -/
def shortfall : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, b => max 0 (demand (b 0) + shortfall n (tail b))

/-- The sum over `i < n` of the `shortfall` of the sequence `b i, …, b (n-1)`. -/
def cost : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, b => shortfall (n + 1) b + cost n (tail b)

/-- Run through the demands of `b 0, …, b (n-1)` with an initial supply `s`. Each demand is met
from the supply as far as possible, and a negative demand adds to it. The value is the total
amount that could not be met. -/
def unfilled : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, b, s => max 0 (demand (b 0) - s) +
      unfilled n (tail b) (max 0 (s - demand (b 0)))

variable {n : ℕ} {b : ℕ → ℝ}

/-- `shortfall` is nonnegative. -/
theorem shortfall_nonneg (n : ℕ) (b : ℕ → ℝ) : 0 ≤ shortfall n b := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

/-- For an initial supply `s ≥ 0`, the total unmet demand is `max 0 (shortfall n b - s)`. -/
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

/-- `shortfall n b` is the largest of the sums `∑ i < k, demand (b i)`, `k ≤ n`. -/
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

/-- `cost n b = ∑ i < n, shortfall (n - i) (b i, b (i+1), …)`. -/
theorem cost_sum (n : ℕ) (b : ℕ → ℝ) :
    cost n b = ∑ i ∈ range n, shortfall (n - i) (fun j => b (j + i)) := by
  induction n generalizing b with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, ih, sum_range_succ', add_comm]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero, tail, Nat.add_assoc]

/-- The coefficients `x 0, …, x (n-1)` are admissible for the initial height `u`: there are
heights `z 0 = u, z 1, …` with `0 ≤ z (i+1) ≤ z i + 1` and `z (i+1) ≤ x i ≤ 2 z (i+1)` for
`i < n`. -/
def Allowed (n : ℕ) (u : ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, z 0 = u ∧ ∀ i < n,
    0 ≤ z (i + 1) ∧ z (i + 1) ≤ z i + 1 ∧ z (i + 1) ≤ x i ∧ x i ≤ 2 * z (i + 1)

/-- The set of values `∑ i < n, x i · b i` over the admissible coefficients `x`. -/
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

/-- For an initial height `u ≥ 0`, the maximum of `∑ i < n, x i · b i` over the admissible `x` is
attained and equals `cost n b + u · shortfall n b`. -/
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

/-- `cost n b` is the maximum of `∑ i < n, x i · b i` over the admissible `x` for the initial
height `0`. -/
theorem dual (n : ℕ) (b : ℕ → ℝ) :
    IsGreatest (prices n 0 b) (cost n b) := by
  simpa only [zero_mul, add_zero] using dual_from n b (le_refl (0 : ℝ))

/-- The cost is nonnegative. -/
theorem cost_nonneg (n : ℕ) (b : ℕ → ℝ) : 0 ≤ cost n b := by
  rw [cost_sum]
  exact sum_nonneg fun _ _ => shortfall_nonneg _ _

/-- The cost is zero if and only if `b i ≤ 0` for all `i < n`. -/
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

/-- `cost n (b + c) ≤ cost n b + cost n c`. -/
theorem subadditive (n : ℕ) (b c : ℕ → ℝ) :
    cost n (fun i => b i + c i) ≤ cost n b + cost n c := by
  obtain ⟨x, hx, h⟩ := (dual n (fun i => b i + c i)).1
  rw [← h]
  simp only [mul_add, sum_add_distrib]
  exact add_le_add ((dual n b).2 ⟨x, hx, rfl⟩) ((dual n c).2 ⟨x, hx, rfl⟩)

/-- `cost n (c - a) ≤ cost n (b - a) + cost n (c - b)`. -/
theorem triangle (n : ℕ) (a b c : ℕ → ℝ) :
    cost n (fun i => c i - a i) ≤
    cost n (fun i => b i - a i) + cost n (fun i => c i - b i) := by
  refine le_trans (le_of_eq ?_) (subadditive n (fun i => b i - a i) (fun i => c i - b i))
  congr 1
  funext i
  ring

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The number of cyclic factors of order `p^(k+1)` of `H` minus that of `G`. -/
def difference (A : Factors G) (B : Factors H) (p k : ℕ) : ℝ :=
  (B.mult p k : ℝ) - A.mult p k

variable [Fintype G] [Fintype H] [DecidableEq (Double G)] [DecidableEq (Double H)]

/-- `Stores G H` holds if and only if the cost of the multiplicity differences is zero for every
prime `p` and every `n`. -/
theorem stores_iff_free (A : Factors G) (B : Factors H) :
    Stores G H ↔ ∀ p, Nat.Prime p → ∀ n, cost n (difference A B p) = 0 := by
  rw [stores_iff_mult_le A B]
  simp only [cost_eq_zero, difference, sub_nonpos, Nat.cast_le]
  exact ⟨fun h p hp _ i _ => h p hp i, fun h p hp k => h p hp _ k (Nat.lt_succ_self k)⟩

/-- In `stores_iff_free` it suffices to consider the primes of the cyclic factors of `H` and one
length `n`, the sum of all their exponents. -/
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
