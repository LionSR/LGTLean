/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound on walks which do not revisit a vertex

Let a step in either direction of time have weight `w`, and a step to any of
four spatial neighbours have weight `u`. Allow a walk to stop at any vertex.
Summing freely over the duration of a run in time gives a geometric series
when `4 u (1+w) / (1-w) < 1`.

One can do better by keeping track of the last two columns. Suppose that a
walk makes `n` consecutive steps in time and then goes to the next column.
A step back is impossible throughout the interval of `n+1` vertices just used.
Even if the walk returns to the first column outside this interval, a subsequent
run in time towards the interval must stop before reaching it.

`anisotropicWalk_le` proves a uniform estimate for `u ≤ (86/625) (1-w)`,
`999/1000 ≤ w ≤ 1`. It applies to any function satisfying the one-step
inequality, in particular the susceptibility in `IsingSelfAvoidance`.
This estimate for Section 1 of `docs/conjectures/z2_phase_diagram.md` belongs
with the walk expansion when that expansion moves to QICLean.
-/

open Finset

noncomputable section

namespace LGT.Ising

namespace WalkBound

variable {V : Type*} [AddCommGroup V] {A B : Finset V}
  {w b q : ℝ} {x y d : V}

/-- There is a forbidden vertex ahead at distance `k` with `b = w^k`.
The value zero is always available when discarding this information. -/
private def Barrier (w : ℝ) (A : Finset V) (x d : V) (b : ℝ) : Prop :=
  b = 0 ∨ ∃ k : ℕ, b = w ^ k ∧ x + k • d ∉ A

private theorem Barrier.le (hb : Barrier w A x d b) (hw : 0 ≤ w) (h1 : w ≤ 1) :
    b ≤ 1 := by
  rcases hb with rfl | ⟨k, rfl, _⟩
  · exact zero_le_one
  · exact pow_le_one₀ hw h1

private theorem Barrier.advance [DecidableEq V] (hb : Barrier w A x d b) (hx : x ∈ A) :
    ∃ b', b = w * b' ∧ Barrier w (A.erase x) (x + d) d b' := by
  rcases hb with rfl | ⟨_ | k, rfl, hk⟩
  · exact ⟨0, (mul_zero _).symm, .inl rfl⟩
  · simp [hx] at hk
  · refine ⟨_, pow_succ' w k, .inr ⟨k, rfl, ?_⟩⟩
    rw [add_assoc, add_comm d, ← succ_nsmul]
    exact fun h ↦ hk (mem_erase.mp h).2

/-- At the vertex `y` of a neighbouring column, record one of the following facts.

* No information is used.
* A forbidden vertex lies `j+1` steps behind `y`.
* The vertex `y` is forbidden, and the next vertex has a recorded bound.

The last parameter is the resulting deduction from the estimate on a vertical run. -/
private inductive Side (w : ℝ) (A : Finset V) (d : V) : V → ℝ → Prop
  | none (y : V) : Side w A d y 0
  | past (y : V) (j : ℕ) (h : y - (j + 1) • d ∉ A) : Side w A d y (50 * w ^ j)
  | hit (y : V) (q : ℝ) (h : y ∉ A) (next : Side w A d (y + d) q) :
      Side w A d y (248 * (1 - w) + w * q)

private theorem Side.mono (h : Side w A d y q) (hB : B ⊆ A) : Side w B d y q := by
  induction h with
  | none => exact .none _
  | past _ j hp => exact .past _ j (fun h ↦ hp (hB h))
  | hit _ _ hp _ ih => exact .hit _ _ (fun h ↦ hp (hB h)) ih

private theorem Side.le (h : Side w A d y q) (hw : 0 ≤ w) (h1 : w ≤ 1) :
    q ≤ 248 := by
  induction h with
  | none => norm_num
  | past _ j _ => linarith [pow_le_one₀ hw h1 (n := j)]
  | hit _ _ _ _ ih => nlinarith

/-- The deduction on moving towards the preceding run. Its last vertex
accounts for the boundary value `50 = 248 - 198`. -/
private theorem side_reverse (w : ℝ) {n : ℕ} (h : ∀ j ≤ n, y - j • d ∉ A) :
    Side w A (-d) (y - d) (248 - 198 * w ^ n) := by
  induction n generalizing y with
  | zero =>
    convert Side.past (d := -d) (w := w) (A := A) (y - d) 0 (by
      simpa [one_nsmul] using h 0 le_rfl) using 1
    norm_num
  | succ n ih =>
    have hp : y - d ∉ A := by simpa [one_nsmul] using h 1 (by omega)
    have h' : ∀ j ≤ n, y - d - j • d ∉ A := by
      intro j hj
      rw [sub_sub, add_comm, ← succ_nsmul]
      exact h (j + 1) (by omega)
    rw [show 248 - 198 * w ^ (n + 1) = 248 * (1 - w) + w * (248 - 198 * w ^ n) by
      rw [pow_succ]; ring]
    exact .hit _ _ hp (by simpa only [sub_eq_add_neg] using ih h')

/-- The saving from the old column either comes from the present step or is
passed on to the next step in time. When the present vertex is available, a
return to this column may still encounter a barrier going backwards. -/
private theorem Side.advance (h : Side w A d y q) (hw : 999 / 1000 ≤ w) (h1 : w ≤ 1) :
    ∃ r c : ℝ, Side w A d (y + d) r ∧ c ≤ 1804 ∧
      (y ∉ A ∨ ∃ b, Barrier w A y (-d) b ∧ c = 740 * b) ∧
      q ≤ w * r + 86 / 625 * (1 - w) * c := by
  have hw0 : 0 ≤ w := by linarith
  cases h with
  | none =>
    exact ⟨0, 0, .none _, by norm_num, .inr ⟨0, .inl rfl, by ring⟩, by simp⟩
  | past _ j hp =>
    have h' : y + d - (j + 1 + 1) • d ∉ A := by
      rw [succ_nsmul, add_sub_add_right_eq_sub]
      exact hp
    refine ⟨_, _, .past _ (j + 1) h', ?_, .inr ⟨w ^ (j + 1), .inr ⟨j + 1, rfl, ?_⟩, rfl⟩, ?_⟩
    · linarith [pow_le_one₀ hw0 h1 (n := j + 1)]
    · have hn : ∀ k : ℕ, k • (-d) = -(k • d) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [succ_nsmul, ih, succ_nsmul]; abel
      rwa [hn, ← sub_eq_add_neg]
    · rw [pow_succ]
      have h' : 0 ≤ (740 * (86 / 625) * w - 50 * (1 + w)) := by linarith
      linarith only [mul_nonneg (mul_nonneg (pow_nonneg hw0 j) (sub_nonneg.mpr h1)) h']
  | hit _ r hp hn =>
    exact ⟨r, 1804, hn, le_rfl, .inl hp, by linarith⟩

/-! ### The two numerical inequalities

We multiply all walk weights by `1-w`. A horizontal arrival after `n` steps in time
has bound `1804 + 196 w^n`, and a vertical arrival after `n` such steps has bound
`994 + 54 w^n`. From these bounds subtract `740 b` for a barrier ahead and,
in the vertical case, the quantity `q` recorded by `Side`.
-/

private theorem vertical_step {n : ℕ} {r c : ℝ} (hw : 999 / 1000 ≤ w) (h1 : w ≤ 1)
    (hq : q ≤ w * r + 86 / 625 * (1 - w) * c) :
    1 - w + w * (994 + 54 * w ^ (n + 1) - r - 740 * b) +
        86 / 625 * (1 - w) * (4 * (1804 + 196 * w ^ n) - c) ≤
      994 + 54 * w ^ n - q - 740 * (w * b) := by
  have hw0 : 0 ≤ w := by linarith
  have hd : 0 ≤ 54 * (1 + w) - 4 * (86 / 625) * 196 := by linarith
  rw [pow_succ]
  linarith only [hq, h1, mul_nonneg (mul_nonneg (pow_nonneg hw0 n) (sub_nonneg.mpr h1)) hd]

private theorem horizontal_step (n : ℕ) (b' : ℝ) (hw : 999 / 1000 ≤ w) (h1 : w ≤ 1) :
    1 - w + w * ((994 + 54 * w - 50 - 740 * b) +
        (994 + 54 * w - (248 - 198 * w ^ n) - 740 * b')) +
          86 / 625 * (1 - w) * (3 * 2000) ≤
      1804 + 196 * w ^ n - 740 * (w * b + w * b') := by
  have hw0 : 0 ≤ w := by linarith
  have hp := pow_le_one₀ hw0 h1 (n := n)
  nlinarith only [hw, h1, hp, mul_nonneg hw0 (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr h1) (pow_nonneg hw0 n)]

variable {ι : Type*} [Fintype ι] {t : V} {s : ι → V} {F : Finset V → V → ℝ}

/-- The two estimates needed when adding a vertex to the allowed set. -/
private structure Bounds (w : ℝ) (t : V) (s : ι → V) (F : Finset V → V → ℝ) (A : Finset V) :
    Prop where
  horizontal : ∀ (x d : V) (i : ι) (n : ℕ) (b b' : ℝ), (d = t ∨ d = -t) →
    (∀ j ≤ n, x + s i - j • d ∉ A) → Barrier w A x d b → Barrier w A x (-d) b' →
    F A x ≤ 1804 + 196 * w ^ n - 740 * (b + b')
  vertical : ∀ (x d : V) (i : ι) (n : ℕ) (q b : ℝ), (d = t ∨ d = -t) → 1 ≤ n →
    (∀ j : ℕ, 1 ≤ j → j ≤ n → x - j • d ∉ A) → Side w A d (x + s i) q →
    Barrier w A x d b → F A x ≤ 994 + 54 * w ^ n - q - 740 * b

private theorem sum_four_le (hι : Fintype.card ι = 4) {f : ι → ℝ} {a c : ℝ}
    (i : ι) (h : ∀ j, f j ≤ a) (hi : f i ≤ a - c) :
    ∑ j, f j ≤ 4 * a - c := by
  classical
  have h' : ∀ j, f j ≤ a - if j = i then c else 0 := by
    intro j
    split_ifs with hj
    · exact hj.symm ▸ hi
    · simpa using h j
  simpa [sum_sub_distrib, hι] using sum_le_sum (s := univ) (fun j _ ↦ h' j)

variable [DecidableEq V]

omit [Fintype ι] in
/-- At each spatial step the run just traversed becomes forbidden in the old column. -/
private theorem Bounds.turn (h : Bounds w t s F (A.erase x))
    (hs : ∀ i, ∃ j, s j = -s i) (hd : d = t ∨ d = -t) {n : ℕ}
    (hn : ∀ j : ℕ, 1 ≤ j → j ≤ n → x - j • d ∉ A) (i : ι)
    (hb : Barrier w A (x + s i) (-d) b) :
    F (A.erase x) (x + s i) ≤ 1804 + 196 * w ^ n - 740 * b := by
  obtain ⟨j, hj⟩ := hs i
  rw [← zero_add b]
  refine h.horizontal _ d j n 0 b hd ?_ (.inl rfl) ?_
  · rw [hj, add_neg_cancel_right]
    rintro (_ | k) hk
    · simp
    · exact fun hp ↦ hn _ (by omega) hk (mem_erase.mp hp).2
  · rcases hb with rfl | ⟨k, rfl, hk⟩
    · exact .inl rfl
    · exact .inr ⟨_, rfl, fun hp ↦ hk (mem_erase.mp hp).2⟩

omit [Fintype ι] in
private theorem Bounds.first (h : Bounds w t s F (A.erase x)) (i : ι)
    (hd : d = t ∨ d = -t) (hq : Side w (A.erase x) d (x + s i + d) q)
    (hb : Barrier w (A.erase x) (x + d) d b) :
    F (A.erase x) (x + d) ≤ 994 + 54 * w - q - 740 * b := by
  simpa only [pow_one] using h.vertical (x + d) d i 1 q b hd le_rfl (by
    intro j h1 h2
    rw [le_antisymm h2 h1, one_nsmul, add_sub_cancel_right]
    exact notMem_erase _ _) (by rwa [add_right_comm]) hb

private theorem bounds_of_step
    (hw : 999 / 1000 ≤ w) (h1 : w ≤ 1) (hι : Fintype.card ι = 4) (hs : ∀ i, ∃ j, s j = -s i)
    (h0 : ∀ B x, x ∉ B → F B x = 0)
    (hstep : ∀ B x d, (d = t ∨ d = -t) →
      F B x ≤ 1 - w + w * (F (B.erase x) (x + d) + F (B.erase x) (x - d)) +
        86 / 625 * (1 - w) * ∑ i, F (B.erase x) (x + s i))
    (A : Finset V) : Bounds w t s F A := by
  have hw0 : 0 ≤ w := by linarith
  have hu : 0 ≤ 86 / 625 * (1 - w) := by linarith
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    constructor
    · intro x d i n b b' hd hn hb hb'
      by_cases hx : x ∈ A
      swap
      · rw [h0 _ _ hx]
        linarith [hb.le hw0 h1, hb'.le hw0 h1, pow_nonneg hw0 n]
      have h := ih _ (erase_ssubset hx)
      have hy : x + s i ∉ A := by simpa using hn 0 (Nat.zero_le _)
      -- Immediate return is impossible. The other three columns are estimated freely.
      have hsum : ∑ j, F (A.erase x) (x + s j) ≤ 3 * 2000 := by
        have hfree : ∀ j, F (A.erase x) (x + s j) ≤ 2000 := fun j ↦ by
          have ht := h.turn hs hd (n := 0) (by intros; omega) j (.inl rfl)
          norm_num at ht
          exact ht
        have hz := h0 (A.erase x) (x + s i) (fun hp ↦ hy (mem_erase.mp hp).2)
        have hi : F (A.erase x) (x + s i) ≤ 2000 - 2000 := by linarith
        exact (sum_four_le hι i hfree hi).trans_eq (by norm_num)
      obtain ⟨a, rfl, ha⟩ := hb.advance hx
      obtain ⟨a', rfl, ha'⟩ := hb'.advance hx
      have hp : Side w (A.erase x) d (x + s i + d) 50 := by
        simpa using Side.past (A := A.erase x) (w := w) (d := d) (x + s i + d) 0 (by
          rw [zero_add, one_nsmul, add_sub_cancel_right]
          exact fun hp ↦ hy (mem_erase.mp hp).2)
      have hm := (side_reverse w hn).mono (erase_subset x A)
      have hd' : -d = t ∨ -d = -t := by rcases hd with rfl | rfl <;> simp
      have hf := h.first i hd hp ha
      have hg := h.first i hd' (by rw [← sub_eq_add_neg]; exact hm) ha'
      rw [← sub_eq_add_neg] at hg
      exact (hstep A x d hd).trans ((add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hf hg) hw0))
        (mul_le_mul_of_nonneg_left hsum hu)).trans (horizontal_step n a' hw h1))
    · intro x d i n q b hd hn1 hn hq hb
      by_cases hx : x ∈ A
      swap
      · rw [h0 _ _ hx]
        linarith [hb.le hw0 h1, hq.le hw0 h1, pow_nonneg hw0 n]
      have h := ih _ (erase_ssubset hx)
      obtain ⟨a, rfl, ha⟩ := hb.advance hx
      obtain ⟨r, c, hr, hc, hbar, hcost⟩ := hq.advance hw h1
      -- Only the return to column i needs an improvement on the four equal bounds.
      have hfree : ∀ j, F (A.erase x) (x + s j) ≤ 1804 + 196 * w ^ n := fun j ↦ by
        simpa using h.turn hs hd hn j (b := 0) (.inl rfl)
      have hi : F (A.erase x) (x + s i) ≤ 1804 + 196 * w ^ n - c := by
        rcases hbar with hy | ⟨b, hb, rfl⟩
        · rw [h0 _ _ (fun hp ↦ hy (mem_erase.mp hp).2)]
          linarith [pow_nonneg hw0 n]
        · exact h.turn hs hd hn i hb
      have hsum := sum_four_le hι i hfree hi
      have hforward := h.vertical (x + d) d i (n + 1) r a hd (by omega) (by
        rintro (_ | j) hj hj'
        · omega
        rw [succ_nsmul, add_sub_add_right_eq_sub]
        by_cases hj0 : j = 0
        · simp [hj0]
        · exact fun hp ↦ hn j (by omega) (by omega) (mem_erase.mp hp).2)
        (by rw [add_right_comm]; exact hr.mono (erase_subset _ _)) ha
      have hback : x - d ∉ A := by simpa [one_nsmul] using hn 1 le_rfl hn1
      have hl := hstep A x d hd
      rw [h0 (A.erase x) (x - d) (fun hp ↦ hback (mem_erase.mp hp).2), add_zero] at hl
      exact hl.trans ((add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hforward hw0))
        (mul_le_mul_of_nonneg_left hsum hu)).trans (vertical_step hw h1 hcost))

end WalkBound

open WalkBound

/-- A walk with two time directions, four spatial directions and no repeated
vertex has total weight at most `2100 / (1-w)` for `w < 1` in the indicated range.
The hypothesis is the corresponding local inequality, so this applies directly to
the Ising expansion in Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem anisotropicWalk_le {V ι : Type*} [AddCommGroup V] [DecidableEq V] [Fintype ι]
    {t : V} {s : ι → V} {w u : ℝ} {W : Finset V → V → ℝ}
    (hw : 999 / 1000 ≤ w) (h1 : w ≤ 1) (hu : u ≤ 86 / 625 * (1 - w))
    (hι : Fintype.card ι = 4) (hs : ∀ i, ∃ j, s j = -s i)
    (hW : ∀ A x, 0 ≤ W A x) (hzero : ∀ A x, x ∉ A → W A x = 0)
    (hrec : ∀ A x, W A x ≤ 1 + w * (W (A.erase x) (x + t) + W (A.erase x) (x - t)) +
      u * ∑ i, W (A.erase x) (x + s i))
    (A : Finset V) (x : V) : (1 - w) * W A x ≤ 2100 := by
  let F (B : Finset V) (y : V) := (1 - w) * W B y
  have h0 : ∀ B y, y ∉ B → F B y = 0 := fun B y hy ↦ by simp [F, hzero B y hy]
  have hstep : ∀ B y d, (d = t ∨ d = -t) →
      F B y ≤ 1 - w + w * (F (B.erase y) (y + d) + F (B.erase y) (y - d)) +
        86 / 625 * (1 - w) * ∑ i, F (B.erase y) (y + s i) := by
    intro B y d hd
    have H := (hrec B y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu
      (sum_nonneg fun _ _ ↦ hW _ _)))
    refine (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h1)).trans_eq ?_
    unfold F
    rw [← mul_sum]
    rcases hd with rfl | rfl <;> simp only [sub_eq_add_neg, neg_neg] <;> ring
  have h := bounds_of_step hw h1 hι hs h0 hstep (A.erase x)
  have hsum : ∑ i, F (A.erase x) (x + s i) ≤ 8000 := by
    have he : ∀ i, F (A.erase x) (x + s i) ≤ 2000 := fun i ↦ by
      have ht := h.turn hs (.inl rfl) (n := 0) (by intros; omega) i (.inl rfl)
      norm_num at ht
      exact ht
    refine (sum_le_sum (s := univ) (fun i _ ↦ he i)).trans_eq ?_
    norm_num [hι]
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hf := h.first i (.inl rfl) (.none _) (.inl rfl)
  have hg := h.first i (.inr rfl) (.none _) (.inl rfl)
  rw [← sub_eq_add_neg] at hg
  have hw0 : 0 ≤ w := by linarith
  refine (hstep A x t (.inl rfl)).trans ((add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hf hg) hw0))
    (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 86 / 625 * (1 - w)))).trans ?_)
  nlinarith [mul_le_of_le_one_left hw0 h1]

end LGT.Ising
