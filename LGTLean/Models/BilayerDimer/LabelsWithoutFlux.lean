/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.LabelSets

/-!
# Without flux the chiral subcharges do not show the fragmentation

For the bilayer dimer model of arXiv:2011.10055v1 on a cylinder with open ends and even
circumference `2 r`, at the flux `W = 0`:

* For every `σ < 1` there is a `c > 0` such that for every length some set of states with `W = 0`
  and given values of all chiral subcharges `Q_φ` has at least the part `c σ ^ X` of the states
  with `W = 0` (`exists_large_label_set`). So these sets are **not** exponentially small, and the
  condition on the flux in `exists_card_labels_le` cannot be left out.
* For `2 r ≥ 4` some such set contains at least `c τ ^ X` fragments, with `τ > 1`
  (`exists_many_fragments`), since every fragment is exponentially small.

The source claims that the sets with given `Q_φ` are exponentially small at finite flux only
(`main.tex`, line 506). For `W = 0` it finds no such suppression, and concludes that the
fragmentation is weak (line 503). The first statement here agrees with the finding for the labels.
The second one shows why the conclusion on the fragments does not follow. It is not shown that one
set of labels dominates.

**Proof.** Most of the states can be compared with those that return to the chirality `0` at the end
of every block of a fixed length `L`, up to a factor of the order of `L ^ 3` for every block. For
these the chiralities are bounded, so that the number of different labels is only a polynomial in
the length.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-! ### States in a strip -/

/-- The chirality at the height `0` stays between `-b` and `b`. -/
def InStrip (b : ℕ) (q : List (Col r)) : Prop := ∀ k, |pathShift false (q.take k)| ≤ b

omit [NeZero r] in
theorem InStrip.append {b : ℕ} {p q : List (Col r)} (hp : InStrip b p) (hq : InStrip b q)
    (he : Even p.length) (h0 : pathShift false p = 0) : InStrip b (p ++ q) := by
  intro k
  rw [List.take_append]
  rcases le_total k p.length with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
    exact hp k
  · rw [List.take_of_length_le h, pathShift_append, xor_even he, h0, zero_add]
    exact hq _

open Classical in
/-- The number of states without flux in a strip. -/
noncomputable def stripCount (r : ℕ) [NeZero r] (b X : ℕ) : ℕ :=
  #{q ∈ paths X (noMask : Mask r) | endMask noMask q = noMask ∧ pathShift false q = 0 ∧ InStrip b q}

theorem fluxCount_le_stripCount (L : ℕ) : fluxCount r L 0 ≤ stripCount r L L := by
  classical
  refine card_le_card fun q hq ↦ ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
  refine mem_filter.2 (And.intro h1 (And.intro h2 (And.intro h3 fun k ↦ ?_)))
  refine (abs_pathShift_le _ _).trans ?_
  have h4 := (mem_paths.1 h1).1
  have h5 : (q.take k).length ≤ L := by
    rw [List.length_take, h4]
    exact min_le_right _ _
  exact_mod_cast h5

theorem stripCount_mul_le (b : ℕ) {X : ℕ} (hX : Even X) (X' : ℕ) :
    stripCount r b X * stripCount r b X' ≤ stripCount r b (X + X') := by
  classical
  rw [stripCount, stripCount, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ p.1 ++ p.2) (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1, h3, h4, h5⟩ := mem_filter.1 h1
    obtain ⟨h2, h6, h7, h8⟩ := mem_filter.1 h2
    obtain ⟨a1, a2⟩ := mem_paths.1 h1
    obtain ⟨a3, a4⟩ := mem_paths.1 h2
    refine mem_filter.2 (And.intro (mem_paths_of ?_ ?_) (And.intro ?_ (And.intro ?_ ?_)))
    · rw [List.length_append, a1, a3]
    · rw [isPath_append, h3]
      exact And.intro a2 a4
    · rw [endMask_append, h3, h6]
    · rw [pathShift_append, a1, xor_even hX, h4, h7, add_zero]
    · exact h5.append h8 (by rwa [a1]) h4
  · have h1 := (mem_paths.1 (mem_filter.1 (mem_product.1 hp).1).1).1
    have h2 := (mem_paths.1 (mem_filter.1 (mem_product.1 hp').1).1).1
    have h3 := List.append_inj h (h1.trans h2.symm)
    exact Prod.ext h3.1 h3.2

theorem one_le_stripCount (b P : ℕ) : 1 ≤ stripCount r b P := by
  classical
  refine card_pos.2 ⟨List.replicate P fullCol, mem_filter.2 (And.intro
    (mem_paths_of (List.length_replicate ..) (isPath_replicate P).1)
    (And.intro (isPath_replicate P).2 (And.intro (pathShift_replicate false P) fun k ↦ ?_)))⟩
  rw [List.take_replicate, pathShift_replicate, abs_zero]
  exact Int.natCast_nonneg b

/-- Blocks without flux, and a rest, stay in a strip. -/
theorem pow_fluxCount_le_stripCount {L : ℕ} (hL : Even L) (n P : ℕ) :
    fluxCount r L 0 ^ n ≤ stripCount r L (L * n + P) := by
  induction n with
  | zero => simpa using one_le_stripCount L P
  | succ n ih =>
    calc _ = fluxCount r L 0 * fluxCount r L 0 ^ n := pow_succ' _ _
      _ ≤ stripCount r L L * stripCount r L (L * n + P) :=
          Nat.mul_le_mul (fluxCount_le_stripCount L) ih
      _ ≤ stripCount r L (L + (L * n + P)) := stripCount_mul_le L hL _
      _ = _ := by congr 1; ring

/-! ### The labels of the states in a strip -/

omit [NeZero r] in
theorem colsFrom_take (s : Occupation (2 * r)) (x k n : ℕ) (h : k ≤ n) :
    (colsFrom s x n).take k = colsFrom s x k := by
  induction n generalizing x k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    rcases k with _ | k
    · rfl
    · rw [colsFrom, colsFrom, List.take_succ_cons, ih (x + 1) k (by omega)]

/-- The chirality at all heights, for a state in a strip. -/
theorem abs_chirality_strip_le {X b : ℕ} {s : Occupation (2 * r)} (hs : IsState X s)
    (hb : InStrip b (colsFrom s 0 X)) {x : ℕ} (hx : x < X) (y : ZMod (2 * r)) :
    |chirality s x y| ≤ b + 2 * r := by
  have h0 : |chirality s x 0| ≤ b := by
    have := hb x
    rwa [colsFrom_take s 0 x X hx.le, pathShift_colsFrom hs hx.le] at this
  have h1 (k : ℕ) : |chirality s x (k : ZMod (2 * r)) - chirality s x 0| ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := hs.abs_step_le hx (k : ZMod (2 * r))
      rw [Nat.cast_succ]
      push_cast
      rw [abs_le] at ih h2 ⊢
      constructor <;> linarith [ih.1, ih.2, h2.1, h2.2]
  have h2 := h1 y.val
  rw [ZMod.natCast_zmod_val] at h2
  have h3 := y.val_lt
  rw [abs_le] at h0 h2 ⊢
  constructor <;> omega

theorem subcharge_eq_zero_of_strip {X b : ℕ} {s : Occupation (2 * r)} (hs : IsState X s)
    (hb : InStrip b (colsFrom s 0 X)) {φ : ℤ}
    (hφ : φ ∉ Icc (-((b + 2 * r : ℕ) : ℤ)) (b + 2 * r : ℕ)) :
    subcharge X s φ = 0 := by
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ ?_
  have h : chirality s x y ≠ φ := by
    rintro rfl
    have := abs_le.1 (abs_chirality_strip_le hs hb (mem_range.1 hx) y)
    exact hφ (mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩)
  simp [h]

theorem abs_subcharge_le {X : ℕ} {s : Occupation (2 * r)} (hs : IsState X s) (φ : ℤ) :
    |subcharge X s φ| ≤ ((2 * r * X : ℕ) : ℤ) := by
  calc _ ≤ ∑ x ∈ range X, ∑ _y : ZMod (2 * r), (1 : ℤ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_))
        have h1 : ((s.h x y : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h_le_one hs x y
        rw [abs_mul, abs_mul, abs_sgn, one_mul, Nat.abs_cast]
        split_ifs <;> simp [h1]
    _ = _ := by
        have : Fintype.card (ZMod (2 * r)) = 2 * r := ZMod.card _
        simp [this]
        ring

/-- The number of labels that are possible in a strip. -/
def labelNumber (r b X : ℕ) : ℕ := (4 * r * X + 1) ^ (2 * (b + 2 * r) + 1)

open Classical in
/-- **Some set of labels has many of the states in the strip.** -/
theorem exists_label_set_of_strip (b X : ℕ) : ∃ s₀ : State X (2 * r), flux X s₀.val 0 = 0 ∧
    stripCount r b X ≤ labelNumber r b X * #{s : State X (2 * r) |
      flux X s.val 0 = flux X s₀.val 0 ∧ ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} := by
  let J : Finset ℤ := Icc (-((b + 2 * r : ℕ) : ℤ)) (b + 2 * r : ℕ)
  let R : Finset ℤ := Icc (-((2 * r * X : ℕ) : ℤ)) (2 * r * X : ℕ)
  let S : Finset (State X (2 * r)) :=
    {s | flux X s.val 0 = 0 ∧ InStrip b (colsFrom s.val 0 X)}
  let f : State X (2 * r) → J → ℤ := fun s φ ↦ subcharge X s.val φ
  have hS : #S = stripCount r b X := by
    refine card_bij (fun s _ ↦ colsFrom s.val 0 X) (fun s hs ↦ ?_) (fun s _ s' _ h ↦
      colsFrom_injective h) fun q hq ↦ ?_
    · have h1 := mem_filter.1 ((stateEquiv X) s).property
      obtain ⟨h2, h3⟩ := (mem_filter.1 hs).2
      refine mem_filter.2 (And.intro h1.1 (And.intro h1.2 (And.intro ?_ h3)))
      rw [pathShift_colsOf s.property, h2]
    · obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
      obtain ⟨s, hs⟩ := (stateEquiv X).surjective ⟨q, mem_filter.2 (And.intro h1 h2)⟩
      have hs' : colsFrom s.val 0 X = q := congrArg Subtype.val hs
      refine ⟨s, mem_filter.2 (And.intro (mem_univ _) (And.intro ?_ ?_)), hs'⟩
      · rw [← pathShift_colsOf s.property, hs', h3]
      · rwa [hs']
  have hne : S.Nonempty := card_pos.1 (by rw [hS]; exact one_le_stripCount b X)
  have hf : ∀ s ∈ S, f s ∈ Fintype.piFinset fun _ : J ↦ R := fun s _ ↦
    Fintype.mem_piFinset.2 fun φ ↦ mem_Icc.2 (abs_le.1 (abs_subcharge_le s.property φ))
  have hcard : #(Fintype.piFinset fun _ : J ↦ R) = labelNumber r b X := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc,
      Int.card_Icc, labelNumber]
    congr 1
    · have : 4 * r * X = 2 * (2 * r * X) := by ring
      omega
    · omega
  -- the set of labels with the largest number of states
  obtain ⟨s₀, hs₀, hmax⟩ := exists_max_image S (fun s ↦ #{s' ∈ S | f s' = f s}) hne
  obtain ⟨h1, h2⟩ := (mem_filter.1 hs₀).2
  refine ⟨s₀, h1, ?_⟩
  have h3 : #S ≤ labelNumber r b X * #{s' ∈ S | f s' = f s₀} := by
    rw [card_eq_sum_card_fiberwise hf, ← hcard]
    refine (sum_le_card_nsmul _ _ (#{s' ∈ S | f s' = f s₀}) fun g _ ↦ ?_).trans_eq
      (smul_eq_mul _ _)
    by_cases hg : ∃ s ∈ S, f s = g
    · obtain ⟨s, hs, rfl⟩ := hg
      exact hmax s hs
    · have : ({s ∈ S | f s = g} : Finset _) = ∅ :=
        filter_eq_empty_iff.2 fun s hs h ↦ hg ⟨s, hs, h⟩
      rw [this, card_empty]
      exact Nat.zero_le _
  rw [← hS]
  refine h3.trans (Nat.mul_le_mul_left _ (card_le_card fun s hs ↦ ?_))
  obtain ⟨h4, h5⟩ := mem_filter.1 hs
  obtain ⟨h6, h7⟩ := (mem_filter.1 h4).2
  refine mem_filter.2 (And.intro (mem_univ _) (And.intro (h6.trans h1.symm) fun φ ↦ ?_))
  by_cases hφ : φ ∈ J
  · exact congrFun h5 ⟨φ, hφ⟩
  · rw [subcharge_eq_zero_of_strip s.property h7 hφ, subcharge_eq_zero_of_strip s₀.property h2 hφ]

/-! ### The comparison with all states -/

/-- A power of the length times an exponentially small factor is bounded. -/
theorem exists_pow_mul_pow_le {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (a d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, ((a * X + 1 : ℕ) : ℝ) ^ d * σ ^ X ≤ C := by
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d
    (by rwa [abs_of_pos h0])).bddAbove_range
  have hM1 : σ ≤ M := by simpa using hM ⟨1, rfl⟩
  have hM0 : 0 < M := h0.trans_le hM1
  refine ⟨(a + 1 : ℝ) ^ d * (M / σ), by positivity, fun X ↦ ?_⟩
  have h := hM ⟨X + 1, rfl⟩
  simp only at h
  have h2 : ((a * X + 1 : ℕ) : ℝ) ≤ (a + 1) * ((X + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) X]
  calc _ ≤ ((a + 1) * ((X + 1 : ℕ) : ℝ)) ^ d * σ ^ X := by gcongr
    _ = (a + 1 : ℝ) ^ d * ((((X + 1 : ℕ) : ℝ) ^ d * σ ^ (X + 1)) / σ) := by
        rw [mul_pow, pow_succ]
        field_simp
    _ ≤ _ := by gcongr

/-- The number of all states is at most a power for the blocks, with a small loss. -/
theorem exists_strip_length {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : ∃ (L : ℕ) (D : ℝ), 0 < D ∧
    ∀ X, σ ^ X * Fintype.card (State X (2 * r)) ≤ D * stripCount r L X := by
  obtain ⟨A, hA⟩ := exists_card_state_le_sector r
  obtain ⟨C, τ, hC, hτ0, hτ1, hτ⟩ := exists_poly_mul_pow_le h0 h1
  set K : ℝ := (openBound r 1 : ℝ)
  -- the length of the blocks
  obtain ⟨L, hLe, hLM, hL⟩ := exists_block_length hτ0 hτ1 (K * A * C)
    (2 * closingLength r + 1)
  have hL0 : 0 < L := by omega
  have hloss : K * A * ((L : ℝ) + 1) ^ 3 * σ ^ L ≤ 1 := by
    calc _ = K * A * (((L : ℝ) + 1) ^ 3 * σ ^ L) := by ring
      _ ≤ K * A * (C * τ ^ L) := mul_le_mul_of_nonneg_left (hτ L) (by positivity)
      _ = K * A * C * 1 * τ ^ L := by ring
      _ ≤ K * A * C * (2 * L + 1) * τ ^ L := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) L]
      _ ≤ 1 := hL
  have hblock : (Fintype.card (State L (2 * r)) : ℝ) ≤
      A * ((L : ℝ) + 1) ^ 3 * fluxCount r L 0 := by
    have h2 : #(sector (r := r) L) ≤ fluxCount r L 0 := by
      rw [← card_flux_eq]
      exact card_le_card fun s hs ↦ mem_filter.2
        (And.intro (mem_univ _) (congrArg Prod.fst (mem_filter.1 hs).2))
    exact_mod_cast (hA L).trans (Nat.mul_le_mul_left _ h2)
  let D : ℝ := ∑ P ∈ range L, (pathBound r P : ℝ) + 1
  refine ⟨L, D, by positivity, fun X ↦ ?_⟩
  have hX := Nat.div_add_mod X L
  have hP := Nat.mod_lt X hL0
  set n := X / L
  set P := X % L
  have hw : WeightLE 1 1 := ⟨one_ne_zero, le_rfl, by simp, le_rfl⟩
  have hup := stateSum_blocks_le (r := r) hw hLe (by omega) n P
  rw [stateSum_one, stateSum_one, ← card_state, ← card_state, hX, one_pow, mul_one] at hup
  have hup' : (Fintype.card (State X (2 * r)) : ℝ) ≤
      (K * Fintype.card (State L (2 * r))) ^ n * pathBound r P := by exact_mod_cast hup
  have hD : (pathBound r P : ℝ) ≤ D := by
    have := single_le_sum (f := fun P ↦ (pathBound r P : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (mem_range.2 hP)
    simp only [D]
    linarith
  have hstrip : ((fluxCount r L 0 : ℝ)) ^ n ≤ stripCount r L X := by
    have := pow_fluxCount_le_stripCount (r := r) hLe n P
    rw [hX] at this
    exact_mod_cast this
  have hσX : σ ^ X ≤ (σ ^ L) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one h0.le h1.le (Nat.mul_div_le X L)
  calc σ ^ X * Fintype.card (State X (2 * r))
      ≤ (σ ^ L) ^ n * ((K * (A * ((L : ℝ) + 1) ^ 3 * fluxCount r L 0)) ^ n * D) := by
        refine mul_le_mul hσX (hup'.trans ?_) (Nat.cast_nonneg _) (by positivity)
        gcongr
    _ = (K * A * ((L : ℝ) + 1) ^ 3 * σ ^ L) ^ n * ((fluxCount r L 0 : ℝ) ^ n * D) := by
        simp only [mul_pow]
        ring
    _ ≤ 1 * (stripCount r L X * D) := by
        gcongr
        exact pow_le_one₀ (by positivity) hloss
    _ = _ := by ring

open Classical in
/-- **Without flux the sets with given chiral subcharges are not exponentially small.** For every
`σ < 1`, some set of states with `W = 0` and given values of all `Q_φ` has at least the part
`c σ ^ X` of the states with `W = 0`. -/
theorem exists_large_label_set (r : ℕ) [NeZero r] {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, ∃ s₀ : State X (2 * r), flux X s₀.val 0 = 0 ∧
      c * σ ^ X * #{s : State X (2 * r) | flux X s.val 0 = 0} ≤
        #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
          ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} := by
  -- one half of the loss for the blocks, the other for the number of labels
  have hσ0 : 0 < √σ := Real.sqrt_pos.2 h0
  have hσ1 : √σ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using h1
  obtain ⟨L, D, hD, h2⟩ := exists_strip_length (r := r) hσ0 hσ1
  obtain ⟨C, hC, h3⟩ := exists_pow_mul_pow_le hσ0 hσ1 (4 * r) (2 * (L + 2 * r) + 1)
  refine ⟨(D * C)⁻¹, by positivity, fun X ↦ ?_⟩
  obtain ⟨s₀, h4, h5⟩ := exists_label_set_of_strip (r := r) L X
  refine ⟨s₀, h4, ?_⟩
  generalize #{s : State X (2 * r) | flux X s.val 0 = flux X s₀.val 0 ∧
    ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ} = N at h5 ⊢
  have h6 : (#{s : State X (2 * r) | flux X s.val 0 = 0} : ℝ) ≤
      Fintype.card (State X (2 * r)) := by exact_mod_cast card_le_univ _
  have h7 : (stripCount r L X : ℝ) ≤
      ((4 * r * X + 1 : ℕ) : ℝ) ^ (2 * (L + 2 * r) + 1) * N := by exact_mod_cast h5
  have h8 : σ ^ X = √σ ^ X * √σ ^ X := by rw [← mul_pow, Real.mul_self_sqrt h0.le]
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), h8]
  calc √σ ^ X * √σ ^ X * (#{s : State X (2 * r) | flux X s.val 0 = 0} : ℝ)
      ≤ √σ ^ X * (√σ ^ X * Fintype.card (State X (2 * r))) := by
        rw [mul_assoc]
        gcongr
    _ ≤ √σ ^ X * (D * (((4 * r * X + 1 : ℕ) : ℝ) ^ (2 * (L + 2 * r) + 1) * N)) := by
        exact mul_le_mul_of_nonneg_left
          ((h2 X).trans (mul_le_mul_of_nonneg_left h7 hD.le)) (by positivity)
    _ = D * (((4 * r * X + 1 : ℕ) : ℝ) ^ (2 * (L + 2 * r) + 1) * √σ ^ X) * N := by ring
    _ ≤ D * C * N := by gcongr; exact h3 X

open Classical in
/-- **One set of labels contains exponentially many fragments**, without flux and for every even
circumference `2 r ≥ 4`: there are `c τ ^ X` states with `W = 0` and the same values of all `Q_φ`,
no two of which are connected by flips. -/
theorem exists_many_fragments (hr : 2 ≤ r) : ∃ c τ : ℝ, 0 < c ∧ 1 < τ ∧ ∀ X : ℕ,
    ∃ T : Finset (State X (2 * r)), c * τ ^ X ≤ #T ∧
      (∀ s ∈ T, flux X s.val 0 = 0) ∧
      (∀ s ∈ T, ∀ s' ∈ T, subcharge X s.val = subcharge X s'.val) ∧
      ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → ¬ Connected X s s' := by
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_fragment_le_flux_zero hr
  let σ : ℝ := (1 + ρ) / 2
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσρ : ρ < σ := by simp only [σ]; linarith
  obtain ⟨c, hc, hl⟩ := exists_large_label_set r hσ0 hσ1
  refine ⟨c / (|C| + 1), σ / ρ, by positivity, (one_lt_div h0).2 hσρ, fun X ↦ ?_⟩
  obtain ⟨s₀, h2, h3⟩ := hl X
  let S : Finset (State X (2 * r)) := {s | flux X s.val 0 = flux X s₀.val 0 ∧
    ∀ φ, subcharge X s.val φ = subcharge X s₀.val φ}
  -- one state for every fragment
  let e : Setoid (State X (2 * r)) := ⟨Connected X, Relation.EqvGen.equivalence _⟩
  let f : State X (2 * r) → State X (2 * r) := fun s ↦ (Quotient.mk e s).out
  have hf (s : State X (2 * r)) : Connected X (f s) s :=
    Quotient.exact (s := e) (Quotient.out_eq (Quotient.mk e s))
  have hmem {s : State X (2 * r)} (hs : s ∈ S) : f s ∈ S := by
    obtain ⟨a1, a2⟩ := (mem_filter.1 hs).2
    obtain ⟨a3, a4⟩ := (hf s).conserved
    refine mem_filter.2 (And.intro (mem_univ _) (And.intro ?_ fun φ ↦ ?_))
    · rw [← a1]
      exact congrFun a3 0
    · rw [← a2]
      exact congrFun a4 φ
  refine ⟨S.image f, ?_, ?_, ?_, ?_⟩
  · have hN : (0 : ℝ) < #{s : State X (2 * r) | flux X s.val 0 = 0} := by
      exact_mod_cast card_pos.2 ⟨s₀, by simpa using h2⟩
    have h4 : (#S : ℝ) ≤ #(S.image f) *
        (C * ρ ^ X * #{s : State X (2 * r) | flux X s.val 0 = 0}) := by
      have h5 : ∀ s ∈ S, f s ∈ S.image f := fun s hs ↦ mem_image_of_mem f hs
      rw [card_eq_sum_card_fiberwise h5]
      push_cast
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun t _ ↦ le_trans ?_ (h X t)
      have h6 : (↑({s ∈ S | f s = t} : Finset _) : Set (State X (2 * r))) ⊆ fragment t := by
        intro s hs
        have := (mem_filter.1 (mem_coe.1 hs)).2
        change Connected X t s
        rw [← this]
        exact hf s
      have h7 := Set.ncard_le_ncard h6 (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h7
      exact_mod_cast h7
    have h5 : c * σ ^ X ≤ #(S.image f) * ((|C| + 1) * ρ ^ X) := by
      refine le_of_mul_le_mul_right ?_ hN
      calc _ ≤ (#S : ℝ) := h3
        _ ≤ _ := h4
        _ ≤ #(S.image f) * ((|C| + 1) * ρ ^ X *
              #{s : State X (2 * r) | flux X s.val 0 = 0}) := by
            gcongr
            linarith [le_abs_self C]
        _ = _ := by ring
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
    exact h5
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    rw [(mem_filter.1 (hmem ht)).2.1, h2]
  · intro s hs s' hs'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hs'
    funext φ
    rw [(mem_filter.1 (hmem ht)).2.2, (mem_filter.1 (hmem ht')).2.2]
  · intro s hs s' hs' hne hcon
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hs'
    refine hne ?_
    have h4 : (Quotient.mk e t) = Quotient.mk e t' := by
      rw [← Quotient.out_eq (Quotient.mk e t), ← Quotient.out_eq (Quotient.mk e t')]
      exact Quotient.sound hcon
    exact congrArg Quotient.out h4

end LGT.BilayerDimer
