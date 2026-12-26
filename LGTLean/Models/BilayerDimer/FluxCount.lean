/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.LargestFragment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The number of states of the bilayer dimer model with a given flux

Let `N_X(W)` be the number of states of length `X` with the flux `W` on the cylinder of
circumference `2 r` (`fluxCount`), and `Z_X(u) = Σ_W N_X(W) u ^ W`. This file shows that for every
density `|W| ≤ (1 - η) X` there is a `u`, with `u` and `u⁻¹` bounded in terms of `η` only, such that
`N_X(W) u ^ W` is not much smaller than `Z_X(u)`: for every `σ < 1` it is at least `σ ^ X Z_X(u) /
C` (`exists_weight`).

**Proof.** States of even length can be put one after the other, and the fluxes add up. Fix an even
length `L`. A line that lies above the graph of `k ↦ log N_L(k)` and touches it on both sides of the
density of `W` (`exists_supporting_line`) gives `u` and two fluxes `k₁`, `k₂` for which `N_L(k) u ^
k` is maximal. A number of blocks of length `L` with these two fluxes, and a rest of bounded length,
have the flux `W`. In the other direction, `Z` is submultiplicative up to a factor that does not
depend on `L` (`stateSum_blocks_le`). So the loss is a factor of the order of `L` for every block of
length `L`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-! ### The numbers of states -/

/-- **The number of states of length `X` with the flux `k`.** -/
def fluxCount (r : ℕ) [NeZero r] (X : ℕ) (k : ℤ) : ℕ :=
  #{q ∈ paths X (noMask : Mask r) | endMask noMask q = noMask ∧ pathShift false q = k}

theorem card_flux_eq (X : ℕ) (k : ℤ) :
    #{s : State X (2 * r) | flux X s.val 0 = k} = fluxCount r X k := by
  refine card_bij (fun s _ ↦ colsFrom s.val 0 X) (fun s hs ↦ ?_) (fun s _ s' _ h ↦
    colsFrom_injective h) fun q hq ↦ ?_
  · have h1 := mem_filter.1 ((stateEquiv X) s).property
    refine mem_filter.2 (And.intro h1.1 (And.intro h1.2 ?_))
    rw [pathShift_colsOf s.property]
    exact (mem_filter.1 hs).2
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    obtain ⟨s, hs⟩ := (stateEquiv X).surjective ⟨q, mem_filter.2 (And.intro h1 h2)⟩
    have hs' : colsFrom s.val 0 X = q := congrArg Subtype.val hs
    refine ⟨s, mem_filter.2 (And.intro (mem_univ _) ?_), hs'⟩
    rw [← h3, ← hs', pathShift_colsOf s.property]

theorem stateSum_eq_sum_flux (u : ℝ≥0) (X : ℕ) : stateSum u X false (noMask : Mask r) =
    ∑ k ∈ Icc (-(X : ℤ)) X, (fluxCount r X k : ℝ≥0) * u ^ k := by
  have h : ∀ q ∈ {q ∈ paths X (noMask : Mask r) | endMask noMask q = noMask},
      pathShift false q ∈ Icc (-(X : ℤ)) X := by
    intro q hq
    have h1 := abs_pathShift_le false q
    rw [(mem_paths.1 (mem_filter.1 hq).1).1, abs_le] at h1
    exact mem_Icc.2 h1
  rw [stateSum, ← sum_filter, ← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [filter_filter, fluxCount, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun q hq ↦ by rw [(mem_filter.1 hq).2.2]

/-- Two states, the first one of even length, give a state with the sum of the fluxes. -/
theorem fluxCount_mul_le {X : ℕ} (hX : Even X) (X' : ℕ) (k k' : ℤ) :
    fluxCount r X k * fluxCount r X' k' ≤ fluxCount r (X + X') (k + k') := by
  classical
  rw [fluxCount, fluxCount, ← card_product]
  refine card_le_card_of_injOn (fun p ↦ p.1 ++ p.2) (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨h1, h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h2, h5, h6⟩ := mem_filter.1 h2
    obtain ⟨h7, h8⟩ := mem_paths.1 h1
    obtain ⟨h9, h10⟩ := mem_paths.1 h2
    refine mem_filter.2 (And.intro (mem_paths_of ?_ ?_) (And.intro ?_ ?_))
    · rw [List.length_append, h7, h9]
    · rw [isPath_append, h3]
      exact And.intro h8 h10
    · rw [endMask_append, h3, h5]
    · rw [pathShift_append, h7, xor_even hX, h4, h6]
  · have h1 := (mem_paths.1 (mem_filter.1 (mem_product.1 hp).1).1).1
    have h2 := (mem_paths.1 (mem_filter.1 (mem_product.1 hp').1).1).1
    have h3 := List.append_inj h (h1.trans h2.symm)
    exact Prod.ext h3.1 h3.2

theorem fluxCount_zero : fluxCount r 0 0 = 1 := by
  have : ({q ∈ paths 0 (noMask : Mask r) | endMask noMask q = noMask ∧ pathShift false q = 0} :
      Finset (List (Col r))) = {[]} := by
    rw [paths_zero]
    exact filter_true_of_mem fun q hq ↦ by
      rw [mem_singleton.1 hq]
      exact And.intro rfl rfl
  rw [fluxCount, this, card_singleton]

theorem pow_fluxCount_le {L : ℕ} (hL : Even L) (k : ℤ) (n : ℕ) :
    fluxCount r L k ^ n ≤ fluxCount r (L * n) (n * k) := by
  induction n with
  | zero => simp [fluxCount_zero]
  | succ n ih =>
    calc fluxCount r L k ^ (n + 1) = fluxCount r L k * fluxCount r L k ^ n := pow_succ' _ _
      _ ≤ fluxCount r L k * fluxCount r (L * n) (n * k) := Nat.mul_le_mul_left _ ih
      _ ≤ fluxCount r (L + L * n) (k + n * k) := fluxCount_mul_le hL _ _ _
      _ = _ := by
        congr 1
        · ring
        · push_cast; ring

/-- Blocks with two fluxes, and a rest. -/
theorem fluxCount_blocks_le {L : ℕ} (hL : Even L) (k₁ k₂ δ : ℤ) (a b P : ℕ) :
    fluxCount r L k₁ ^ a * fluxCount r L k₂ ^ b * fluxCount r P δ ≤
      fluxCount r (L * a + (L * b + P)) (a * k₁ + (b * k₂ + δ)) :=
  calc _ ≤ fluxCount r (L * a) (a * k₁) * fluxCount r (L * b) (b * k₂) * fluxCount r P δ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (pow_fluxCount_le hL _ _) (pow_fluxCount_le hL _ _))
    _ = fluxCount r (L * a) (a * k₁) * (fluxCount r (L * b) (b * k₂) * fluxCount r P δ) :=
        mul_assoc _ _ _
    _ ≤ fluxCount r (L * a) (a * k₁) * fluxCount r (L * b + P) (b * k₂ + δ) :=
        Nat.mul_le_mul_left _ (fluxCount_mul_le (hL.mul_right b) _ _ _)
    _ ≤ _ := fluxCount_mul_le (hL.mul_right a) _ _ _

/-- A column with one winding loop has the shift `1` or `-1`. -/
theorem exists_col_shift (e : Bool) (d : ℤ) (hd : d = 0 ∨ d = 1 ∨ d = -1) :
    ∃ c : Col r, Fits noMask c ∧ c.1 = noMask ∧ columnShift e c = d := by
  have h0 : colSgn e (0 : ZMod (2 * r)) = if e then -1 else 1 := by simp [colSgn, CubicDimer.parity]
  have h (v : Bool) : columnShift e (loopCol v : Col r) =
      (if e then -1 else 1) * if v then -1 else 1 := by
    rw [columnShift, h0]
    cases v <;> simp [loopCol]
  rcases hd with rfl | rfl | rfl
  · exact ⟨fullCol, fits_fullCol, rfl, by simp [columnShift, fullCol, noMask]⟩
  · exact ⟨loopCol e, fits_loopCol e, rfl, by rw [h]; cases e <;> simp⟩
  · exact ⟨loopCol (!e), fits_loopCol _, rfl, by rw [h]; cases e <;> simp⟩

/-- There are states with every flux up to the length. -/
theorem one_le_fluxCount {X : ℕ} {k : ℤ} (hk : |k| ≤ X) : 1 ≤ fluxCount r X k := by
  have h : ∀ (X : ℕ) (e : Bool) (k : ℤ), |k| ≤ X → ∃ q : List (Col r), q.length = X ∧
      IsPath noMask q ∧ endMask noMask q = noMask ∧ pathShift e q = k := by
    intro X
    induction X with
    | zero =>
      intro e k hk
      have : k = 0 := by simpa using hk
      exact ⟨[], rfl, trivial, rfl, this.symm⟩
    | succ X ih =>
      intro e k hk
      rw [abs_le] at hk
      push_cast at hk
      obtain ⟨d, hd, hdk⟩ : ∃ d : ℤ, (d = 0 ∨ d = 1 ∨ d = -1) ∧ |k - d| ≤ X := by
        rcases lt_trichotomy k 0 with h | h | h
        · exact ⟨-1, .inr (.inr rfl), by rw [abs_le]; omega⟩
        · exact ⟨0, .inl rfl, by rw [abs_le]; omega⟩
        · exact ⟨1, .inr (.inl rfl), by rw [abs_le]; omega⟩
      obtain ⟨c, h1, h2, h3⟩ := exists_col_shift (r := r) e d hd
      obtain ⟨q, h4, h5, h6, h7⟩ := ih (!e) (k - d) hdk
      refine ⟨c :: q, by rw [List.length_cons, h4], ?_, ?_, ?_⟩
      · refine And.intro h1 ?_
        rw [h2]
        exact h5
      · rw [endMask, h2, h6]
      · rw [pathShift, h3, h7]
        ring
  obtain ⟨q, h1, h2, h3, h4⟩ := h X false k hk
  exact card_pos.2 ⟨q, mem_filter.2 (And.intro (mem_paths_of h1 h2) (And.intro h3 h4))⟩

theorem card_paths_le_pow (j : ℕ) (m : Mask r) : #(paths j m) ≤ pathBound r 1 ^ j := by
  induction j with
  | zero => simp [paths_zero]
  | succ j ih =>
    rw [card_eq_sum_ones, sum_paths_add]
    calc _ ≤ ∑ _p ∈ paths j m, pathBound r 1 := sum_le_sum fun p _ ↦ by
          rw [← card_eq_sum_ones]
          exact card_paths_le _ _
      _ = #(paths j m) * pathBound r 1 := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ ih

theorem fluxCount_le_pow (X : ℕ) (k : ℤ) : fluxCount r X k ≤ pathBound r 1 ^ X :=
  (card_filter_le _ _).trans (card_paths_le_pow X _)

/-! ### An upper bound for the sum with weights -/

/-- The sum of the weights of all sequences of columns. -/
noncomputable def pathSum (u : ℝ≥0) (j : ℕ) (m : Mask r) : ℝ≥0 :=
  ∑ p ∈ paths j m, u ^ pathShift false p

theorem pathSum_add {u : ℝ≥0} (hu : u ≠ 0) {j : ℕ} (hj : Even j) (k : ℕ) (m : Mask r) :
    pathSum u (j + k) m =
      ∑ p ∈ paths j m, u ^ pathShift false p * pathSum u k (endMask m p) := by
  rw [pathSum, sum_paths_add]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [pathSum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [pathShift_append, (mem_paths.1 hp).1, xor_even hj, zpow_add₀ hu]

theorem one_le_stateSum {u V : ℝ≥0} (h : WeightLE u V) {m : Mask r} (hm : Reachable m) :
    1 ≤ V ^ closingLength r * stateSum u (closingLength r) false m := by
  obtain ⟨q, hq, he⟩ := exists_closing hm
  have h1 : u ^ pathShift false q ≤ stateSum u (closingLength r) false m := by
    calc _ = if endMask m q = noMask then u ^ pathShift false q else 0 := by rw [ite_eq_left he]
      _ ≤ _ := single_le_sum
        (f := fun q ↦ if endMask m q = noMask then u ^ pathShift false q else 0)
        (fun _ _ ↦ zero_le) hq
  have h2 : u ^ (-pathShift false q) ≤ V ^ closingLength r := by
    refine h.zpow_le ?_
    have := abs_pathShift_le false q
    rwa [(mem_paths.1 hq).1, ← abs_neg] at this
  calc 1 = u ^ (-pathShift false q) * u ^ pathShift false q := by
        rw [← zpow_add₀ h.ne_zero, neg_add_cancel, zpow_zero]
    _ ≤ _ := by gcongr

/-- A constant that does not depend on the length. -/
noncomputable def openBound (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ≥0 :=
  V ^ closingLength r * V ^ closingLength r *
    (pathBound r (closingLength r + closingLength r) * V ^ (closingLength r + closingLength r))

/-- **The sum over all sequences of columns** is at most a constant times the one over the states of
the same length. -/
theorem pathSum_le {u V : ℝ≥0} (h : WeightLE u V) {L : ℕ} (hL : Even L)
    (hL' : 2 * closingLength r ≤ L) {m : Mask r} (hm : Reachable m) :
    pathSum u L m ≤ openBound r V * stateSum u L false (noMask : Mask r) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + (closingLength r + closingLength r) :=
    ⟨L - 2 * closingLength r, by omega⟩
  have hl : Even l := (Nat.even_add.1 hL).2 (even_closingLength.add even_closingLength)
  have h1 : pathSum u l m ≤ V ^ closingLength r * stateSum u (l + closingLength r) false m := by
    rw [stateSum_add h.ne_zero, xor_even hl, mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    calc u ^ pathShift false p = u ^ pathShift false p * 1 := (mul_one _).symm
      _ ≤ u ^ pathShift false p *
          (V ^ closingLength r * stateSum u (closingLength r) false (endMask m p)) := by
          gcongr
          exact one_le_stateSum h (hm.of_isPath (mem_paths.1 hp).2)
      _ = _ := mul_left_comm _ _ _
  have h2 := stateSum_le h (l + closingLength r) hm
  have e : closingLength r + (l + closingLength r) =
      l + (closingLength r + closingLength r) := by ring
  rw [e] at h2
  rw [pathSum_add h.ne_zero hl]
  calc _ ≤ ∑ p ∈ paths l m, u ^ pathShift false p *
        (pathBound r (closingLength r + closingLength r) *
          V ^ (closingLength r + closingLength r)) := by
        refine sum_le_sum fun p _ ↦ ?_
        gcongr
        exact sum_weight_le h _ false _
    _ = pathSum u l m * (pathBound r (closingLength r + closingLength r) *
          V ^ (closingLength r + closingLength r)) := by rw [← sum_mul, pathSum]
    _ ≤ V ^ closingLength r * (V ^ closingLength r *
          stateSum u (l + (closingLength r + closingLength r)) false (noMask : Mask r)) *
            (pathBound r (closingLength r + closingLength r) *
              V ^ (closingLength r + closingLength r)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by rw [openBound]; ring

/-- The sum with weights for a long cylinder is bounded by powers of the one for the length `L`. -/
theorem stateSum_blocks_le {u V : ℝ≥0} (h : WeightLE u V) {L : ℕ} (hL : Even L)
    (hL' : 2 * closingLength r ≤ L) (n P : ℕ) : stateSum u (L * n + P) false (noMask : Mask r) ≤
      (openBound r V * stateSum u L false (noMask : Mask r)) ^ n * (pathBound r P * V ^ P) := by
  have key {m : Mask r} (hm : Reachable m) : pathSum u (L * n + P) m ≤
      (openBound r V * stateSum u L false (noMask : Mask r)) ^ n * (pathBound r P * V ^ P) := by
    induction n generalizing m with
    | zero => simpa [pathSum] using sum_weight_le h P false m
    | succ n ih =>
      rw [show L * (n + 1) + P = L + (L * n + P) by ring, pathSum_add h.ne_zero hL]
      calc _ ≤ ∑ p ∈ paths L m, u ^ pathShift false p *
            ((openBound r V * stateSum u L false (noMask : Mask r)) ^ n *
              (pathBound r P * V ^ P)) := by
            refine sum_le_sum fun p hp ↦ ?_
            gcongr
            exact ih (hm.of_isPath (mem_paths.1 hp).2)
        _ = pathSum u L m * ((openBound r V * stateSum u L false (noMask : Mask r)) ^ n *
              (pathBound r P * V ^ P)) := by rw [← sum_mul, pathSum]
        _ ≤ openBound r V * stateSum u L false (noMask : Mask r) *
              ((openBound r V * stateSum u L false (noMask : Mask r)) ^ n *
                (pathBound r P * V ^ P)) := by
            gcongr
            exact pathSum_le h hL hL' hm
        _ = _ := by rw [pow_succ']; ring
  refine le_trans ?_ (key reachable_noMask)
  exact sum_le_sum fun q _ ↦ by split_ifs <;> simp

/-! ### The supporting line -/

/-- **A line above a finite graph** that touches it on both sides of a given place. -/
theorem exists_supporting_line (g : ℤ → ℝ) {L : ℕ} {j : ℤ} (h1 : -(L : ℤ) ≤ j) (h2 : j < L) :
    ∃ (k₁ k₂ : ℤ) (s β : ℝ), -(L : ℤ) ≤ k₁ ∧ k₁ ≤ j ∧ j < k₂ ∧ k₂ ≤ L ∧ g k₁ = β + s * k₁ ∧
      g k₂ = β + s * k₂ ∧ ∀ k : ℤ, -(L : ℤ) ≤ k → k ≤ L → g k ≤ β + s * k := by
  let x : ℝ := j + 1 / 2
  -- the value at `x` of the line through two points
  let F : ℤ × ℤ → ℝ := fun p ↦ ((p.2 - x) * g p.1 + (x - p.1) * g p.2) / (p.2 - p.1)
  obtain ⟨⟨k₁, k₂⟩, hk, hmax⟩ := exists_max_image (Icc (-(L : ℤ)) j ×ˢ Icc (j + 1) L) F
    ⟨(j, j + 1), mem_product.2 (And.intro (mem_Icc.2 (by omega)) (mem_Icc.2 (by omega)))⟩
  obtain ⟨hk1, hk2⟩ := mem_product.1 hk
  have hk1 := mem_Icc.1 hk1
  have hk2 := mem_Icc.1 hk2
  dsimp only at hk1 hk2
  have hx1 {k : ℤ} (h : k ≤ j) : (k : ℝ) < x := by
    have : (k : ℝ) ≤ j := by exact_mod_cast h
    simp only [x]
    linarith
  have hx2 {k : ℤ} (h : j + 1 ≤ k) : x < k := by
    have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    simp only [x]
    linarith
  have a1 := hx1 hk1.2
  have a2 := hx2 hk2.1
  have hne : (k₂ : ℝ) - k₁ ≠ 0 := by linarith
  let s : ℝ := (g k₂ - g k₁) / (k₂ - k₁)
  let β : ℝ := g k₁ - s * k₁
  have e1 : g k₁ = β + s * k₁ := by simp only [β]; ring
  have e2 : g k₂ = β + s * k₂ := by
    simp only [β, s]
    field_simp
    ring
  have eF : F (k₁, k₂) = β + s * x := by
    simp only [F]
    rw [e1, e2, div_eq_iff hne]
    ring
  refine ⟨k₁, k₂, s, β, hk1.1, hk1.2, by omega, hk2.2, e1, e2, fun k h3 h4 ↦ ?_⟩
  by_contra hlt
  have hlt := not_le.1 hlt
  rcases le_or_gt k j with h5 | h5
  · have h6 := hmax (k, k₂) (mem_product.2 (And.intro (mem_Icc.2 ⟨h3, h5⟩) (mem_Icc.2 hk2)))
    have b1 := hx1 h5
    rw [eF] at h6
    simp only [F] at h6
    rw [div_le_iff₀ (by linarith), e2] at h6
    nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 hlt)]
  · have h6 := hmax (k₁, k) (mem_product.2 (And.intro (mem_Icc.2 hk1) (mem_Icc.2 ⟨h5, h4⟩)))
    have b1 := hx2 h5
    rw [eF] at h6
    simp only [F] at h6
    rw [div_le_iff₀ (by linarith), e1] at h6
    nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 hlt)]

/-- The slope of the line is bounded if the place is not near the ends. -/
theorem abs_slope_le {g : ℤ → ℝ} {L : ℕ} {j k₁ k₂ : ℤ} {s β D η : ℝ} (hη : 0 < η) (hL : 0 < L)
    (h0 : ∀ k : ℤ, -(L : ℤ) ≤ k → k ≤ L → 0 ≤ g k ∧ g k ≤ L * D)
    (hk1 : -(L : ℤ) ≤ k₁) (hk1' : k₁ ≤ j) (hk2 : j < k₂) (hk2' : k₂ ≤ L)
    (e1 : g k₁ = β + s * k₁) (e2 : g k₂ = β + s * k₂)
    (hline : ∀ k : ℤ, -(L : ℤ) ≤ k → k ≤ L → g k ≤ β + s * k)
    (hj : |(j : ℝ) + 1 / 2| ≤ (1 - η) * L) : |s| ≤ D / η := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have c1 : (k₁ : ℝ) ≤ j := by exact_mod_cast hk1'
  have c2 : (j : ℝ) + 1 ≤ k₂ := by exact_mod_cast hk2
  -- the value of the line over the place is at most `L D`
  have hx : β + s * (j + 1 / 2) ≤ L * D := by
    have d1 := (h0 k₁ hk1 (by omega)).2
    have d2 := (h0 k₂ (by omega) hk2').2
    rw [e1] at d1
    rw [e2] at d2
    have h3 : (0 : ℝ) < k₂ - k₁ := by linarith
    have h4 : (k₂ - k₁) * (β + s * (j + 1 / 2)) ≤ (k₂ - k₁) * (L * D) := by
      nlinarith [mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ k₂ - (j + 1 / 2) by linarith),
        mul_le_mul_of_nonneg_left d2 (show (0 : ℝ) ≤ (j + 1 / 2) - k₁ by linarith)]
    exact le_of_mul_le_mul_left h4 h3
  have l1 := (h0 (-L) le_rfl (by omega)).1.trans (hline (-L) le_rfl (by omega))
  have l2 := (h0 L (by omega) le_rfl).1.trans (hline L (by omega) le_rfl)
  push_cast at l1 l2
  have hj := abs_le.1 hj
  have hD : 0 ≤ D := by
    have := h0 0 (by omega) (by omega)
    exact nonneg_of_mul_nonneg_right (this.1.trans this.2) hL'
  rw [abs_le, le_div_iff₀ hη, neg_le, le_div_iff₀ hη]
  constructor
  · by_cases hs : 0 ≤ s
    · nlinarith [mul_nonneg hs hη.le]
    · have hs' : 0 ≤ -s := by linarith
      have : L * (-s * η) ≤ L * D := by
        nlinarith [mul_le_mul_of_nonneg_left (show η * L ≤ L - ((j : ℝ) + 1 / 2) by linarith) hs']
      exact le_of_mul_le_mul_left this hL'
  · by_cases hs : 0 ≤ s
    · have : L * (s * η) ≤ L * D := by
        nlinarith [mul_le_mul_of_nonneg_left (show η * L ≤ L + ((j : ℝ) + 1 / 2) by linarith) hs]
      exact le_of_mul_le_mul_left this hL'
    · nlinarith [mul_nonneg (show 0 ≤ -s by linarith) hη.le]

/-! ### The weight for a given flux -/

/-- A long enough block, for which the loss is compensated by a power of a number below `1`. -/
theorem exists_block_length {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (K : ℝ) (M : ℕ) :
    ∃ L : ℕ, Even L ∧ M ≤ L ∧ K * (2 * L + 1) * σ ^ L ≤ 1 := by
  have t1 := tendsto_self_mul_const_pow_of_lt_one h0.le h1
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
  have t : Filter.Tendsto (fun L : ℕ ↦ K * (2 * (L * σ ^ L) + σ ^ L)) Filter.atTop
      (nhds (K * (2 * 0 + 0))) := ((t1.const_mul 2).add t2).const_mul K
  rw [mul_zero, add_zero, mul_zero] at t
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (t.eventually_le_const zero_lt_one)
  refine ⟨2 * (N + M), even_two_mul _, by omega, ?_⟩
  have := hN (2 * (N + M)) (by omega)
  calc _ = K * (2 * ((2 * (N + M) : ℕ) * σ ^ (2 * (N + M))) + σ ^ (2 * (N + M))) := by ring
    _ ≤ 1 := this

/-- Blocks with two fluxes `k₁ ≤ j < k₂` and a rest have any flux near `n j`. -/
theorem exists_block_numbers {W j k₁ k₂ : ℤ} {n : ℕ} (h1 : n * j ≤ W) (h2 : W < n * (j + 1))
    (hk1 : k₁ ≤ j) (hk2 : j < k₂) : ∃ (a b : ℕ) (δ : ℤ), a + b = n ∧ 0 ≤ δ ∧ δ < k₂ - k₁ ∧
      W = a * k₁ + b * k₂ + δ := by
  have hd : 0 < k₂ - k₁ := by omega
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have h3 : 0 ≤ W - n * k₁ := by nlinarith
  have h4 : W - n * k₁ < n * (k₂ - k₁) := by nlinarith
  have h5 : 0 ≤ (W - n * k₁) / (k₂ - k₁) := Int.ediv_nonneg h3 hd.le
  have h6 : (W - n * k₁) / (k₂ - k₁) < n := Int.ediv_lt_of_lt_mul hd h4
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h5
  have h7 := Int.emod_nonneg (W - n * k₁) hd.ne'
  have h8 := Int.emod_lt_of_pos (W - n * k₁) hd
  have h9 := Int.mul_ediv_add_emod (W - n * k₁) (k₂ - k₁)
  rw [hb] at h6 h9
  have hbn : b ≤ n := by omega
  refine ⟨n - b, b, (W - n * k₁) % (k₂ - k₁), by omega, h7, h8, ?_⟩
  push_cast [Nat.cast_sub hbn]
  linear_combination -h9

/-- **A weight for which a given flux is not rare.** The bound `V` for the weight depends only on
the distance `η` of the density from its largest value. -/
theorem exists_weight (r : ℕ) [NeZero r] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ V : ℝ≥0,
    ∀ σ : ℝ, 0 < σ → σ < 1 → ∃ (C : ℝ) (X₀ : ℕ), 0 ≤ C ∧ ∀ (X : ℕ) (W : ℤ), X₀ ≤ X →
      |(W : ℝ)| ≤ (1 - η) * X → ∃ u : ℝ≥0, WeightLE u V ∧
        σ ^ X * stateSum u X false (noMask : Mask r) ≤ C * (fluxCount r X W * (u : ℝ) ^ W) := by
  set B : ℕ := pathBound r 1 with hB
  set D : ℝ := Real.log (B + 1) with hD
  have hD0 : 0 ≤ D := Real.log_nonneg (by
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    linarith)
  have hη4 : 0 < η / 4 := by linarith
  set V : ℝ≥0 := Real.toNNReal (Real.exp (D / (η / 4))) with hV
  have hVr : (V : ℝ) = Real.exp (D / (η / 4)) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hV1 : 1 ≤ V := by
    rw [← NNReal.coe_le_coe, hVr, NNReal.coe_one]
    exact Real.one_le_exp (by positivity)
  refine ⟨V, fun σ hσ0 hσ1 ↦ ?_⟩
  obtain ⟨L, hLe, hLM, hLσ⟩ := exists_block_length hσ0 hσ1 (openBound r V)
    (2 * closingLength r + ⌈2 / η⌉₊ + 1)
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hLη : 2 ≤ η * L := by
    have h1 : (2 / η : ℝ) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    rwa [div_le_iff₀ hη, mul_comm] at h1
  let E : ℝ≥0 := (∑ P ∈ range (3 * L), (pathBound r P : ℝ≥0)) * V ^ (3 * L)
  refine ⟨E * V ^ (2 * L), L * (⌈6 / η⌉₊ + 2), by positivity, fun X W hX hW ↦ ?_⟩
  -- the number of blocks and the length of the rest
  obtain ⟨n, P, hn, hP1, hP2, hXn⟩ : ∃ n P : ℕ, ⌈6 / η⌉₊ ≤ n ∧ 2 * L ≤ P ∧ P < 3 * L ∧
      X = L * n + P := by
    have h1 : ⌈6 / η⌉₊ + 2 ≤ X / L := (Nat.le_div_iff_mul_le hL0).2 (by rwa [mul_comm])
    obtain ⟨n, hn⟩ : ∃ n, X / L = n + 2 := ⟨X / L - 2, by omega⟩
    have h2 := Nat.div_add_mod X L
    have h3 := Nat.mod_lt X hL0
    rw [hn, mul_add] at h2
    exact ⟨n, 2 * L + X % L, by omega, by omega, by omega, by omega⟩
  have hnη : 6 ≤ η * n := by
    have h1 : (6 / η : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ hη, mul_comm] at h1
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this] at hnη
    linarith
  have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
  -- the density of the flux
  have hWn : |(W : ℝ)| ≤ (1 - η / 2) * L * n := by
    have h1 : (X : ℝ) ≤ (n + 3) * L := by
      have : X ≤ (n + 3) * L := by rw [hXn]; nlinarith
      exact_mod_cast this
    calc |(W : ℝ)| ≤ (1 - η) * ((n + 3) * L) :=
          hW.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      _ = ((1 - η) * (n + 3)) * L := by ring
      _ ≤ ((1 - η / 2) * n) * L := mul_le_mul_of_nonneg_right (by nlinarith) hLr.le
      _ = _ := by ring
  have hWn := abs_le.1 hWn
  let j : ℤ := W / n
  have hj1 : n * j ≤ W := Int.mul_ediv_self_le hn0'.ne'
  have hj2 : W < n * (j + 1) := by
    have h1 := Int.mul_ediv_add_emod W n
    have h2 := Int.emod_lt_of_pos W hn0'
    simp only [j]
    linarith [mul_add (n : ℤ) (W / n) 1]
  have hjr1 : (n : ℝ) * j ≤ W := by exact_mod_cast hj1
  have hjr2 : (W : ℝ) < n * (j + 1) := by exact_mod_cast hj2
  have hj3 : (j : ℝ) ≤ (1 - η / 2) * L :=
    le_of_mul_le_mul_left (by linarith [hWn.2] : (n : ℝ) * j ≤ n * ((1 - η / 2) * L)) hn0
  have hj4 : -((1 - η / 2) * L) ≤ (j : ℝ) + 1 :=
    le_of_mul_le_mul_left
      (by linarith [hWn.1] : (n : ℝ) * -((1 - η / 2) * L) ≤ n * ((j : ℝ) + 1)) hn0
  have hj5 : |(j : ℝ) + 1 / 2| ≤ (1 - η / 4) * L := by
    rw [abs_le]
    constructor <;> nlinarith
  have hj6 : -(L : ℤ) ≤ j := by
    have : (-(L : ℝ)) ≤ j := by nlinarith
    exact_mod_cast this
  have hj7 : j < L := by
    have : (j : ℝ) < L := by nlinarith
    exact_mod_cast this
  -- the line above the logarithms of the numbers of states
  let g : ℤ → ℝ := fun k ↦ Real.log (fluxCount r L k)
  have hc {k : ℤ} (h1 : -(L : ℤ) ≤ k) (h2 : k ≤ L) : (1 : ℝ) ≤ fluxCount r L k := by
    exact_mod_cast one_le_fluxCount (r := r) (abs_le.2 ⟨h1, h2⟩)
  have hg {k : ℤ} (h1 : -(L : ℤ) ≤ k) (h2 : k ≤ L) : 0 ≤ g k ∧ g k ≤ L * D := by
    refine ⟨Real.log_nonneg (hc h1 h2), ?_⟩
    have h3 : (fluxCount r L k : ℝ) ≤ (B + 1) ^ L := by
      calc (fluxCount r L k : ℝ) ≤ (B : ℝ) ^ L := by exact_mod_cast fluxCount_le_pow L k
        _ ≤ _ := by gcongr; linarith
    calc g k ≤ Real.log ((B + 1 : ℝ) ^ L) :=
          Real.log_le_log (by linarith [hc h1 h2]) h3
      _ = L * D := Real.log_pow _ _
  obtain ⟨k₁, k₂, s, β, hk1, hk1', hk2, hk2', e1, e2, hline⟩ := exists_supporting_line g hj6 hj7
  have hs := abs_slope_le hη4 hL0 (fun k h1 h2 ↦ hg h1 h2) hk1 hk1' hk2 hk2' e1 e2 hline hj5
  have hs' := abs_le.1 hs
  let u : ℝ≥0 := Real.toNNReal (Real.exp (-s))
  have hur : (u : ℝ) = Real.exp (-s) := Real.coe_toNNReal _ (Real.exp_pos _).le
  have hu0 : (0 : ℝ) < u := by rw [hur]; exact Real.exp_pos _
  have hu : WeightLE u V := by
    refine ⟨fun h ↦ hu0.ne' (by rw [h]; rfl), ?_, ?_, hV1⟩
    · rw [← NNReal.coe_le_coe, hur, hVr]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [← NNReal.coe_le_coe, NNReal.coe_inv, hur, hVr, ← Real.exp_neg, neg_neg]
      exact Real.exp_le_exp.2 hs'.2
  have huk (k : ℤ) : (u : ℝ) ^ k = Real.exp (-(s * k)) := by
    rw [hur]
    obtain ⟨i, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    · rw [zpow_neg, zpow_natCast, ← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
  have hcu {k : ℤ} (h1 : -(L : ℤ) ≤ k) (h2 : k ≤ L) :
      (fluxCount r L k : ℝ) * (u : ℝ) ^ k = Real.exp (g k - s * k) := by
    rw [huk, sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith [hc h1 h2])]
  -- the sum for one block
  have hZL : (stateSum u L false (noMask : Mask r) : ℝ) ≤ (2 * L + 1) * Real.exp β := by
    rw [stateSum_eq_sum_flux]
    push_cast
    calc _ ≤ ∑ _k ∈ Icc (-(L : ℤ)) L, Real.exp β := sum_le_sum fun k hk ↦ by
          have hk := mem_Icc.1 hk
          rw [hcu hk.1 hk.2]
          exact Real.exp_le_exp.2 (by linarith [hline k hk.1 hk.2])
      _ = _ := by
          rw [sum_const, Int.card_Icc, nsmul_eq_mul]
          congr 1
          have : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
          rw [this]
          push_cast
          ring
  -- the states with the flux `W`
  obtain ⟨a, b, δ, hab, hδ0, hδ1, hWab⟩ := exists_block_numbers hj1 hj2 hk1' hk2
  have hcount : fluxCount r L k₁ ^ a * fluxCount r L k₂ ^ b ≤ fluxCount r X W := by
    have h3 : 1 ≤ fluxCount r P δ := one_le_fluxCount (abs_le.2 ⟨by omega, by omega⟩)
    have h4 := fluxCount_blocks_le (r := r) hLe k₁ k₂ δ a b P
    have e : L * a + (L * b + P) = X := by rw [hXn, ← hab]; ring
    have e' : (a : ℤ) * k₁ + (b * k₂ + δ) = W := by rw [hWab]; ring
    rw [e, e'] at h4
    exact (Nat.le_mul_of_pos_right _ h3).trans h4
  have hlow : Real.exp β ^ n ≤ (V : ℝ) ^ (2 * L) * (fluxCount r X W * (u : ℝ) ^ W) := by
    have h1 : (fluxCount r L k₁ : ℝ) * (u : ℝ) ^ k₁ = Real.exp β := by
      rw [hcu hk1 (by omega), e1, add_sub_cancel_right]
    have h2 : (fluxCount r L k₂ : ℝ) * (u : ℝ) ^ k₂ = Real.exp β := by
      rw [hcu (by omega) hk2', e2, add_sub_cancel_right]
    have h3 : (1 : ℝ) ≤ (V : ℝ) ^ (2 * L) * (u : ℝ) ^ δ := by
      have h4 := hu.zpow_le (n := -δ) (k := 2 * L)
        (by rw [abs_neg, abs_le]; push_cast; constructor <;> omega)
      have h5 : (u : ℝ) ^ (-δ) ≤ (V : ℝ) ^ (2 * L) := by exact_mod_cast h4
      calc (1 : ℝ) = (u : ℝ) ^ (-δ) * (u : ℝ) ^ δ := by
            rw [← zpow_add₀ hu0.ne', neg_add_cancel, zpow_zero]
        _ ≤ _ := by gcongr
    have h6 : ((fluxCount r L k₁ ^ a * fluxCount r L k₂ ^ b : ℕ) : ℝ) ≤ fluxCount r X W := by
      exact_mod_cast hcount
    push_cast at h6
    have h7 : (u : ℝ) ^ W = ((u : ℝ) ^ k₁) ^ a * ((u : ℝ) ^ k₂) ^ b * (u : ℝ) ^ δ := by
      rw [hWab, zpow_add₀ hu0.ne', zpow_add₀ hu0.ne', mul_comm (a : ℤ), mul_comm (b : ℤ),
        zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    calc Real.exp β ^ n = ((fluxCount r L k₁ : ℝ) * (u : ℝ) ^ k₁) ^ a *
          ((fluxCount r L k₂ : ℝ) * (u : ℝ) ^ k₂) ^ b * 1 := by
          rw [h1, h2, ← hab, pow_add, mul_one]
      _ ≤ ((fluxCount r L k₁ : ℝ) * (u : ℝ) ^ k₁) ^ a *
          ((fluxCount r L k₂ : ℝ) * (u : ℝ) ^ k₂) ^ b *
            ((V : ℝ) ^ (2 * L) * (u : ℝ) ^ δ) := by gcongr
      _ = (V : ℝ) ^ (2 * L) * (((fluxCount r L k₁ : ℝ) ^ a * (fluxCount r L k₂ : ℝ) ^ b) *
            (((u : ℝ) ^ k₁) ^ a * ((u : ℝ) ^ k₂) ^ b * (u : ℝ) ^ δ)) := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ _ := by
          rw [← h7]
          gcongr
  -- the sum for all blocks
  have hup : (stateSum u X false (noMask : Mask r) : ℝ) ≤
      ((openBound r V : ℝ) * ((2 * L + 1) * Real.exp β)) ^ n * E := by
    have h1 := stateSum_blocks_le (r := r) hu hLe (by omega) n P
    rw [← hXn] at h1
    have h2 : (pathBound r P : ℝ≥0) * V ^ P ≤ E := by
      simp only [E]
      gcongr
      · exact single_le_sum (f := fun P ↦ (pathBound r P : ℝ≥0)) (fun _ _ ↦ zero_le)
          (mem_range.2 hP2)
    have h3 : (stateSum u X false (noMask : Mask r) : ℝ) ≤ ((openBound r V : ℝ) *
        stateSum u L false (noMask : Mask r)) ^ n * E := by
      have := h1.trans (mul_le_mul_right h2 _)
      exact_mod_cast this
    refine h3.trans ?_
    gcongr
  refine ⟨u, hu, ?_⟩
  have hσ : σ ^ X ≤ (σ ^ L) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)
  have hone : ((openBound r V : ℝ) * (2 * L + 1) * σ ^ L) ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) hLσ
  calc σ ^ X * stateSum u X false (noMask : Mask r)
      ≤ (σ ^ L) ^ n * (((openBound r V : ℝ) * ((2 * L + 1) * Real.exp β)) ^ n * E) := by
        gcongr
    _ = ((openBound r V : ℝ) * (2 * L + 1) * σ ^ L) ^ n * (Real.exp β ^ n * E) := by
        simp only [mul_pow]
        ring
    _ ≤ 1 * (((V : ℝ) ^ (2 * L) * (fluxCount r X W * (u : ℝ) ^ W)) * E) := by gcongr
    _ = _ := by ring

end LGT.BilayerDimer
