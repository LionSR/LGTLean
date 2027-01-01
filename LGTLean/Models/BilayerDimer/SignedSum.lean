/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FluxCount

/-!
# Sums over states of the bilayer dimer model with signs for the subcharges

Let `z φ = ±1` for every `φ`. The product `Π_φ z_φ ^ Q_φ` of a state (`word_eq_prod_subcharge`) can
be read off column by column (`pathSign`). This file estimates the sum of these signs over the
states of the flux `W`, with a weight `u ^ W` (`abs_signSum_le`).

**The gain.** At a place with the chirality `φ` between two columns there is a closed piece with the
sign `z_{φ+1} z_φ` and one of the same length with the sign `1`. If `z_{φ+1} = -z_φ` the two
contributions cancel. The states have to pass all levels between `0` and `W`. At every level where
the signs alternate, the sum gains a factor below `1` compared to the sum without signs.

The estimate is used in `LGTLean/Models/BilayerDimer/LabelSets.lean`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-! ### The sign of a sequence of columns -/

/-- The product of the signs of the dimers between the layers, for a sequence of columns that begins
at the chirality `h` (at the height `0`). -/
def pathSign (z : ℤ → ℤˣ) : Bool → ℤ → Mask r → List (Col r) → ℤˣ
  | _, _, _, [] => 1
  | e, h, m, c :: q =>
    columnLetters (fun φ ↦ z (h + φ)) e m c * pathSign z (!e) (h + columnShift e c) c.1 q

omit [NeZero r] in
theorem pathSign_append (z : ℤ → ℤˣ) (e : Bool) (h : ℤ) (m : Mask r) (p q : List (Col r)) :
    pathSign z e h m (p ++ q) = pathSign z e h m p *
      pathSign z (xor e (p.length % 2 = 1)) (h + pathShift e p) (endMask m p) q := by
  induction p generalizing e h m with
  | nil => simp [pathSign, pathShift, endMask]
  | cons c p ih =>
    have h1 : xor (!e) (decide (p.length % 2 = 1)) =
        xor e (decide ((c :: p).length % 2 = 1)) := by
      rw [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one p.length with h | h
      · have : (p.length + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (p.length + 1) % 2 = 0 := by omega
        simp [h, this]
    rw [List.cons_append, pathSign, ih, pathSign, endMask, pathShift, h1, mul_assoc, add_assoc]

/-- The sign of a state is its ordered word in the letters `z φ`. -/
theorem word_mul_pathSign (z : ℤ → ℤˣ) {X : ℕ} {s : Occupation (2 * r)} (hs : IsState X s)
    (k x : ℕ) (hx : x + k ≤ X) : word z x s *
      pathSign z (x % 2 = 1) (chirality s x 0) (maskOf s x) (colsFrom s x k) =
        word z (x + k) s := by
  induction k generalizing x with
  | zero => simp [colsFrom, pathSign]
  | succ k ih =>
    have hx' : x < X := by omega
    have h1 : columnLetters (fun φ ↦ z (chirality s x 0 + φ)) (x % 2 = 1) (maskOf s x)
        (colOf s x) = columnWord z s x := by
      rw [columnLetters, columnWord]
      congr 1
      refine List.map_congr_left fun y _ ↦ ?_
      have h1 := hs.sum_eq_one false x (y : ZMod (2 * r)) hx'
      rw [letter, chirality_eq_add_rel hs hx' y, sgn_eq_colSgn]
      simp only [colOf]
      rw [toNat_decide (by omega)]
    have h2 : columnShift (x % 2 = 1) (colOf s x) = crossing s x 0 := by
      have h1 := hs.sum_eq_one false x (0 : ZMod (2 * r)) hx'
      have h2 := hs.sum_eq_one true x (0 : ZMod (2 * r)) hx'
      rw [columnShift, crossing, sgn_eq_colSgn]
      simp only [colOf]
      rw [toNat_decide (by omega), toNat_decide (by omega)]
    have h3 : (!decide (x % 2 = 1)) = decide ((x + 1) % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · have : (x + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (x + 1) % 2 = 0 := by omega
        simp [h, this]
    have h5 : chirality s x 0 + crossing s x 0 = chirality s (x + 1) 0 := by
      rw [chirality, chirality, sum_range_succ]
    have h6 : x + (k + 1) = x + 1 + k := by ring
    rw [h6, ← ih (x + 1) (by omega), colsFrom, pathSign, h1, h2, h3, h5, word_succ, mul_assoc,
      maskOf_succ]

theorem pathSign_colsOf (z : ℤ → ℤˣ) {X : ℕ} {s : Occupation (2 * r)} (hs : IsState X s) :
    pathSign z false 0 noMask (colsFrom s 0 X) = word z X s := by
  have h := word_mul_pathSign z hs X 0 (by omega)
  simpa [word, chirality, maskOf_zero] using h

/-! ### The two pieces -/

omit [NeZero r] in
theorem pathSign_replicate (z : ℤ → ℤˣ) (e : Bool) (h : ℤ) (k : ℕ) :
    pathSign z e h (noMask : Mask r) (List.replicate k fullCol) = 1 := by
  induction k generalizing e h with
  | zero => rfl
  | succ k ih =>
    have h1 : columnShift e (fullCol : Col r) = 0 := by simp [columnShift, fullCol, noMask]
    have h2 := columnElt_fullCol (r := r) (a := fun φ ↦ z (h + φ)) (t := 1) e
    rw [columnElt, one_zpow, mul_one] at h2
    rw [List.replicate_succ, pathSign, h2, one_mul]
    exact ih _ _

/-- Without a change of the chirality the sign is the element for the shifted letters. -/
theorem pathSign_piece (hr : 2 ≤ r) (z : ℤ → ℤˣ) (h : ℤ) :
    pathSign z false h (noMask : Mask r) pieceCols = z (h + 1) * (z h)⁻¹ := by
  have hv : (0 : ZMod (2 * r)).val = 0 := ZMod.val_zero
  have s0 : columnShift false (pieceCol₀ : Col r) = 0 := by
    simp only [columnShift, pieceCol₀, toNat_decide', hv, Bool.false_eq_true, ite_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have s1 : columnShift true (pieceCol₁ : Col r) = 0 := by simp [columnShift, pieceCol₁, noMask]
  have s2 : columnShift false (pieceCol₂ : Col r) = 0 := by
    simp only [columnShift, pieceCol₂, toNat_decide', hv, Bool.false_eq_true, ite_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have h1 := (pathElt_piece (r := r) (a := fun φ ↦ z (h + φ)) (t := 1) hr).elt
  simp only [pieceCols, pathElt, columnElt, one_zpow, mul_one, Bool.not_false, Bool.not_true,
    add_zero] at h1
  simp only [pieceCols, pathSign, s0, Bool.not_false, Bool.not_true, s1, s2, add_zero, mul_one]
  rw [h1]

theorem pathShift_piece (hr : 2 ≤ r) : pathShift false (pieceCols : List (Col r)) = 0 := by
  have h := (pathElt_piece (r := r) (a := fun _ ↦ 1) (t := Multiplicative.ofAdd (1 : ℤ)) hr).elt
  rw [pathElt_eq_ofAdd, inv_one, mul_one] at h
  exact Multiplicative.ofAdd.injective h

omit [NeZero r] in
theorem pathShift_replicate (e : Bool) (k : ℕ) :
    pathShift e (List.replicate k (fullCol : Col r)) = 0 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pathShift, ih]
    simp [columnShift, fullCol, noMask]

/-! ### Sums with signs -/

/-- The sum of the weights with signs over the states of `k` columns to the right end that begin at
the chirality `h` and end at `W`. -/
noncomputable def signSum (z : ℤ → ℤˣ) (u : ℝ≥0) (W : ℤ) (k : ℕ) (e : Bool) (m : Mask r) (h : ℤ) :
    ℝ :=
  ∑ q ∈ paths k m, if endMask m q = noMask ∧ h + pathShift e q = W then
    (u : ℝ) ^ pathShift e q * ((pathSign z e h m q : ℤ) : ℝ) else 0

theorem abs_sign (v : ℤˣ) : |((v : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or v with h | h <;> simp [h]

theorem abs_signSum_le_stateSum (z : ℤ → ℤˣ) (u : ℝ≥0) (W : ℤ) (k : ℕ) (e : Bool) (m : Mask r)
    (h : ℤ) : |signSum z u W k e m h| ≤ stateSum u k e m := by
  rw [signSum, stateSum]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ ?_)
  by_cases h1 : endMask m q = noMask
  · by_cases h2 : h + pathShift e q = W
    · rw [ite_eq_left (And.intro h1 h2), ite_eq_left h1, abs_mul, abs_sign, mul_one,
        abs_of_nonneg (zpow_nonneg u.coe_nonneg _), NNReal.coe_zpow]
    · rw [ite_eq_right fun h ↦ h2 h.2, ite_eq_left h1, abs_zero]
      exact zpow_nonneg u.coe_nonneg _
  · rw [ite_eq_right fun h ↦ h1 h.1, ite_eq_right h1, abs_zero, NNReal.coe_zero]

/-- The sum vanishes if the end cannot be reached. -/
theorem signSum_eq_zero (z : ℤ → ℤˣ) (u : ℝ≥0) {W : ℤ} {k : ℕ} (e : Bool) (m : Mask r) {h : ℤ}
    (hW : h + k < W) : signSum z u W k e m h = 0 := by
  refine sum_eq_zero fun q hq ↦ ite_eq_right fun h1 ↦ ?_
  have h2 := (abs_le.1 (abs_pathShift_le e q)).2
  rw [(mem_paths.1 hq).1] at h2
  have := h1.2
  omega

theorem signSum_add (z : ℤ → ℤˣ) {u : ℝ≥0} (hu : u ≠ 0) (W : ℤ) {j : ℕ} (hj : Even j) (k : ℕ)
    (m : Mask r) (h : ℤ) : signSum z u W (j + k) false m h = ∑ p ∈ paths j m,
      (u : ℝ) ^ pathShift false p * ((pathSign z false h m p : ℤ) : ℝ) *
        signSum z u W k false (endMask m p) (h + pathShift false p) := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  rw [signSum, sum_paths_add]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [signSum, mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [endMask_append, pathShift_append, pathSign_append, (mem_paths.1 hp).1, xor_even hj,
    zpow_add₀ hu', add_assoc]
  split_ifs
  · push_cast
    ring
  · simp

/-! ### One block with a cancellation -/

/-- The length of a block: a piece of four columns and the columns that lead to it. -/
noncomputable def signBlock (r : ℕ) [NeZero r] : ℕ := closingLength r + 4

theorem even_signBlock : Even (signBlock r) := even_closingLength.add ⟨2, rfl⟩

/-- The constant for one block with signs. -/
noncomputable def signBound (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ≥0 :=
  pathBound r (signBlock r + closingLength r) * V ^ (signBlock r + closingLength r) *
    V ^ closingLength r * V ^ closingLength r

/-- The factor for one block with signs. -/
noncomputable def signFactor (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ :=
  1 - 2 / ((signBound r V : ℝ) + 2)

theorem signFactor_nonneg (V : ℝ≥0) : 0 ≤ signFactor r V := by
  have h : (0 : ℝ) ≤ signBound r V := NNReal.coe_nonneg _
  rw [signFactor, sub_nonneg, div_le_one (by linarith)]
  linarith

theorem signFactor_lt_one (V : ℝ≥0) : signFactor r V < 1 := by
  have h : (0 : ℝ) ≤ signBound r V := NNReal.coe_nonneg _
  have : 0 < 2 / ((signBound r V : ℝ) + 2) := by positivity
  rw [signFactor]
  linarith

/-- If the signs alternate where the piece can begin, two contributions to a block cancel. -/
theorem abs_signSum_block_le (hr : 2 ≤ r) (z : ℤ → ℤˣ) {u V : ℝ≥0} (hu : WeightLE u V) (W : ℤ)
    (k : ℕ) {m : Mask r} (hm : Reachable m) {h : ℤ} {a : ℝ} (ha : 0 ≤ a)
    (hz : ∀ φ : ℤ, |φ - h| ≤ closingLength r → z (φ + 1) = -z φ)
    (hk : ∀ m' : Mask r, Reachable m' → ∀ h', |h' - h| ≤ signBlock r →
      |signSum z u W (closingLength r + k) false m' h'| ≤
        stateSum u (closingLength r + k) false m' * a) :
    |signSum z u W (signBlock r + (closingLength r + k)) false m h| ≤
      stateSum u (signBlock r + (closingLength r + k)) false m * (signFactor r V * a) := by
  classical
  obtain ⟨q, hq, he⟩ := exists_closing hm
  obtain ⟨hql, hqp⟩ := mem_paths.1 hq
  have hqs := abs_pathShift_le false q
  rw [hql] at hqs
  have hxor : xor false (decide (q.length % 2 = 1)) = false := by
    rw [hql]
    exact xor_even even_closingLength
  have hu0 : (0 : ℝ) < u := by
    have := pos_iff_ne_zero.2 hu.ne_zero
    exact_mod_cast this
  -- the two sequences of columns
  let p₁ : List (Col r) := q ++ pieceCols
  let p₂ : List (Col r) := q ++ List.replicate 4 fullCol
  have m₁ : p₁ ∈ paths (signBlock r) m := by
    refine mem_paths_of (by simp [p₁, hql, signBlock, pieceCols]) ?_
    rw [isPath_append, he]
    exact And.intro hqp (isPath_piece hr)
  have m₂ : p₂ ∈ paths (signBlock r) m := by
    refine mem_paths_of (by simp [p₂, hql, signBlock]) ?_
    rw [isPath_append, he]
    exact And.intro hqp (isPath_replicate 4).1
  have t₁ : pathShift false p₁ = pathShift false q := by
    rw [pathShift_append, hxor, pathShift_piece hr, add_zero]
  have t₂ : pathShift false p₂ = pathShift false q := by
    rw [pathShift_append, pathShift_replicate, add_zero]
  have e₁ : endMask m p₁ = noMask := by
    rw [endMask_append, he]
    rfl
  have e₂ : endMask m p₂ = noMask := by rw [endMask_append, he, (isPath_replicate 4).2]
  have g₁ : pathSign z false h m p₁ = -pathSign z false h m q := by
    rw [pathSign_append, hxor, he, pathSign_piece hr, hz _ (by simpa using hqs)]
    simp
  have g₂ : pathSign z false h m p₂ = pathSign z false h m q := by
    rw [pathSign_append, hxor, he, pathSign_replicate, mul_one]
  have hne : p₁ ≠ p₂ := by
    intro h1
    rw [h1, g₂] at g₁
    rcases Int.units_eq_one_or (pathSign z false h m q) with h2 | h2 <;>
      rw [h2] at g₁ <;> exact absurd g₁ (by decide)
  let S : Finset (List (Col r)) := {p₁, p₂}
  have hS : S ⊆ paths (signBlock r) m := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact m₁
    · rwa [mem_singleton.1 hp]
  set k' := closingLength r + k with hk'
  -- the sum of the weights
  have hZ : (stateSum u (signBlock r + k') false m : ℝ) =
      ∑ p ∈ paths (signBlock r) m \ S, (u : ℝ) ^ pathShift false p *
        stateSum u k' false (endMask m p) +
          2 * ((u : ℝ) ^ pathShift false q * stateSum u k' false (noMask : Mask r)) := by
    have h1 := stateSum_add hu.ne_zero (signBlock r) k' false m
    rw [xor_even even_signBlock, ← sum_sdiff hS, sum_pair hne, t₁, t₂, e₁, e₂] at h1
    rw [h1]
    push_cast
    ring
  have hsum : signSum z u W (signBlock r + k') false m h =
      ∑ p ∈ paths (signBlock r) m \ S, (u : ℝ) ^ pathShift false p *
        ((pathSign z false h m p : ℤ) : ℝ) *
          signSum z u W k' false (endMask m p) (h + pathShift false p) := by
    rw [signSum_add z hu.ne_zero W even_signBlock, ← sum_sdiff hS, sum_pair hne, t₁, t₂, e₁, e₂,
      g₁, g₂]
    push_cast
    ring
  have hrest : |signSum z u W (signBlock r + k') false m h| ≤
      (∑ p ∈ paths (signBlock r) m \ S, (u : ℝ) ^ pathShift false p *
        stateSum u k' false (endMask m p)) * a := by
    rw [hsum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
    obtain ⟨h1, h2⟩ := mem_paths.1 (mem_sdiff.1 hp).1
    have h3 := abs_pathShift_le false p
    rw [h1] at h3
    rw [abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg (zpow_nonneg hu0.le _), mul_assoc]
    refine mul_le_mul_of_nonneg_left (hk _ (hm.of_isPath h2) _ ?_) (zpow_nonneg hu0.le _)
    simpa using h3
  -- the two contributions are a fixed part of the sum
  have hpart : (stateSum u (signBlock r + k') false m : ℝ) ≤ signBound r V *
      ((u : ℝ) ^ pathShift false q * stateSum u k' false (noMask : Mask r)) := by
    have h1 := stateSum_add_le hu ((even_signBlock (r := r)).add (even_closingLength (r := r))) k hm
    have h2 := hu.zpow_le (n := -pathShift false q) (k := closingLength r) (by rwa [abs_neg])
    have h3 : 1 ≤ V ^ closingLength r * u ^ pathShift false q := by
      calc 1 = u ^ (-pathShift false q) * u ^ pathShift false q := by
            rw [← zpow_add₀ hu.ne_zero, neg_add_cancel, zpow_zero]
        _ ≤ _ := by gcongr
    rw [add_assoc, ← hk'] at h1
    have h4 : stateSum u (signBlock r + k') false m ≤ signBound r V *
        (u ^ pathShift false q * stateSum u k' false (noMask : Mask r)) := by
      refine h1.trans ?_
      calc _ = pathBound r (signBlock r + closingLength r) *
            V ^ (signBlock r + closingLength r) * V ^ closingLength r * 1 *
              stateSum u k' false (noMask : Mask r) := by ring
        _ ≤ pathBound r (signBlock r + closingLength r) *
            V ^ (signBlock r + closingLength r) * V ^ closingLength r *
              (V ^ closingLength r * u ^ pathShift false q) *
                stateSum u k' false (noMask : Mask r) := by gcongr
        _ = _ := by rw [signBound]; ring
    exact_mod_cast h4
  refine hrest.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ha
  generalize (∑ p ∈ paths (signBlock r) m \ S, (u : ℝ) ^ pathShift false p *
    stateSum u k' false (endMask m p)) = R at hZ
  have hN : (0 : ℝ) ≤ (u : ℝ) ^ pathShift false q * stateSum u k' false (noMask : Mask r) :=
    mul_nonneg (zpow_nonneg hu0.le _) (NNReal.coe_nonneg _)
  generalize (u : ℝ) ^ pathShift false q * stateSum u k' false (noMask : Mask r) = N
    at hZ hpart hN
  have hB : (0 : ℝ) ≤ signBound r V := NNReal.coe_nonneg _
  generalize (stateSum u (signBlock r + k') false m : ℝ) = M at hZ hpart
  rw [signFactor]
  generalize (signBound r V : ℝ) = D at hB hpart
  have h5 : M * (2 / (D + 2)) ≤ 2 * N := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith [mul_sub M 1 (2 / (D + 2))]

/-! ### All levels -/

/-- The chirality that belongs to the level `j`. -/
noncomputable def level (r : ℕ) [NeZero r] (j : ℕ) : ℤ := 4 * signBlock r * (j + 1)

/-- The signs alternate near the level `j`. -/
def Alternates (r : ℕ) [NeZero r] (z : ℤ → ℤˣ) (j : ℕ) : Prop :=
  ∀ φ : ℤ, level r j - signBlock r ≤ φ → φ < level r j + 2 * signBlock r → z (φ + 1) = -z φ

/-- **The gain at every level where the signs alternate.** -/
theorem abs_signSum_le (hr : 2 ≤ r) (z : ℤ → ℤˣ) {u V : ℝ≥0} (hu : WeightLE u V) {W : ℤ} {K : ℕ}
    (hW : level r K ≤ W) (g : ℕ → ℝ) (hg0 : ∀ j, 0 ≤ g j)
    (hg : ∀ j < K, g j = 1 ∨ (g j = signFactor r V ∧ Alternates r z j)) (n k : ℕ)
    (hkB : closingLength r + k ≤ 2 * signBlock r) {m : Mask r} (hm : Reachable m) {j : ℕ}
    (hj : j ≤ K) {h : ℤ} (hh : h < level r j + signBlock r) :
    |signSum z u W (signBlock r * n + (closingLength r + k)) false m h| ≤
      stateSum u (signBlock r * n + (closingLength r + k)) false m * ∏ i ∈ Ico j K, g i := by
  have hlevel (j : ℕ) : level r (j + 1) = level r j + 4 * signBlock r := by
    simp only [level]
    push_cast
    ring
  have hmono {i i' : ℕ} (h : i ≤ i') : level r i ≤ level r i' := by
    have : (i : ℤ) ≤ i' := by exact_mod_cast h
    simp only [level]
    gcongr
  have hprod (j : ℕ) : 0 ≤ ∏ i ∈ Ico j K, g i := prod_nonneg fun i _ ↦ hg0 i
  induction n generalizing m j h with
  | zero =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · simpa using abs_signSum_le_stateSum z u W _ false m h
    · have h1 := hmono (Nat.succ_le_of_lt hj)
      rw [Nat.succ_eq_add_one, hlevel] at h1
      rw [signSum_eq_zero z u false m (by push_cast; omega), abs_zero]
      exact mul_nonneg (NNReal.coe_nonneg _) (hprod j)
  | succ n ih =>
    have e1 : signBlock r * (n + 1) + (closingLength r + k) =
        signBlock r + (signBlock r * n + (closingLength r + k)) := by ring
    have e2 : signBlock r * n + (closingLength r + k) =
        closingLength r + (signBlock r * n + k) := by ring
    rw [e1]
    -- all sequences of a block with the bound for the level `i`
    have all {i : ℕ} (hi : i ≤ K) (hhi : h + signBlock r < level r i + signBlock r) :
        |signSum z u W (signBlock r + (signBlock r * n + (closingLength r + k))) false m h| ≤
          stateSum u (signBlock r + (signBlock r * n + (closingLength r + k))) false m *
            ∏ i ∈ Ico i K, g i := by
      have h1 := stateSum_add hu.ne_zero (signBlock r) (signBlock r * n + (closingLength r + k))
        false m
      rw [xor_even even_signBlock] at h1
      rw [signSum_add z hu.ne_zero W even_signBlock, h1]
      push_cast
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
      obtain ⟨h2, h3⟩ := mem_paths.1 hp
      have h4 := (abs_le.1 (abs_pathShift_le false p)).2
      rw [h2] at h4
      have h5 : (0 : ℝ) ≤ (u : ℝ) ^ pathShift false p := zpow_nonneg u.coe_nonneg _
      rw [abs_mul, abs_mul, abs_sign, mul_one, abs_of_nonneg h5, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (hm.of_isPath h3) hi (by omega)) h5
    rcases lt_or_ge h (level r j) with h1 | h1
    · exact all hj (by omega)
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · simpa using abs_signSum_le_stateSum z u W _ false m h
    have hl := hlevel j
    rw [prod_eq_prod_Ico_succ_bot hj]
    rcases hg j hj with h2 | ⟨h2, h3⟩
    · rw [h2, one_mul]
      exact all hj (by omega)
    · rw [h2, e2]
      refine abs_signSum_block_le hr z hu W _ hm (hprod _) (fun φ hφ ↦ h3 φ ?_ ?_)
        fun m' hm' h' hh' ↦ ?_
      · have := (abs_le.1 hφ).1
        have hB : (signBlock r : ℤ) = closingLength r + 4 := by simp [signBlock]
        omega
      · have := (abs_le.1 hφ).2
        have hB : (signBlock r : ℤ) = closingLength r + 4 := by simp [signBlock]
        omega
      · rw [← e2]
        have := (abs_le.1 hh').2
        exact ih hm' hj (by rw [Nat.succ_eq_add_one, hl]; omega)

end LGT.BilayerDimer
