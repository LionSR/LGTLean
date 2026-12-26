/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Windows

/-!
# Every fragment of the bilayer dimer model has an exponentially small part of the states

For the bilayer dimer model of arXiv:2011.10055v1 on a cylinder of even circumference `2 r ≥ 4`
there are `C` and `ρ < 1`, depending on `r`, such that for every length `X` every fragment has at
most `C ρ ^ X` times the number of all states (`exists_card_fragment_le`).

**Proof.** The states with a given ordered word and flux are counted by a function on the group
`ShiftGroup`. Reading the columns from the left, the counting function for `j + k` columns is a sum
of translates of those for `k` columns. Its norm in `ℓ²` is at most the number of states. In a
window of columns eight of the translates play ping-pong, and their sum has a norm of at most
`6 < 8` times that of one. Such a window can occur in every block of a fixed length, whatever comes
before, so every block lowers the norm by a fixed factor compared to the number of states.

**Weights.** The same is proved with a weight `u ^ W` for every state, `W` the flux, uniformly for
`u` and `u⁻¹` bounded (`exists_card_fragment_mul_le`). The windows have no flux, so the argument
does not change. The weights are used for the states with a given flux.

The rate that the proof gives is far from the actual one. For the states without flux see
`LGTLean/Models/BilayerDimer/FluxFreeSector.lean`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-- The function that adds up the weights `u ^ W` of the states by their word and flux. -/
noncomputable abbrev wordSum (u : ℝ≥0) (k : ℕ) (e : Bool) (m : Mask r) (g : ShiftGroup) : ℝ≥0 :=
  eltSum (shiftLetter r) shift u k e m g

/-- The norm is at most the sum of the weights. -/
theorem normLE_wordSum (u : ℝ≥0) (k : ℕ) (e : Bool) (m : Mask r) :
    NormLE (wordSum u k e m) (stateSum u k e m) := by
  classical
  have h := NormLE.sum (paths k m)
    (f := fun q g ↦ if endMask m q = noMask ∧ pathElt (shiftLetter r) shift e m q = g
      then u ^ pathShift e q else 0)
    (c := fun q ↦ if endMask m q = noMask then u ^ pathShift e q else 0) fun q _ ↦ ?_
  · rw [stateSum]
    convert h using 1
    funext g
    rw [wordSum, eltSum]
    exact sum_congr rfl fun q _ ↦ by congr
  · by_cases hq : endMask m q = noMask
    · have := (normLE_single (pathElt (shiftLetter r) shift e m q)).const_mul (u ^ pathShift e q)
      simpa [hq, eq_comm] using this
    · simpa [hq] using normLE_zero (Γ := ShiftGroup) 0

/-- **Reading `j` columns.** If the functions for the last `k` columns have norms of at most `c`
times the sum of the weights, and the sum of those over a set `S` of sequences of `j` columns has a
smaller norm `d`, then the whole gains the difference. -/
theorem normLE_add {u : ℝ≥0} (hu : u ≠ 0) (j k : ℕ) (e : Bool) (m : Mask r) {c d : ℝ≥0}
    (S : Finset (List (Col r))) (hS : S ⊆ paths j m)
    (h : ∀ p ∈ paths j m, NormLE (wordSum u k (xor e (j % 2 = 1)) (endMask m p))
      (c * stateSum u k (xor e (j % 2 = 1)) (endMask m p)))
    (h' : NormLE (fun g ↦ ∑ p ∈ S, u ^ pathShift e p *
      wordSum u k (xor e (j % 2 = 1)) (endMask m p)
        ((pathElt (shiftLetter r) shift e m p)⁻¹ * g)) d) :
    ∃ R : ℝ≥0, stateSum u (j + k) e m = R + ∑ p ∈ S,
        u ^ pathShift e p * stateSum u k (xor e (j % 2 = 1)) (endMask m p) ∧
      NormLE (wordSum u (j + k) e m) (c * R + d) := by
  classical
  refine ⟨∑ p ∈ paths j m \ S,
    u ^ pathShift e p * stateSum u k (xor e (j % 2 = 1)) (endMask m p), ?_, ?_⟩
  · rw [stateSum_add hu, sum_sdiff hS]
  · have h1 := NormLE.sum (paths j m \ S)
      (f := fun p g ↦ u ^ pathShift e p * wordSum u k (xor e (j % 2 = 1)) (endMask m p)
        ((pathElt (shiftLetter r) shift e m p)⁻¹ * g))
      (c := fun p ↦ u ^ pathShift e p *
        (c * stateSum u k (xor e (j % 2 = 1)) (endMask m p)))
      fun p hp ↦ ((h p (mem_sdiff.1 hp).1).translate _).const_mul _
    have h2 := h1.add h'
    have e2 : ∑ p ∈ paths j m \ S, u ^ pathShift e p *
        (c * stateSum u k (xor e (j % 2 = 1)) (endMask m p)) = c * ∑ p ∈ paths j m \ S,
          u ^ pathShift e p * stateSum u k (xor e (j % 2 = 1)) (endMask m p) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ mul_left_comm _ _ _
    rw [e2] at h2
    have e1 : wordSum u (j + k) e m = fun g ↦
        (∑ p ∈ paths j m \ S, u ^ pathShift e p *
          wordSum u k (xor e (j % 2 = 1)) (endMask m p)
            ((pathElt (shiftLetter r) shift e m p)⁻¹ * g)) +
        ∑ p ∈ S, u ^ pathShift e p * wordSum u k (xor e (j % 2 = 1)) (endMask m p)
          ((pathElt (shiftLetter r) shift e m p)⁻¹ * g) := by
      funext g
      rw [sum_sdiff hS]
      exact eltSum_add _ _ hu j k e m g
    rw [e1]
    exact h2

/-- The windows are different sequences of columns. -/
theorem windowCols_injective (hr : 2 ≤ r) :
    Function.Injective (windowCols : _ → List (Col r)) := by
  intro b b' h
  refine shiftWord_injective hr ?_
  rw [← (closedPath_windowCols hr b).elt, ← (closedPath_windowCols hr b').elt, h]

theorem even_windowLength (r : ℕ) : Even (windowLength r) :=
  ⟨3 * (4 * r + 4), by rw [windowLength]; ring⟩

omit [NeZero r] in
theorem xor_even {j : ℕ} (hj : Even j) : xor false (decide (j % 2 = 1)) = false := by
  have := Nat.even_iff.1 hj
  simp [this]

/-- **One window.** The windows have no flux, so all of them have the weight `1`. -/
theorem normLE_window (hr : 2 ≤ r) {u : ℝ≥0} (hu : u ≠ 0) (k : ℕ) {c : ℝ≥0}
    (h : ∀ m : Mask r, Reachable m →
      NormLE (wordSum u k false m) (c * stateSum u k false m)) :
    ∃ R : ℝ≥0, stateSum u (windowLength r + k) false (noMask : Mask r) =
        R + 8 * stateSum u k false (noMask : Mask r) ∧
      NormLE (wordSum u (windowLength r + k) false (noMask : Mask r))
        (c * R + 6 * (c * stateSum u k false (noMask : Mask r))) := by
  classical
  have hw := closedPath_windowCols hr
  have hp := xor_even (even_windowLength r)
  have hs := pathShift_windowCols hr
  have h1 := normLE_add hu (windowLength r) k false (noMask : Mask r) (c := c)
    (d := 6 * (c * stateSum u k false (noMask : Mask r))) (univ.image windowCols) ?_ ?_ ?_
  · obtain ⟨R, hR, h2⟩ := h1
    refine ⟨R, ?_, h2⟩
    rw [hR, sum_image (windowCols_injective hr).injOn, hp]
    simp [(hw _).endMask_eq, hs]
  · intro p hp
    obtain ⟨b, -, rfl⟩ := mem_image.1 hp
    exact mem_paths_of (length_windowCols b) (hw b).isPath
  · intro p hp'
    rw [hp]
    exact h _ (reachable_noMask.of_isPath (mem_paths.1 hp').2)
  · rw [hp]
    have h2 := (pingPong_shiftWord hr).normLE (h noMask reachable_noMask) (d := 6) (by norm_num)
    simp only [sum_image (windowCols_injective hr).injOn, (hw _).endMask_eq, (hw _).elt, hs,
      zpow_zero, one_mul]
    exact h2

/-- The length of a block: a window and the columns that lead to it from any set. -/
noncomputable def blockLength (r : ℕ) [NeZero r] : ℕ := closingLength r + windowLength r

theorem blockLength_pos : 0 < blockLength r := by
  rw [blockLength, windowLength]
  omega

/-- **One block**, after any mask that occurs. The weight `b` is the one of the columns that lead to
the window. -/
theorem normLE_block (hr : 2 ≤ r) {u : ℝ≥0} (hu : u ≠ 0) (k : ℕ) {c : ℝ≥0}
    (h : ∀ m : Mask r, Reachable m → NormLE (wordSum u k false m) (c * stateSum u k false m))
    {m : Mask r} (hm : Reachable m) :
    ∃ (R : ℝ≥0) (n : ℤ), |n| ≤ closingLength r ∧ stateSum u (blockLength r + k) false m =
        R + u ^ n * (8 * stateSum u k false (noMask : Mask r)) ∧
      NormLE (wordSum u (blockLength r + k) false m)
        (c * R + u ^ n * (6 * (c * stateSum u k false (noMask : Mask r)))) := by
  classical
  obtain ⟨R, hR, hN⟩ := normLE_window hr hu k h
  obtain ⟨q, hq, he⟩ := exists_closing hm
  have hp := xor_even (even_closingLength (r := r))
  have gen {m : Mask r} (hm : Reachable m) : NormLE (wordSum u (windowLength r + k) false m)
      (c * stateSum u (windowLength r + k) false m) := by
    obtain ⟨R', hR', h'⟩ := normLE_add hu (windowLength r) k false m (c := c) (d := 0) ∅
      (empty_subset _)
      (fun p hp ↦ by
        rw [xor_even (even_windowLength r)]
        exact h _ (hm.of_isPath (mem_paths.1 hp).2))
      (by simpa using normLE_zero (Γ := ShiftGroup) 0)
    rw [hR']
    simpa using h'
  obtain ⟨R', hR', h'⟩ := normLE_add hu (closingLength r) (windowLength r + k) false m (c := c)
    (d := u ^ pathShift false q *
      (c * R + 6 * (c * stateSum u k false (noMask : Mask r)))) {q} (singleton_subset_iff.2 hq)
    (fun p hp' ↦ by
      rw [hp]
      exact gen (hm.of_isPath (mem_paths.1 hp').2))
    (by
      rw [hp]
      simp only [sum_singleton, he]
      exact (hN.translate _).const_mul _)
  have e1 : closingLength r + (windowLength r + k) = blockLength r + k := by
    rw [blockLength, add_assoc]
  rw [sum_singleton, he, hp, hR, e1] at hR'
  rw [e1] at h'
  refine ⟨R' + u ^ pathShift false q * R, pathShift false q, ?_, ?_, ?_⟩
  · have := abs_pathShift_le false q
    rwa [(mem_paths.1 hq).1] at this
  · rw [hR']
    ring
  · have e2 : c * (R' + u ^ pathShift false q * R) +
        u ^ pathShift false q * (6 * (c * stateSum u k false (noMask : Mask r))) =
          c * R' + u ^ pathShift false q *
            (c * R + 6 * (c * stateSum u k false (noMask : Mask r))) := by ring
    rw [e2]
    exact h'

/-- A number of sequences of `j` columns that is not exceeded after any mask. -/
def pathBound (r : ℕ) [NeZero r] (j : ℕ) : ℕ := univ.sup fun m : Mask r ↦ #(paths j m)

theorem card_paths_le (j : ℕ) (m : Mask r) : #(paths j m) ≤ pathBound r j :=
  le_sup (f := fun m : Mask r ↦ #(paths j m)) (mem_univ m)

-- the bound is a number that must not be computed
attribute [irreducible] pathBound

/-- Up to a constant, there are at most as many states after any mask that occurs as after the empty
one, with a fixed number of columns less. -/
theorem pathCount_le (j k : ℕ) {m : Mask r} (hm : Reachable m) :
    pathCount (j + k) m ≤ pathBound r j * pathCount (closingLength r + k) (noMask : Mask r) := by
  have h1 {m' : Mask r} (hm' : Reachable m') :
      pathCount k m' ≤ pathCount (closingLength r + k) (noMask : Mask r) := by
    obtain ⟨q, hq, he⟩ := exists_opening hm'
    rw [pathCount_add, ← he]
    exact single_le_sum (f := fun p ↦ pathCount k (endMask noMask p)) (fun _ _ ↦ Nat.zero_le _) hq
  rw [pathCount_add]
  calc _ ≤ ∑ _p ∈ paths j m, pathCount (closingLength r + k) (noMask : Mask r) :=
        sum_le_sum fun p hp ↦ h1 (hm.of_isPath (mem_paths.1 hp).2)
    _ = #(paths j m) * pathCount (closingLength r + k) (noMask : Mask r) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_paths_le j m)

/-- The weights `u ^ n` are bounded if `u` and `u⁻¹` are. -/
structure WeightLE (u V : ℝ≥0) : Prop where
  ne_zero : u ≠ 0
  le : u ≤ V
  inv_le : u⁻¹ ≤ V
  one_le : 1 ≤ V

omit [NeZero r] in
theorem WeightLE.zpow_le {u V : ℝ≥0} (h : WeightLE u V) {n : ℤ} {k : ℕ} (hn : |n| ≤ k) :
    u ^ n ≤ V ^ k := by
  have h1 (x : ℝ≥0) (hx : x ≤ V) (i : ℕ) (hi : i ≤ k) : x ^ i ≤ V ^ k :=
    (pow_le_pow_left₀ zero_le hx i).trans (pow_le_pow_right₀ h.one_le hi)
  obtain ⟨i, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact h1 u h.le i (by simpa using hn)
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact h1 _ h.inv_le i (by simpa using hn)

/-- After any mask that occurs, there is at most a constant more than after the empty one. -/
theorem stateSum_le {u V : ℝ≥0} (h : WeightLE u V) (k : ℕ) {m : Mask r} (hm : Reachable m) :
    stateSum u k false m ≤
      V ^ closingLength r * stateSum u (closingLength r + k) false (noMask : Mask r) := by
  obtain ⟨q, hq, he⟩ := exists_opening hm
  have h1 : u ^ pathShift false q * stateSum u k false m ≤
      stateSum u (closingLength r + k) false (noMask : Mask r) := by
    rw [stateSum_add h.ne_zero, ← he, xor_even even_closingLength]
    exact single_le_sum
      (f := fun p ↦ u ^ pathShift false p * stateSum u k false (endMask noMask p))
      (fun _ _ ↦ zero_le) hq
  have h2 : u ^ (-pathShift false q) ≤ V ^ closingLength r := by
    refine h.zpow_le ?_
    have := abs_pathShift_le false q
    rwa [(mem_paths.1 hq).1, ← abs_neg] at this
  calc stateSum u k false m
      = u ^ (-pathShift false q) * (u ^ pathShift false q * stateSum u k false m) := by
        rw [← mul_assoc, ← zpow_add₀ h.ne_zero, neg_add_cancel, zpow_zero, one_mul]
    _ ≤ _ := by gcongr

/-- The sum of the weights of the sequences of `j` columns. -/
theorem sum_weight_le {u V : ℝ≥0} (h : WeightLE u V) (j : ℕ) (e : Bool) (m : Mask r) :
    ∑ p ∈ paths j m, u ^ pathShift e p ≤ pathBound r j * V ^ j := by
  calc _ ≤ ∑ _p ∈ paths j m, V ^ j := sum_le_sum fun p hp ↦ h.zpow_le (by
        have := abs_pathShift_le e p
        rwa [(mem_paths.1 hp).1] at this)
    _ = #(paths j m) * V ^ j := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact card_paths_le j m

theorem stateSum_add_le {u V : ℝ≥0} (h : WeightLE u V) {j : ℕ} (hj : Even j) (k : ℕ)
    {m : Mask r} (hm : Reachable m) : stateSum u (j + k) false m ≤ pathBound r j * V ^ j *
      (V ^ closingLength r * stateSum u (closingLength r + k) false (noMask : Mask r)) := by
  rw [stateSum_add h.ne_zero, xor_even hj]
  calc _ ≤ ∑ p ∈ paths j m, u ^ pathShift false p *
        (V ^ closingLength r * stateSum u (closingLength r + k) false (noMask : Mask r)) := by
        refine sum_le_sum fun p hp ↦ ?_
        gcongr
        exact stateSum_le h k (hm.of_isPath (mem_paths.1 hp).2)
    _ ≤ _ := by
        rw [← sum_mul]
        gcongr
        exact sum_weight_le h j false m

/-- The constant for one block, for weights bounded by `V`. -/
noncomputable def blockBound (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ≥0 :=
  pathBound r (blockLength r + closingLength r) * V ^ (blockLength r + closingLength r) *
    V ^ closingLength r * V ^ closingLength r

/-- The factor for one block. -/
noncomputable def blockFactor (r : ℕ) [NeZero r] (V : ℝ≥0) : ℝ≥0 := 1 - 2 / (blockBound r V + 2)

theorem blockFactor_add (V : ℝ≥0) : blockFactor r V + 2 / (blockBound r V + 2) = 1 := by
  refine tsub_add_cancel_of_le ?_
  rw [div_le_one (by positivity)]
  exact le_add_self

theorem blockFactor_lt_one (V : ℝ≥0) : blockFactor r V < 1 := by
  have h := blockFactor_add (r := r) V
  have : (0 : ℝ≥0) < 2 / (blockBound r V + 2) := by positivity
  calc blockFactor r V < blockFactor r V + 2 / (blockBound r V + 2) := lt_add_of_pos_right _ this
    _ = 1 := h

omit [NeZero r] in
theorem block_step {θ B R N M b : ℝ≥0} (hθ : θ + 2 / (B + 2) = 1) (hR : M = R + b * (8 * N))
    (h2 : M ≤ B * (b * N)) : R + b * (6 * N) ≤ θ * M := by
  have h3 : 2 / (B + 2) * M ≤ 2 * (b * N) := by
    calc _ ≤ 2 / (B + 2) * ((B + 2) * (b * N)) := by
          gcongr
          exact h2.trans (by gcongr; exact le_self_add)
      _ = 2 * (b * N) := by field_simp
  have h7 : R + b * (6 * N) + 2 * (b * N) = θ * M + 2 / (B + 2) * M := by
    rw [← add_mul, hθ, one_mul, hR]
    ring
  have h8 : R + b * (6 * N) + 2 * (b * N) ≤ θ * M + 2 * (b * N) := by
    rw [h7]
    gcongr
  exact le_of_add_le_add_right h8

theorem even_blockLength : Even (blockLength r) := even_closingLength.add (even_windowLength r)

/-- **Every block lowers the norm by the same factor**, compared to the sum of the weights. -/
theorem normLE_wordSum_blocks (hr : 2 ≤ r) {u V : ℝ≥0} (hu : WeightLE u V) (n k : ℕ)
    {m : Mask r} (hm : Reachable m) :
    NormLE (wordSum u (blockLength r * n + (closingLength r + k)) false m)
      (blockFactor r V ^ n * stateSum u (blockLength r * n + (closingLength r + k)) false m) := by
  induction n generalizing m with
  | zero => simpa using normLE_wordSum u (closingLength r + k) false m
  | succ n ih =>
    have e1 : blockLength r * (n + 1) + (closingLength r + k) =
        blockLength r + (blockLength r * n + (closingLength r + k)) := by ring
    have e2 : blockLength r * n + (closingLength r + k) =
        closingLength r + (blockLength r * n + k) := by ring
    have e3 : blockLength r + (blockLength r * n + (closingLength r + k)) =
        blockLength r + closingLength r + (blockLength r * n + k) := by ring
    obtain ⟨R, i, hi, hR, h⟩ := normLE_block hr hu.ne_zero
      (blockLength r * n + (closingLength r + k)) (fun m hm ↦ ih hm) hm
    have h2 := stateSum_add_le hu ((even_blockLength (r := r)).add (even_closingLength (r := r)))
      (blockLength r * n + k) hm
    rw [← e2, ← e3] at h2
    rw [e1]
    refine h.mono ?_
    have h3 : 1 ≤ V ^ closingLength r * u ^ i := by
      have := hu.zpow_le (n := -i) (k := closingLength r) (by rwa [abs_neg])
      calc 1 = u ^ (-i) * u ^ i := by
            rw [← zpow_add₀ hu.ne_zero, neg_add_cancel, zpow_zero]
        _ ≤ _ := by gcongr
    generalize stateSum u (blockLength r * n + (closingLength r + k)) false (noMask : Mask r) = N
      at hR h2 ⊢
    generalize stateSum u (blockLength r + (blockLength r * n + (closingLength r + k))) false m = M
      at hR h2 ⊢
    have h4 : M ≤ blockBound r V * (u ^ i * N) := by
      refine h2.trans ?_
      calc _ = pathBound r (blockLength r + closingLength r) *
            V ^ (blockLength r + closingLength r) * V ^ closingLength r * 1 * N := by ring
        _ ≤ pathBound r (blockLength r + closingLength r) *
            V ^ (blockLength r + closingLength r) * V ^ closingLength r *
              (V ^ closingLength r * u ^ i) * N := by gcongr
        _ = _ := by rw [blockBound]; ring
    calc _ = blockFactor r V ^ n * (R + u ^ i * (6 * N)) := by ring
      _ ≤ blockFactor r V ^ n * (blockFactor r V * M) := by
          gcongr
          exact block_step (blockFactor_add V) hR h4
      _ = _ := by ring

/-! ### Fragments -/

/-- The ordered word of a state in the group with the shift, times `t ^ W`. -/
noncomputable def shiftedWord (X : ℕ) (s : Occupation (2 * r)) : ShiftGroup :=
  word (shiftLetter r) X s * shift ^ flux X s 0

theorem Connected.shiftedWord_eq {X : ℕ} {s s' : State X (2 * r)} (h : Connected X s s') :
    shiftedWord X s.val = shiftedWord X s'.val := by
  rw [shiftedWord, shiftedWord, Connected.word_eq commute_shiftLetter h, h.conserved.1]

/-- The number of states with a given word and flux, times their weight. -/
theorem card_word_mul_eq (u : ℝ≥0) (X : ℕ) (g : ShiftGroup) [DecidablePred fun s :
    State X (2 * r) ↦ shiftedWord X s.val = g] :
    (#{s : State X (2 * r) | shiftedWord X s.val = g} : ℝ≥0) * u ^ g.right.toAdd =
      wordSum u X false (noMask : Mask r) g := by
  classical
  have e : wordSum u X false (noMask : Mask r) g = ∑ q ∈ paths X (noMask : Mask r) with
      endMask noMask q = noMask ∧ pathElt (shiftLetter r) shift false noMask q = g,
        u ^ g.right.toAdd := by
    rw [sum_filter, wordSum, eltSum]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases h : endMask noMask q = noMask ∧ pathElt (shiftLetter r) shift false noMask q = g
    · rw [ite_eq_left h, ite_eq_left h, ← h.2, pathElt_right, toAdd_ofAdd]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [e, sum_const, nsmul_eq_mul]
  congr 2
  refine card_bij (fun s _ ↦ colsFrom s.val 0 X) (fun s hs ↦ ?_) (fun s _ s' _ h ↦
    colsFrom_injective h) fun q hq ↦ ?_
  · have h1 := mem_filter.1 ((stateEquiv X) s).property
    refine mem_filter.2 (And.intro h1.1 (And.intro h1.2 ?_))
    rw [pathElt_colsOf shift_mul_letter s.property]
    exact (mem_filter.1 hs).2
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
    obtain ⟨s, hs⟩ := (stateEquiv X).surjective ⟨q, mem_filter.2 (And.intro h1 h2)⟩
    have hs' : colsFrom s.val 0 X = q := congrArg Subtype.val hs
    refine ⟨s, mem_filter.2 (And.intro (mem_univ _) ?_), hs'⟩
    rw [← h3, ← hs', pathElt_colsOf shift_mul_letter s.property]
    rfl

theorem shiftedWord_right {X : ℕ} (s : State X (2 * r)) :
    (shiftedWord X s.val).right.toAdd = flux X s.val 0 := by
  rw [shiftedWord, ← pathElt_colsOf shift_mul_letter s.property, pathElt_right,
    pathShift_colsOf s.property, toAdd_ofAdd]

/-- The fragment of a state. -/
def fragment {X Y : ℕ} (s : State X Y) : Set (State X Y) := {s' | Connected X s s'}

/-- A bound for the function on the group is one for the fragments. -/
theorem ncard_fragment_mul_le {u c : ℝ≥0} {X : ℕ}
    (h : NormLE (wordSum u X false (noMask : Mask r)) c) (s : State X (2 * r)) :
    ((fragment s).ncard : ℝ≥0) * u ^ flux X s.val 0 ≤ c := by
  classical
  have h1 : fragment s ⊆
      ↑({s' | shiftedWord X s'.val = shiftedWord X s.val} : Finset (State X (2 * r))) := by
    intro s' h
    simpa using h.shiftedWord_eq.symm
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  have h3 := card_word_mul_eq (r := r) u X (shiftedWord X s.val)
  rw [shiftedWord_right] at h3
  refine le_trans ?_ (h.apply_le (shiftedWord X s.val))
  rw [← h3]
  gcongr

/-- A bound by powers of a number below `1` for every block gives an exponential one. -/
theorem exists_pow_div_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (T K : ℕ) (hT : 0 < T) :
    ∃ C ρ : ℝ, 1 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ X, K ≤ X → θ ^ ((X - K) / T) ≤ C * ρ ^ X) ∧
      ∀ X, X < K → 1 ≤ C * ρ ^ X := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  -- Bernoulli's inequality replaces the root of order `T`
  let ρ : ℝ := 1 - (1 - θ) / T
  have h01 : (1 - θ) / T ≤ 1 - θ := div_le_self (by linarith) hT1
  have hρ1 : ρ < 1 := by
    have : 0 < (1 - θ) / T := div_pos (by linarith) (by linarith)
    simp only [ρ]
    linarith
  have hρ0' : θ ≤ ρ := by simp only [ρ]; linarith
  have hρT : θ ≤ ρ ^ T := by
    have := one_add_mul_le_pow (a := -((1 - θ) / T)) (by linarith) T
    have e : (1 : ℝ) + -((1 - θ) / T) = ρ := by simp only [ρ]; ring
    rw [e, mul_neg, mul_div_cancel₀ _ (by linarith)] at this
    linarith
  -- a number between `ρ` and `1` that is positive
  let σ : ℝ := (1 + ρ) / 2
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσ : θ ≤ σ ^ T := hρT.trans (pow_le_pow_left₀ (by linarith) (by simp only [σ]; linarith) T)
  refine ⟨(σ ^ (T + K))⁻¹, σ, ?_, hσ0, hσ1, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hσ0.le hσ1.le)
  · rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hdiv := Nat.div_add_mod (X - K) T
    have hmod := Nat.mod_lt (X - K) hT
    calc θ ^ ((X - K) / T) * σ ^ (T + K) ≤ (σ ^ T) ^ ((X - K) / T) * σ ^ (T + K) := by gcongr
      _ = σ ^ (T * ((X - K) / T) + (T + K)) := by rw [← pow_mul, ← pow_add]
      _ ≤ σ ^ X := pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)
  · rw [← div_eq_inv_mul, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)

/-- **Every fragment has an exponentially small part of the sum of the weights** `u ^ W`, uniformly
for `u` and `u⁻¹` bounded. -/
theorem exists_card_fragment_mul_le (hr : 2 ≤ r) (V : ℝ≥0) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ u, WeightLE u V → ∀ (X : ℕ) (s : State X (2 * r)),
      ((fragment s).ncard : ℝ) * (u : ℝ) ^ flux X s.val 0 ≤
        C * ρ ^ X * stateSum u X false (noMask : Mask r) := by
  obtain ⟨C, ρ, -, h0, h1, h2, h3⟩ := exists_pow_div_le (blockFactor r V).coe_nonneg
    (by exact_mod_cast blockFactor_lt_one (r := r) V) (blockLength r) (closingLength r)
    blockLength_pos
  refine ⟨C, ρ, h0, h1, fun u hu X s ↦ ?_⟩
  have hZ : (0 : ℝ) ≤ stateSum u X false (noMask : Mask r) := NNReal.coe_nonneg _
  by_cases hX : closingLength r ≤ X
  · have h := normLE_wordSum_blocks hr hu ((X - closingLength r) / blockLength r)
      ((X - closingLength r) % blockLength r) (reachable_noMask (r := r))
    have e : blockLength r * ((X - closingLength r) / blockLength r) +
        (closingLength r + (X - closingLength r) % blockLength r) = X := by
      have := Nat.div_add_mod (X - closingLength r) (blockLength r)
      omega
    rw [e] at h
    have h4 : ((fragment s).ncard : ℝ) * (u : ℝ) ^ flux X s.val 0 ≤ (blockFactor r V : ℝ) ^
        ((X - closingLength r) / blockLength r) * stateSum u X false (noMask : Mask r) := by
      exact_mod_cast ncard_fragment_mul_le h s
    exact h4.trans (mul_le_mul_of_nonneg_right (h2 X hX) hZ)
  · have h4 : ((fragment s).ncard : ℝ) * (u : ℝ) ^ flux X s.val 0 ≤
        stateSum u X false (noMask : Mask r) := by
      exact_mod_cast ncard_fragment_mul_le (normLE_wordSum u X false (noMask : Mask r)) s
    exact h4.trans (le_mul_of_one_le_left hZ (h3 X (not_le.1 hX)))

/-- **Every fragment has an exponentially small part of the states**, on a cylinder of even
circumference `2 r ≥ 4`. -/
theorem exists_card_fragment_le (hr : 2 ≤ r) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (X : ℕ) (s : State X (2 * r)),
      ((fragment s).ncard : ℝ) ≤ C * ρ ^ X * Fintype.card (State X (2 * r)) := by
  obtain ⟨C, ρ, h0, h1, h⟩ := exists_card_fragment_mul_le hr 1
  refine ⟨C, ρ, h0, h1, fun X s ↦ ?_⟩
  have := h 1 ⟨one_ne_zero, le_rfl, by simp, le_rfl⟩ X s
  rw [stateSum_one, ← card_state] at this
  simpa using this

end LGT.BilayerDimer
