/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.Windows

/-!
# Every fragment of the bilayer dimer model has an exponentially small part of the states

For the bilayer dimer model of arXiv:2011.10055v1 on a cylinder of circumference 4 there are `C` and
`ρ < 1` such that for every length `X` every fragment has at most `C ρ ^ X` times the number of all
states (`exists_card_fragment_le`).

**Proof.** The states with a given ordered word and flux are counted by a function on the group
`ShiftGroup`. Reading the columns from the left, the counting function for `j + k` columns is a sum
of translates of those for `k` columns. Its norm in `ℓ²` is at most the number of states. In a
window of 18 columns eight of the translates play ping-pong, and their sum has a norm of at most
`6 < 8` times that of one. Such a window can occur in every block of 20 columns, whatever comes
before, so every block lowers the norm by a fixed factor compared to the number of states.

The bound on the number of states with a given word is `card_word_le`. The rate that the proof gives
is far from the actual one.

This compares with all states. For the states without flux see
`LGTLean/Models/BilayerDimer/FluxFreeSector.lean`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

/-- The function that counts states by their word and flux. -/
noncomputable abbrev wordCount (k : ℕ) (e : Bool) (m : Mask) (g : ShiftGroup) : ℝ≥0 :=
  eltCount shiftLetter shift k e m g

/-- The norm is at most the number of states. -/
theorem normLE_wordCount (k : ℕ) (e : Bool) (m : Mask) :
    NormLE (wordCount k e m) (pathCount k m) := by
  classical
  have h := NormLE.sum (paths k m)
    (f := fun q g ↦ if endMask m q = noMask ∧ pathElt shiftLetter shift e m q = g then 1 else 0)
    (c := fun q ↦ if endMask m q = noMask then 1 else 0) fun q _ ↦ ?_
  · have e1 : ((pathCount k m : ℕ) : ℝ≥0) =
        ∑ q ∈ paths k m, if endMask m q = noMask then 1 else 0 := by
      rw [pathCount]
      push_cast
      rfl
    rw [e1]
    convert h using 1
    funext g
    rw [wordCount, eltCount]
    exact sum_congr rfl fun q _ ↦ by congr
  · by_cases hq : endMask m q = noMask
    · simpa [hq, eq_comm] using normLE_single (pathElt shiftLetter shift e m q)
    · simpa [hq] using normLE_zero (Γ := ShiftGroup) 0

/-- **Reading `j` columns.** If the counting functions for the last `k` columns have norms of at
most `c` times the number of states, and the sum of those over a set `S` of sequences of `j`
columns has a smaller norm `d`, then the whole gains the difference. -/
theorem normLE_add (j k : ℕ) (e : Bool) (m : Mask) {c d : ℝ≥0} (S : Finset (List Col))
    (hS : S ⊆ paths j m)
    (h : ∀ p ∈ paths j m, NormLE (wordCount k (xor e (j % 2 = 1)) (endMask m p))
      (c * pathCount k (endMask m p)))
    (h' : NormLE (fun g ↦ ∑ p ∈ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
      ((pathElt shiftLetter shift e m p)⁻¹ * g)) d) :
    ∃ R : ℕ, pathCount (j + k) m = R + ∑ p ∈ S, pathCount k (endMask m p) ∧
      NormLE (wordCount (j + k) e m) (c * R + d) := by
  classical
  refine ⟨∑ p ∈ paths j m \ S, pathCount k (endMask m p), ?_, ?_⟩
  · rw [pathCount_add, sum_sdiff hS]
  · have h1 := NormLE.sum (paths j m \ S)
      (f := fun p g ↦ wordCount k (xor e (j % 2 = 1)) (endMask m p)
        ((pathElt shiftLetter shift e m p)⁻¹ * g))
      (c := fun p ↦ c * pathCount k (endMask m p))
      fun p hp ↦ (h p (mem_sdiff.1 hp).1).translate _
    have h2 := h1.add h'
    rw [← mul_sum, ← Nat.cast_sum] at h2
    have e1 : wordCount (j + k) e m = fun g ↦
        (∑ p ∈ paths j m \ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
          ((pathElt shiftLetter shift e m p)⁻¹ * g)) +
        ∑ p ∈ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
          ((pathElt shiftLetter shift e m p)⁻¹ * g) := by
      funext g
      rw [sum_sdiff hS]
      exact eltCount_add _ _ j k e m g
    rw [e1]
    exact h2

theorem windowCols_injective : Function.Injective windowCols := by
  have h : ∀ b b' : Bool × Bool × Bool, windowCols b = windowCols b' → b = b' := by decide
  exact h

/-- **One window.** -/
theorem normLE_window (k : ℕ) {c : ℝ≥0}
    (h : ∀ m, Balanced m → NormLE (wordCount k false m) (c * pathCount k m)) :
    ∃ R : ℕ, pathCount (18 + k) noMask = R + 8 * pathCount k noMask ∧
      NormLE (wordCount (18 + k) false noMask) (c * R + 6 * (c * pathCount k noMask)) := by
  classical
  have hp : xor false (decide (18 % 2 = 1)) = false := by decide
  have h1 := normLE_add 18 k false noMask (c := c) (d := 6 * (c * pathCount k noMask))
    (univ.image windowCols) ?_ ?_ ?_
  · obtain ⟨R, hR, h2⟩ := h1
    refine ⟨R, ?_, h2⟩
    rw [hR, sum_image windowCols_injective.injOn]
    simp [(windowCols_mem _).2]
  · intro p hp
    obtain ⟨b, -, rfl⟩ := mem_image.1 hp
    exact (windowCols_mem b).1
  · intro p hp'
    rw [hp]
    exact h _ (balanced_noMask.of_isPath (mem_paths.1 hp').2)
  · rw [hp]
    have h2 := pingPong_shiftWord.normLE (h noMask balanced_noMask) (d := 6) (by norm_num)
    simp only [sum_image windowCols_injective.injOn, (windowCols_mem _).2, pathElt_windowCols]
    exact h2

/-- **One block of 20 columns**, after any mask. -/
theorem normLE_block (k : ℕ) {c : ℝ≥0}
    (h : ∀ m, Balanced m → NormLE (wordCount k false m) (c * pathCount k m)) {m : Mask}
    (hm : Balanced m) : ∃ R : ℕ, pathCount (20 + k) m = R + 8 * pathCount k noMask ∧
      NormLE (wordCount (20 + k) false m) (c * R + 6 * (c * pathCount k noMask)) := by
  classical
  obtain ⟨R, hR, hN⟩ := normLE_window k h
  obtain ⟨q, hq, he⟩ := exists_closing hm
  have hp : xor false (decide (2 % 2 = 1)) = false := by decide
  have gen (j : ℕ) (hj : xor false (decide (j % 2 = 1)) = false) {m : Mask} (hm : Balanced m) :
      NormLE (wordCount (j + k) false m) (c * pathCount (j + k) m) := by
    obtain ⟨R', hR', h'⟩ := normLE_add j k false m (c := c) (d := 0) ∅ (empty_subset _)
      (fun p hp ↦ by rw [hj]; exact h _ (hm.of_isPath (mem_paths.1 hp).2))
      (by simpa using normLE_zero (Γ := ShiftGroup) 0)
    rw [hR']
    simpa using h'
  obtain ⟨R', hR', h'⟩ := normLE_add 2 (18 + k) false m (c := c)
    (d := c * R + 6 * (c * pathCount k noMask)) {q} (singleton_subset_iff.2 hq)
    (fun p hp' ↦ by
      rw [hp]
      exact gen 18 (by decide) (hm.of_isPath (mem_paths.1 hp').2))
    (by
      rw [hp]
      simp only [sum_singleton, he]
      exact hN.translate _)
  have e1 : 2 + (18 + k) = 20 + k := by ring
  rw [sum_singleton, he, hR, e1] at hR'
  rw [e1] at h'
  refine ⟨R' + R, by rw [hR', add_assoc], ?_⟩
  rw [Nat.cast_add, mul_add, add_assoc]
  exact h'

/-- A number of sequences of 22 columns that is not exceeded after any mask. -/
def blockBound : ℕ := univ.sup fun m ↦ #(paths 22 m)

/-- After a block and two more columns there are at most `blockBound` times as many states as
from the empty mask after the block. -/
theorem pathCount_block_le (k : ℕ) {m : Mask} (hm : Balanced m) :
    pathCount (20 + (2 + k)) m ≤ blockBound * pathCount (2 + k) noMask := by
  have h1 {m' : Mask} (hm' : Balanced m') : pathCount k m' ≤ pathCount (2 + k) noMask := by
    obtain ⟨q, hq, he⟩ := exists_opening hm'
    rw [pathCount_add, ← he]
    exact single_le_sum (f := fun p ↦ pathCount k (endMask noMask p)) (fun _ _ ↦ Nat.zero_le _) hq
  rw [show 20 + (2 + k) = 22 + k by ring, pathCount_add]
  calc _ ≤ ∑ _p ∈ paths 22 m, pathCount (2 + k) noMask :=
        sum_le_sum fun p hp ↦ h1 (hm.of_isPath (mem_paths.1 hp).2)
    _ = #(paths 22 m) * pathCount (2 + k) noMask := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_sup (f := fun m ↦ #(paths 22 m)) (mem_univ m))

/-- The factor for one block. -/
noncomputable def blockFactor : ℝ≥0 := 1 - 2 / (blockBound + 2)

theorem blockFactor_add : blockFactor + 2 / (blockBound + 2) = 1 := by
  refine tsub_add_cancel_of_le ?_
  rw [div_le_one (by positivity)]
  exact le_add_self

theorem blockFactor_lt_one : blockFactor < 1 := by
  have h := blockFactor_add
  have : (0 : ℝ≥0) < 2 / (blockBound + 2) := by positivity
  calc blockFactor < blockFactor + 2 / (blockBound + 2) := lt_add_of_pos_right _ this
    _ = 1 := h

/-- **Every block lowers the norm by the same factor**, compared to the number of states. -/
theorem normLE_wordCount_blocks (n k : ℕ) {m : Mask} (hm : Balanced m) :
    NormLE (wordCount (20 * n + (2 + k)) false m)
      (blockFactor ^ n * pathCount (20 * n + (2 + k)) m) := by
  induction n generalizing m with
  | zero => simpa using normLE_wordCount (2 + k) false m
  | succ n ih =>
    have e1 : 20 * (n + 1) + (2 + k) = 20 + (20 * n + (2 + k)) := by ring
    have e2 : 20 * n + (2 + k) = 2 + (20 * n + k) := by ring
    obtain ⟨R, hR, h⟩ := normLE_block (20 * n + (2 + k)) (fun m hm ↦ ih hm) hm
    have h2 := pathCount_block_le (20 * n + k) hm
    rw [← e2] at h2
    rw [e1]
    refine h.mono ?_
    set N := pathCount (20 * n + (2 + k)) noMask
    set M := pathCount (20 + (20 * n + (2 + k))) m
    have h3 : (2 : ℝ≥0) / (blockBound + 2) * M ≤ 2 * N := by
      have h4 : (M : ℝ≥0) ≤ (blockBound + 2) * N := by
        calc (M : ℝ≥0) ≤ blockBound * N := by exact_mod_cast h2
          _ ≤ _ := by gcongr; exact le_self_add
      calc _ ≤ (2 : ℝ≥0) / (blockBound + 2) * ((blockBound + 2) * N) := by gcongr
        _ = 2 * N := by field_simp
    have h5 : (R : ℝ≥0) + 6 * N ≤ blockFactor * M := by
      have h6 : (M : ℝ≥0) = R + 8 * N := by exact_mod_cast hR
      have h7 : (R : ℝ≥0) + 6 * N + 2 * N = blockFactor * M + 2 / (blockBound + 2) * M := by
        rw [← add_mul, blockFactor_add, one_mul, h6]
        ring
      have h8 : (R : ℝ≥0) + 6 * N + 2 * N ≤ blockFactor * M + 2 * N := by
        rw [h7]
        gcongr
      exact le_of_add_le_add_right h8
    calc blockFactor ^ n * R + 6 * (blockFactor ^ n * N)
        = blockFactor ^ n * (R + 6 * N) := by ring
      _ ≤ blockFactor ^ n * (blockFactor * M) := by gcongr
      _ = _ := by ring

/-! ### Fragments -/

/-- The ordered word of a state in the group with the shift, times `t ^ W`. -/
noncomputable def shiftedWord (X : ℕ) (s : Occupation 4) : ShiftGroup :=
  word shiftLetter X s * shift ^ flux X s 0

theorem Connected.shiftedWord_eq {X : ℕ} {s s' : State X 4} (h : Connected X s s') :
    shiftedWord X s.val = shiftedWord X s'.val := by
  rw [shiftedWord, shiftedWord, Connected.word_eq (m := 2) commute_shiftLetter h,
    (Connected.conserved (m := 2) h).1]

/-- The number of states with a given word is a value of the counting function. -/
theorem card_word_eq (X : ℕ) (g : ShiftGroup) [DecidablePred fun s : State X 4 ↦
    shiftedWord X s.val = g] :
    (#{s : State X 4 | shiftedWord X s.val = g} : ℝ≥0) = wordCount X false noMask g := by
  classical
  have e : wordCount X false noMask g = (#{q ∈ paths X noMask | endMask noMask q = noMask ∧
      pathElt shiftLetter shift false noMask q = g} : ℝ≥0) := by
    rw [card_filter]
    push_cast
    rw [wordCount, eltCount]
    exact sum_congr rfl fun q _ ↦ by congr
  rw [e, Nat.cast_inj]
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

/-- **Few states have the same word and flux.** -/
theorem card_word_le (X : ℕ) (hX : 2 ≤ X) (g : ShiftGroup) [DecidablePred fun s : State X 4 ↦
    shiftedWord X s.val = g] : (#{s : State X 4 | shiftedWord X s.val = g} : ℝ≥0) ≤
      blockFactor ^ ((X - 2) / 20) * Fintype.card (State X 4) := by
  have h := (normLE_wordCount_blocks ((X - 2) / 20) ((X - 2) % 20) balanced_noMask).apply_le g
  have e : 20 * ((X - 2) / 20) + (2 + (X - 2) % 20) = X := by omega
  rw [e] at h
  rwa [card_word_eq, card_state]

/-- The fragment of a state. -/
def fragment {X : ℕ} (s : State X 4) : Set (State X 4) := {s' | Connected X s s'}

theorem ncard_fragment_le {X : ℕ} (hX : 2 ≤ X) (s : State X 4) : ((fragment s).ncard : ℝ) ≤
    (blockFactor : ℝ) ^ ((X - 2) / 20) * Fintype.card (State X 4) := by
  classical
  have h1 : fragment s ⊆
      ↑({s' | shiftedWord X s'.val = shiftedWord X s.val} : Finset (State X 4)) := by
    intro s' h
    simpa using h.shiftedWord_eq.symm
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  have h3 := card_word_le X hX (shiftedWord X s.val)
  have h4 : ((fragment s).ncard : ℝ≥0) ≤
      blockFactor ^ ((X - 2) / 20) * Fintype.card (State X 4) := le_trans (by exact_mod_cast h2) h3
  exact_mod_cast h4

/-- **Every fragment has an exponentially small part of the states**, on the cylinder of
circumference 4. -/
theorem exists_card_fragment_le : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (X : ℕ) (s : State X 4),
    ((fragment s).ncard : ℝ) ≤ C * ρ ^ X * Fintype.card (State X 4) := by
  classical
  have hθ : (blockFactor : ℝ) < 1 := by exact_mod_cast blockFactor_lt_one
  have hθ0 : (0 : ℝ) ≤ blockFactor := blockFactor.coe_nonneg
  set θ : ℝ := (blockFactor : ℝ)
  -- Bernoulli's inequality replaces the root of order 20
  let ρ : ℝ := 1 - (1 - θ) / 20
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ : θ ≤ ρ ^ 20 := by
    have := one_add_mul_le_pow (a := -((1 - θ) / 20)) (by linarith) 20
    have e : (1 : ℝ) + -((1 - θ) / 20) = ρ := by simp only [ρ]; ring
    rw [e] at this
    push_cast at this
    linarith
  refine ⟨(ρ ^ 22)⁻¹, ρ, hρ0, hρ1, fun X s ↦ ?_⟩
  have hc : ((fragment s).ncard : ℝ) ≤ Fintype.card (State X 4) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Set.ncard_le_card (fragment s)
  have h0 : (0 : ℝ) ≤ Fintype.card (State X 4) := Nat.cast_nonneg _
  by_cases hX : 2 ≤ X
  · refine (ncard_fragment_le hX s).trans ?_
    gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc θ ^ ((X - 2) / 20) * ρ ^ 22 ≤ (ρ ^ 20) ^ ((X - 2) / 20) * ρ ^ 22 := by gcongr
      _ = ρ ^ (20 * ((X - 2) / 20) + 22) := by rw [← pow_mul, ← pow_add]
      _ ≤ ρ ^ X := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
  · refine hc.trans (le_mul_of_one_le_left h0 ?_)
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)

end LGT.BilayerDimer
