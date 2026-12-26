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

The bound on the number of states with a given word is `card_word_le`. The rate that the proof gives
is far from the actual one.

This compares with all states. For the states without flux see
`LGTLean/Models/BilayerDimer/FluxFreeSector.lean`.
-/

open Finset
open scoped NNReal

namespace LGT.BilayerDimer

variable {r : ℕ} [NeZero r]

/-- The function that counts states by their word and flux. -/
noncomputable abbrev wordCount (k : ℕ) (e : Bool) (m : Mask r) (g : ShiftGroup) : ℝ≥0 :=
  eltCount (shiftLetter r) shift k e m g

/-- The norm is at most the number of states. -/
theorem normLE_wordCount (k : ℕ) (e : Bool) (m : Mask r) :
    NormLE (wordCount k e m) (pathCount k m) := by
  classical
  have h := NormLE.sum (paths k m)
    (f := fun q g ↦ if endMask m q = noMask ∧ pathElt (shiftLetter r) shift e m q = g then 1 else 0)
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
    · simpa [hq, eq_comm] using normLE_single (pathElt (shiftLetter r) shift e m q)
    · simpa [hq] using normLE_zero (Γ := ShiftGroup) 0

/-- **Reading `j` columns.** If the counting functions for the last `k` columns have norms of at
most `c` times the number of states, and the sum of those over a set `S` of sequences of `j`
columns has a smaller norm `d`, then the whole gains the difference. -/
theorem normLE_add (j k : ℕ) (e : Bool) (m : Mask r) {c d : ℝ≥0} (S : Finset (List (Col r)))
    (hS : S ⊆ paths j m)
    (h : ∀ p ∈ paths j m, NormLE (wordCount k (xor e (j % 2 = 1)) (endMask m p))
      (c * pathCount k (endMask m p)))
    (h' : NormLE (fun g ↦ ∑ p ∈ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
      ((pathElt (shiftLetter r) shift e m p)⁻¹ * g)) d) :
    ∃ R : ℕ, pathCount (j + k) m = R + ∑ p ∈ S, pathCount k (endMask m p) ∧
      NormLE (wordCount (j + k) e m) (c * R + d) := by
  classical
  refine ⟨∑ p ∈ paths j m \ S, pathCount k (endMask m p), ?_, ?_⟩
  · rw [pathCount_add, sum_sdiff hS]
  · have h1 := NormLE.sum (paths j m \ S)
      (f := fun p g ↦ wordCount k (xor e (j % 2 = 1)) (endMask m p)
        ((pathElt (shiftLetter r) shift e m p)⁻¹ * g))
      (c := fun p ↦ c * pathCount k (endMask m p))
      fun p hp ↦ (h p (mem_sdiff.1 hp).1).translate _
    have h2 := h1.add h'
    rw [← mul_sum, ← Nat.cast_sum] at h2
    have e1 : wordCount (j + k) e m = fun g ↦
        (∑ p ∈ paths j m \ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
          ((pathElt (shiftLetter r) shift e m p)⁻¹ * g)) +
        ∑ p ∈ S, wordCount k (xor e (j % 2 = 1)) (endMask m p)
          ((pathElt (shiftLetter r) shift e m p)⁻¹ * g) := by
      funext g
      rw [sum_sdiff hS]
      exact eltCount_add _ _ j k e m g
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

/-- **One window.** -/
theorem normLE_window (hr : 2 ≤ r) (k : ℕ) {c : ℝ≥0}
    (h : ∀ m : Mask r, Reachable m → NormLE (wordCount k false m) (c * pathCount k m)) :
    ∃ R : ℕ, pathCount (windowLength r + k) (noMask : Mask r) =
        R + 8 * pathCount k (noMask : Mask r) ∧
      NormLE (wordCount (windowLength r + k) false (noMask : Mask r))
        (c * R + 6 * (c * pathCount k (noMask : Mask r))) := by
  classical
  have hw := closedPath_windowCols hr
  have hp := xor_even (even_windowLength r)
  have h1 := normLE_add (windowLength r) k false (noMask : Mask r) (c := c)
    (d := 6 * (c * pathCount k (noMask : Mask r))) (univ.image windowCols) ?_ ?_ ?_
  · obtain ⟨R, hR, h2⟩ := h1
    refine ⟨R, ?_, h2⟩
    rw [hR, sum_image (windowCols_injective hr).injOn]
    simp [(hw _).endMask_eq]
  · intro p hp
    obtain ⟨b, -, rfl⟩ := mem_image.1 hp
    exact mem_paths_of (length_windowCols b) (hw b).isPath
  · intro p hp'
    rw [hp]
    exact h _ (reachable_noMask.of_isPath (mem_paths.1 hp').2)
  · rw [hp]
    have h2 := (pingPong_shiftWord hr).normLE (h noMask reachable_noMask) (d := 6) (by norm_num)
    simp only [sum_image (windowCols_injective hr).injOn, (hw _).endMask_eq, (hw _).elt]
    exact h2

/-- The length of a block: a window and the columns that lead to it from any set. -/
noncomputable def blockLength (r : ℕ) [NeZero r] : ℕ := closingLength r + windowLength r

theorem blockLength_pos : 0 < blockLength r := by
  rw [blockLength, windowLength]
  omega

/-- **One block**, after any mask that occurs. -/
theorem normLE_block (hr : 2 ≤ r) (k : ℕ) {c : ℝ≥0}
    (h : ∀ m : Mask r, Reachable m → NormLE (wordCount k false m) (c * pathCount k m))
    {m : Mask r} (hm : Reachable m) :
    ∃ R : ℕ, pathCount (blockLength r + k) m = R + 8 * pathCount k (noMask : Mask r) ∧
      NormLE (wordCount (blockLength r + k) false m)
        (c * R + 6 * (c * pathCount k (noMask : Mask r))) := by
  classical
  obtain ⟨R, hR, hN⟩ := normLE_window hr k h
  obtain ⟨q, hq, he⟩ := exists_closing hm
  have hp := xor_even (even_closingLength (r := r))
  have gen {m : Mask r} (hm : Reachable m) : NormLE (wordCount (windowLength r + k) false m)
      (c * pathCount (windowLength r + k) m) := by
    obtain ⟨R', hR', h'⟩ := normLE_add (windowLength r) k false m (c := c) (d := 0) ∅
      (empty_subset _)
      (fun p hp ↦ by
        rw [xor_even (even_windowLength r)]
        exact h _ (hm.of_isPath (mem_paths.1 hp).2))
      (by simpa using normLE_zero (Γ := ShiftGroup) 0)
    rw [hR']
    simpa using h'
  obtain ⟨R', hR', h'⟩ := normLE_add (closingLength r) (windowLength r + k) false m (c := c)
    (d := c * R + 6 * (c * pathCount k (noMask : Mask r))) {q} (singleton_subset_iff.2 hq)
    (fun p hp' ↦ by
      rw [hp]
      exact gen (hm.of_isPath (mem_paths.1 hp').2))
    (by
      rw [hp]
      simp only [sum_singleton, he]
      exact hN.translate _)
  have e1 : closingLength r + (windowLength r + k) = blockLength r + k := by
    rw [blockLength, add_assoc]
  rw [sum_singleton, he, hR, e1] at hR'
  rw [e1] at h'
  refine ⟨R' + R, by rw [hR', add_assoc], ?_⟩
  rw [Nat.cast_add, mul_add, add_assoc]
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

/-- The constant for one block. -/
noncomputable def blockBound (r : ℕ) [NeZero r] : ℕ := pathBound r (blockLength r + closingLength r)

/-- The factor for one block. -/
noncomputable def blockFactor (r : ℕ) [NeZero r] : ℝ≥0 := 1 - 2 / (blockBound r + 2)

theorem blockFactor_add : blockFactor r + 2 / (blockBound r + 2) = 1 := by
  refine tsub_add_cancel_of_le ?_
  rw [div_le_one (by positivity)]
  exact le_add_self

theorem blockFactor_lt_one : blockFactor r < 1 := by
  have h := blockFactor_add (r := r)
  have : (0 : ℝ≥0) < 2 / (blockBound r + 2) := by positivity
  calc blockFactor r < blockFactor r + 2 / (blockBound r + 2) := lt_add_of_pos_right _ this
    _ = 1 := h

theorem blockFactor_step {R N M : ℕ} (hR : M = R + 8 * N) (h2 : M ≤ blockBound r * N) :
    (R : ℝ≥0) + 6 * N ≤ blockFactor r * M := by
  have h3 : (2 : ℝ≥0) / (blockBound r + 2) * M ≤ 2 * N := by
    have h4 : (M : ℝ≥0) ≤ (blockBound r + 2) * N := by
      calc (M : ℝ≥0) ≤ blockBound r * N := by exact_mod_cast h2
        _ ≤ _ := by gcongr; exact le_self_add
    calc _ ≤ (2 : ℝ≥0) / (blockBound r + 2) * ((blockBound r + 2) * N) := by gcongr
      _ = 2 * N := by field_simp
  have h6 : (M : ℝ≥0) = R + 8 * N := by exact_mod_cast hR
  have h7 : (R : ℝ≥0) + 6 * N + 2 * N = blockFactor r * M + 2 / (blockBound r + 2) * M := by
    rw [← add_mul, blockFactor_add, one_mul, h6]
    ring
  have h8 : (R : ℝ≥0) + 6 * N + 2 * N ≤ blockFactor r * M + 2 * N := by
    rw [h7]
    gcongr
  exact le_of_add_le_add_right h8

/-- **Every block lowers the norm by the same factor**, compared to the number of states. -/
theorem normLE_wordCount_blocks (hr : 2 ≤ r) (n k : ℕ) {m : Mask r} (hm : Reachable m) :
    NormLE (wordCount (blockLength r * n + (closingLength r + k)) false m)
      (blockFactor r ^ n * pathCount (blockLength r * n + (closingLength r + k)) m) := by
  induction n generalizing m with
  | zero => simpa using normLE_wordCount (closingLength r + k) false m
  | succ n ih =>
    have e1 : blockLength r * (n + 1) + (closingLength r + k) =
        blockLength r + (blockLength r * n + (closingLength r + k)) := by ring
    have e2 : blockLength r * n + (closingLength r + k) =
        closingLength r + (blockLength r * n + k) := by ring
    have e3 : blockLength r + (blockLength r * n + (closingLength r + k)) =
        blockLength r + closingLength r + (blockLength r * n + k) := by ring
    obtain ⟨R, hR, h⟩ := normLE_block hr (blockLength r * n + (closingLength r + k))
      (fun m hm ↦ ih hm) hm
    have h2 := pathCount_le (blockLength r + closingLength r) (blockLength r * n + k) hm
    rw [← e2, ← e3] at h2
    rw [e1]
    refine h.mono ?_
    calc _ = blockFactor r ^ n *
          (R + 6 * pathCount (blockLength r * n + (closingLength r + k)) (noMask : Mask r)) := by
          ring
      _ ≤ blockFactor r ^ n * (blockFactor r *
          pathCount (blockLength r + (blockLength r * n + (closingLength r + k))) m) := by
          gcongr
          exact blockFactor_step hR h2
      _ = _ := by ring

/-! ### Fragments -/

/-- The ordered word of a state in the group with the shift, times `t ^ W`. -/
noncomputable def shiftedWord (X : ℕ) (s : Occupation (2 * r)) : ShiftGroup :=
  word (shiftLetter r) X s * shift ^ flux X s 0

theorem Connected.shiftedWord_eq {X : ℕ} {s s' : State X (2 * r)} (h : Connected X s s') :
    shiftedWord X s.val = shiftedWord X s'.val := by
  rw [shiftedWord, shiftedWord, Connected.word_eq commute_shiftLetter h, h.conserved.1]

/-- The number of states with a given word is a value of the counting function. -/
theorem card_word_eq (X : ℕ) (g : ShiftGroup) [DecidablePred fun s : State X (2 * r) ↦
    shiftedWord X s.val = g] : (#{s : State X (2 * r) | shiftedWord X s.val = g} : ℝ≥0) =
      wordCount X false (noMask : Mask r) g := by
  classical
  have e : wordCount X false (noMask : Mask r) g = (#{q ∈ paths X (noMask : Mask r) |
      endMask noMask q = noMask ∧ pathElt (shiftLetter r) shift false noMask q = g} : ℝ≥0) := by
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
theorem card_word_le (hr : 2 ≤ r) (X : ℕ) (hX : closingLength r ≤ X) (g : ShiftGroup)
    [DecidablePred fun s : State X (2 * r) ↦ shiftedWord X s.val = g] :
    (#{s : State X (2 * r) | shiftedWord X s.val = g} : ℝ≥0) ≤
      blockFactor r ^ ((X - closingLength r) / blockLength r) *
        Fintype.card (State X (2 * r)) := by
  have h := (normLE_wordCount_blocks hr ((X - closingLength r) / blockLength r)
    ((X - closingLength r) % blockLength r) reachable_noMask).apply_le g
  have e : blockLength r * ((X - closingLength r) / blockLength r) +
      (closingLength r + (X - closingLength r) % blockLength r) = X := by
    have := Nat.div_add_mod (X - closingLength r) (blockLength r)
    omega
  rw [e] at h
  rwa [card_word_eq, card_state]

/-- The fragment of a state. -/
def fragment {X Y : ℕ} (s : State X Y) : Set (State X Y) := {s' | Connected X s s'}

theorem ncard_fragment_le (hr : 2 ≤ r) {X : ℕ} (hX : closingLength r ≤ X)
    (s : State X (2 * r)) : ((fragment s).ncard : ℝ) ≤
      (blockFactor r : ℝ) ^ ((X - closingLength r) / blockLength r) *
        Fintype.card (State X (2 * r)) := by
  classical
  have h1 : fragment s ⊆
      ↑({s' | shiftedWord X s'.val = shiftedWord X s.val} : Finset (State X (2 * r))) := by
    intro s' h
    simpa using h.shiftedWord_eq.symm
  have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h2
  have h3 := card_word_le hr X hX (shiftedWord X s.val)
  have h4 : ((fragment s).ncard : ℝ≥0) ≤ blockFactor r ^
      ((X - closingLength r) / blockLength r) * Fintype.card (State X (2 * r)) :=
    le_trans (by exact_mod_cast h2) h3
  exact_mod_cast h4

/-- **Every fragment has an exponentially small part of the states**, on a cylinder of even
circumference `2 r ≥ 4`. -/
theorem exists_card_fragment_le (hr : 2 ≤ r) : ∃ C ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (X : ℕ) (s : State X (2 * r)),
      ((fragment s).ncard : ℝ) ≤ C * ρ ^ X * Fintype.card (State X (2 * r)) := by
  classical
  have hθ : (blockFactor r : ℝ) < 1 := by exact_mod_cast blockFactor_lt_one (r := r)
  have hθ0 : (0 : ℝ) ≤ blockFactor r := (blockFactor r).coe_nonneg
  have hT := blockLength_pos (r := r)
  have hbound := fun (X : ℕ) (hX : closingLength r ≤ X) ↦ ncard_fragment_le hr hX
  generalize (blockFactor r : ℝ) = θ at hθ hθ0 hbound
  generalize blockLength r = T at hT hbound
  generalize closingLength r = K at hbound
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
  refine ⟨(σ ^ (T + K))⁻¹, σ, hσ0, hσ1, fun X s ↦ ?_⟩
  have hc : ((fragment s).ncard : ℝ) ≤ Fintype.card (State X (2 * r)) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast Set.ncard_le_card (fragment s)
  have h0 : (0 : ℝ) ≤ Fintype.card (State X (2 * r)) := Nat.cast_nonneg _
  by_cases hX : K ≤ X
  · refine (hbound X hX s).trans ?_
    gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hdiv := Nat.div_add_mod (X - K) T
    have hmod := Nat.mod_lt (X - K) hT
    calc θ ^ ((X - K) / T) * σ ^ (T + K) ≤ (σ ^ T) ^ ((X - K) / T) * σ ^ (T + K) := by gcongr
      _ = σ ^ (T * ((X - K) / T) + (T + K)) := by rw [← pow_mul, ← pow_add]
      _ ≤ σ ^ X := pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)
  · refine hc.trans (le_mul_of_one_le_left h0 ?_)
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    exact pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)

end LGT.BilayerDimer
