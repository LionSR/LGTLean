/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumDrum.CheckerboardMoves

/-!
# The checkerboard quantum drum is larger than the printed upper bound

For the size `N` of the checkerboard drum on the open `L × L` lattice, arXiv:2208.13800v3 states,
"when `L ≫ 1`", with the golden ratio `φ`

  `(φ^{1/4})^{L²} < N < 4 (φ^{1/4})^{L²}`

(`2dmodel_v4.tex`, `boundch`, lines 2339-2346) and concludes `N ∼ (φ^{1/4})^{L²}`
(`checkerboardHSD`, line 2349). Here:

* `le_ncard_checkerboardDrum`: `8289731 ^ ((⌊L/16⌋ - 1) ⌊(L-10)/8⌋) ≤ N`, a factor `8289731` for
  every `128` sites up to the boundary.
* `printed_bound_lt_ncard_checkerboardDrum`: **the printed upper bound fails for every `L ≥ 1600`**.
* `log_goldenRatio_div_four_lt`: the rate `log φ / 4` is smaller than `log 8289731 / 128`.

The number `1600` comes from the estimate of the boundary and is not the first size at which the
bound fails. The reference configuration has particles at `x ≡ y (mod 4)`; the other positions
relative to the corner, the lower bound of the source and the true growth rate are not treated. The
conclusion of the source that the model is strongly fragmented is not affected.

**Proof.** Divide each pair of wires into pieces of `16` positions and keep the last position of
each piece in the reference configuration. The pieces are independent, and each has at least
`8289731 > φ ^ 32` words in the letters of `CheckerboardMoves.lean`.
-/

open Finset Relation
open scoped goldenRatio

namespace LGT.QuantumDrum

/-! ### The family of configurations -/

/-- **Every configuration with letters belongs to the drum.** -/
theorem config_mem_drum {L : ℕ} (g : ℤ × ℤ → Fin 5) (hg : Valid g) (hs : Supported L g) :
    config L g ∈ checkerboardDrum L := by
  induction h : ∑ p ∈ Icc (0 : ℤ) L ×ˢ Icc (0 : ℤ) L, (g p : ℕ) using Nat.strong_induction_on
    generalizing g with
  | _ n ih =>
    by_cases h0 : ∃ p, g p ≠ 0
    · obtain ⟨⟨x, y⟩, h0⟩ := h0
      obtain ⟨hxy, hx, hxL, hy, hyL⟩ := hs x y h0
      have hlt := lower_lt _ h0
      refine ReflTransGen.tail (ih _ ?_ _ (hg.update_lower (x, y)) (fun u v h' ↦ ?_) rfl)
        (flip_config hg h0 hxy hx hxL hy hyL)
      · rw [← h]
        refine sum_lt_sum (fun p _ ↦ ?_) ⟨(x, y), by simp; omega, by simpa using hlt⟩
        by_cases hp : p = (x, y)
        · subst hp
          simpa using hlt.le
        · rw [Function.update_of_ne hp]
      · by_cases hp : (u, v) = (x, y)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          exact ⟨hxy, hx, hxL, hy, hyL⟩
        · exact hs u v (by rwa [Function.update_of_ne hp] at h')
    · push Not at h0
      rw [show g = fun _ ↦ 0 from funext h0, config_zero]
      exact ReflTransGen.refl

theorem letter_ext : ∀ l m : Fin 5, (First l ↔ First m) → (Second l ↔ Second m) →
    (First l ∧ l ≠ 4 ↔ First m ∧ m ≠ 4) → l = m := by decide

/-- The letters can be read off from the configuration. -/
theorem config_injective {L : ℕ} {g g' : ℤ × ℤ → Fin 5} (hs : Supported L g)
    (hs' : Supported L g') (h : config L g = config L g') : g = g' := by
  have hO (a b : ℤ) (ha : 0 ≤ a ∧ a < L) (hb : 0 ≤ b ∧ b < L) :
      Occupied g a b ↔ Occupied g' a b := by
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha.1
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb.1
    have h1 := Finset.ext_iff.1 h (a, b)
    have hL : a < L ∧ b < L := by omega
    rwa [mem_config, mem_config, and_iff_right hL, and_iff_right hL] at h1
  funext ⟨x, y⟩
  by_cases h0 : g (x, y) = 0 ∧ g' (x, y) = 0
  · rw [h0.1, h0.2]
  obtain ⟨hxy, hx, hxL, hy, hyL⟩ : (x - y) % 8 = 0 ∧ 2 ≤ x ∧ x + 1 < L ∧ 0 ≤ y ∧ y + 3 < L := by
    by_cases h1 : g (x, y) = 0
    · exact hs' x y fun h2 ↦ h0 ⟨h1, h2⟩
    · exact hs x y h1
  have h1 := hO (x + 1) y (by omega) (by omega)
  have h2 := hO (x - 2) (y + 3) (by omega) (by omega)
  have h3 := hO x (y + 1) (by omega) (by omega)
  rw [occupied_one (by omega), occupied_one (by omega), add_sub_cancel_right] at h1
  rw [occupied_three (by omega), occupied_three (by omega), sub_add_cancel,
    add_sub_cancel_right] at h2
  rw [occupied_seven (by omega), occupied_seven (by omega), add_sub_cancel_right] at h3
  exact letter_ext _ _ h1 h2 h3

/-! ### Words -/

/-- The words of `n + 1` letters that follow each other. -/
def words (n : ℕ) : Finset (Fin (n + 1) → Fin 5) :=
  univ.filter fun w ↦ ∀ k : Fin n, Follows (w k.castSucc) (w k.succ)

/-- The number of words of `n + 1` letters with a given first letter, by recursion. -/
def wordCount : ℕ → Fin 5 → ℕ
  | 0, _ => 1
  | n + 1, l => ∑ m, if Follows l m then wordCount n m else 0

theorem wordCount_le (n : ℕ) (l : Fin 5) : wordCount n l ≤ #((words n).filter fun w ↦ w 0 = l) := by
  induction n generalizing l with
  | zero =>
    refine card_pos.2 ⟨fun _ ↦ l, ?_⟩
    simp [words]
  | succ n ih =>
    have hsub : (univ.filter fun m ↦ Follows l m).biUnion
        (fun m ↦ ((words n).filter fun w ↦ w 0 = m).image (Fin.cons (α := fun _ ↦ Fin 5) l)) ⊆
          (words (n + 1)).filter fun w ↦ w 0 = l := by
      intro w hw
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_image, words] at hw ⊢
      obtain ⟨m, hm, w, ⟨hw, rfl⟩, rfl⟩ := hw
      refine ⟨fun k ↦ ?_, by simp⟩
      refine Fin.cases ?_ (fun k ↦ ?_) k
      · simpa using hm
      · simpa [← Fin.succ_castSucc] using hw k
    refine le_trans ?_ (card_le_card hsub)
    rw [card_biUnion]
    · rw [wordCount, ← sum_filter]
      refine sum_le_sum fun m _ ↦ ?_
      rw [card_image_of_injective _ (Fin.cons_right_injective (α := fun _ ↦ Fin 5) l)]
      exact ih m
    · intro m _ m' _ hmm
      refine disjoint_left.2 ?_
      simp only [mem_image, mem_filter]
      rintro _ ⟨w, ⟨-, rfl⟩, rfl⟩ ⟨w', ⟨-, rfl⟩, h⟩
      exact hmm (by rw [Fin.cons_right_injective (α := fun _ ↦ Fin 5) l h])

/-- There are at least `8289731` words with `15` letters. -/
theorem le_card_words : 8289731 ≤ #(words 14) := by
  calc 8289731 = ∑ l, wordCount 14 l := by decide +kernel
    _ ≤ ∑ l, #((words 14).filter fun w ↦ w 0 = l) := sum_le_sum fun l _ ↦ wordCount_le 14 l
    _ = #(words 14) := (card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _).symm

/-! ### Independent words -/

/-- The letter `k` of the word with the number `(i, j)`; it is `0` outside the words. -/
def letterOf {q r : ℕ} (f : Fin q × Fin r → words 14) (i j k : ℤ) : Fin 5 :=
  if h : (1 ≤ i ∧ i ≤ q) ∧ (0 ≤ j ∧ j < r) ∧ 0 ≤ k ∧ k < 15 then
    (f (⟨(i - 1).toNat, by omega⟩, ⟨j.toNat, by omega⟩)).val ⟨k.toNat, by omega⟩ else 0

/-- The letters on the lattice: the word `(i, j)` begins at the site `(16 i, 8 j)`. -/
def place {q r : ℕ} (f : Fin q × Fin r → words 14) (p : ℤ × ℤ) : Fin 5 :=
  if (p.1 - p.2) % 8 = 0 then letterOf f (p.1 / 16) ((p.2 - p.1 % 16) / 8) (p.1 % 16) else 0

theorem letterOf_apply {q r : ℕ} (f : Fin q × Fin r → words 14) (i : Fin q) (j : Fin r)
    (k : Fin 15) : letterOf f (i + 1) j k = (f (i, j)).val k := by
  rw [letterOf, dite_eq_left (by omega)]
  simp

theorem follows_zero : ∀ l, Follows l 0 ∧ Follows 0 l := by decide

theorem follows_letterOf {q r : ℕ} (f : Fin q × Fin r → words 14) (i j k : ℤ) :
    Follows (letterOf f i j k) (letterOf f i j (k + 1)) := by
  unfold letterOf
  split_ifs with h h'
  · have := (mem_filter.1 (f (⟨(i - 1).toNat, by omega⟩, ⟨j.toNat, by omega⟩)).property).2
      ⟨k.toNat, by omega⟩
    rw [show (⟨(k + 1).toNat, by omega⟩ : Fin 15) = Fin.succ (⟨k.toNat, by omega⟩ : Fin 14) from
      Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact this
  · exact (follows_zero _).1
  · exact (follows_zero _).2
  · exact (follows_zero _).1

theorem valid_place {q r : ℕ} (f : Fin q × Fin r → words 14) : Valid (place f) := by
  intro x y
  unfold place
  by_cases h : (x - y) % 8 = 0
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
    by_cases hk : x % 16 = 15
    · have : letterOf f (x / 16) ((y - x % 16) / 8) (x % 16) = 0 := by
        rw [letterOf, dite_eq_right (by omega)]
      simp only [this]
      exact (follows_zero _).2
    · simp only [show (x + 1) / 16 = x / 16 by omega, show (x + 1) % 16 = x % 16 + 1 by omega,
        show y + 1 - (x % 16 + 1) = y - x % 16 by ring]
      exact follows_letterOf f _ _ _
  · rw [ite_eq_right h]
    exact (follows_zero _).2

theorem supported_place {L q r : ℕ} (hq : 16 * q + 16 ≤ L) (hr : 8 * r + 10 ≤ L)
    (f : Fin q × Fin r → words 14) : Supported L (place f) := by
  intro x y h
  unfold place letterOf at h
  split_ifs at h with h1 h2
  · dsimp only at h1 h2
    omega
  · exact absurd rfl h
  · exact absurd rfl h

theorem place_injective {q r : ℕ} :
    Function.Injective (place : (Fin q × Fin r → words 14) → ℤ × ℤ → Fin 5) := by
  intro f f' h
  funext ⟨i, j⟩
  refine Subtype.ext (funext fun k ↦ ?_)
  have h1 := congrFun h (16 * ((i : ℤ) + 1) + k, 8 * (j : ℤ) + k)
  have hk := k.isLt
  unfold place at h1
  rw [ite_eq_left (by dsimp only; omega), ite_eq_left (by dsimp only; omega)] at h1
  simp only [show (16 * ((i : ℤ) + 1) + k) / 16 = i + 1 by omega,
    show (16 * ((i : ℤ) + 1) + k) % 16 = k by omega, add_sub_cancel_right,
    show 8 * (j : ℤ) / 8 = j by omega, letterOf_apply] at h1
  exact h1

/-- **The size of the drum**: at least `8289731` configurations for every `128` sites, up to the
boundary. -/
theorem le_ncard_checkerboardDrum (L : ℕ) :
    8289731 ^ ((L / 16 - 1) * ((L - 10) / 8)) ≤ (checkerboardDrum L).ncard := by
  rcases Nat.lt_or_ge L 32 with hL | hL
  · rw [show L / 16 - 1 = 0 by omega, zero_mul, pow_zero]
    exact (Set.ncard_pos (finite_fragment (filter_subset _ _))).2 ⟨_, ReflTransGen.refl⟩
  set q := L / 16 - 1 with hq
  set r := (L - 10) / 8 with hr
  have hq' : 16 * q + 16 ≤ L := by omega
  have hr' : 8 * r + 10 ≤ L := by omega
  have hinj : Function.Injective fun f : Fin q × Fin r → words 14 ↦ config L (place f) :=
    fun f f' h ↦ place_injective
      (config_injective (supported_place hq' hr' f) (supported_place hq' hr' f') h)
  calc 8289731 ^ (q * r) ≤ #(words 14) ^ (q * r) := Nat.pow_le_pow_left le_card_words _
    _ = Nat.card (Fin q × Fin r → words 14) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
        simp
    _ = (Set.range fun f : Fin q × Fin r → words 14 ↦ config L (place f)).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
    _ ≤ _ := Set.ncard_le_ncard (by
        rintro _ ⟨f, rfl⟩
        exact config_mem_drum _ (valid_place f) (supported_place hq' hr' f))
          (finite_fragment (filter_subset _ _))

/-! ### Comparison with the printed bound -/

/-- The upper bound printed in the source, `boundch`. -/
noncomputable def checkerboardPrintedBound (L : ℕ) : ℝ := 4 * (φ ^ (1 / 4 : ℝ)) ^ L ^ 2

theorem goldenRatio_pow_le : φ ^ 32 ≤ 4900000 := by
  have h := Real.goldenRatio_sq
  have h1 := Real.one_lt_goldenRatio
  have h2 : φ < 1.6181 := by nlinarith
  have h4 : φ ^ 4 = 3 * φ + 2 := by linear_combination (φ ^ 2 + φ + 2) * h
  have h8 : φ ^ 8 = 21 * φ + 13 := by
    rw [show φ ^ 8 = (φ ^ 4) ^ 2 by ring, h4]; linear_combination 9 * h
  have h16 : φ ^ 16 = 987 * φ + 610 := by
    rw [show φ ^ 16 = (φ ^ 8) ^ 2 by ring, h8]; linear_combination 441 * h
  have h32 : φ ^ 32 = 2178309 * φ + 1346269 := by
    rw [show φ ^ 32 = (φ ^ 16) ^ 2 by ring, h16]; linear_combination 987 ^ 2 * h
  rw [h32]
  linarith

/-- **The printed upper bound fails for every `L ≥ 1600`.** -/
theorem printed_bound_lt_ncard_checkerboardDrum {L : ℕ} (hL : 1600 ≤ L) :
    checkerboardPrintedBound L < (checkerboardDrum L).ncard := by
  have h1 : (8289731 : ℝ) ^ ((L / 16 - 1) * ((L - 10) / 8)) ≤ (checkerboardDrum L).ncard := by
    exact_mod_cast le_ncard_checkerboardDrum L
  refine lt_of_lt_of_le ?_ h1
  obtain ⟨e, he⟩ : ∃ e, L ^ 2 = e + 50 * L := ⟨L ^ 2 - 50 * L, by
    rw [Nat.sub_add_cancel]; nlinarith⟩
  have he' : e ≤ (L / 16 - 1) * ((L - 10) / 8) * 128 := by
    obtain ⟨q, hq⟩ : ∃ q, q = L / 16 - 1 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (L - 10) / 8 := ⟨_, rfl⟩
    rw [← hq, ← hr]
    have hq' : L ≤ 16 * q + 31 := by omega
    have hr' : L ≤ 8 * r + 17 := by omega
    nlinarith
  have hp : (0 : ℝ) < φ ^ 32 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 128 := ⟨_, rfl⟩
  rw [← hm] at he'
  have ha : ((φ ^ (1 / 4 : ℝ)) ^ L ^ 2) ^ m = (φ ^ 32) ^ (e + 50 * L) := by
    rw [← he, ← pow_mul, mul_comm, show m = 4 * 32 by omega, pow_mul, pow_mul,
      ← Real.rpow_natCast (φ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul Real.goldenRatio_pos.le]
    norm_num
  have h4 : (4 : ℝ) ^ m ≤ (1.68 ^ 25) ^ 16 := by
    rw [show m = 8 * 16 by omega, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine lt_of_pow_lt_pow_left₀ m (by positivity) ?_
  calc checkerboardPrintedBound L ^ m = 4 ^ m * (φ ^ 32) ^ (50 * L) * (φ ^ 32) ^ e := by
        rw [checkerboardPrintedBound, mul_pow, ha, pow_add]; ring
    _ ≤ (1.68 ^ 25) ^ 16 * (1.68 ^ 30) ^ (50 * L) * (φ ^ 32) ^ e := by
        gcongr
        exact goldenRatio_pow_le.trans (by norm_num)
    _ = 1.68 ^ (400 + 1500 * L) * (φ ^ 32) ^ e := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 2; ring
    _ < 1.68 ^ e * (φ ^ 32) ^ e := by
        gcongr
        · norm_num
        · nlinarith
    _ = (1.68 * φ ^ 32) ^ e := (mul_pow _ _ _).symm
    _ ≤ 8289731 ^ e := by
        gcongr
        linarith [goldenRatio_pow_le]
    _ ≤ 8289731 ^ ((L / 16 - 1) * ((L - 10) / 8) * m) := pow_le_pow_right₀ (by norm_num) he'
    _ = _ := pow_mul _ _ _

/-- The printed growth rate `log φ / 4` is smaller than that of the lower bound
`le_ncard_checkerboardDrum`. -/
theorem log_goldenRatio_div_four_lt : Real.log φ / 4 < Real.log 8289731 / 128 := by
  have h := Real.log_lt_log (by positivity)
    (lt_of_le_of_lt goldenRatio_pow_le (by norm_num : (4900000 : ℝ) < 8289731))
  rw [Real.log_pow] at h
  push_cast at h
  linarith

end LGT.QuantumDrum
