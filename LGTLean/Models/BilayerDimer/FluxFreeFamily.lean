/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.OrderedWord
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Exponentially many fragments without flux and with vanishing subcharges

For the bilayer dimer model of arXiv:2011.10055v1 on the cylinder of circumference 4 and length
`12 n` there are `4^n` states with the flux `0` and with `Q_φ = 0` for every `φ`, and no two of them
are in the same fragment (`exists_flux_free_family`). So the labels `{Q_φ}` of the source
(`main.tex`, line 490) are incomplete without flux as well.

**The states.** A piece of length 3 without net flux has two dimers between the layers and gives
`a_1 a_0⁻¹` in the ordered word of `LGTLean/Models/BilayerDimer/OrderedWord.lean`. Exchanging the
layers and rotating by one site gives the inverse exponents; at an odd position `x` the letter `a_1`
is replaced by `a_{-1}`. With `a_0 = 1` and free `a_1`, `a_{-1}`, which is allowed since these two
need not commute at the circumference 4, a sequence of pieces gives a word in which the two letters
alternate. It is reduced, so different sequences have different words. The exponents are chosen in
the pattern `ε, ε', -ε, -ε'`, so that all subcharges vanish.

The states are not said to be frozen: that they are in different fragments follows from the
conservation of the word.

**What this does not show.** Nothing is said on the size of the fragments. The statement of the
source that the model is only weakly fragmented without flux (line 503) is about the part of the
states in the largest fragment and is neither proved nor refuted here; an argument on paper against
it is in `docs/conjectures/dynamics_candidates.md`.
-/

open Finset

namespace LGT.BilayerDimer

/-! ### States made of closed pieces -/

/-- The pieces `p 0, …, p (n - 1)` of length `l`, one after the other. -/
def glue {Y : ℕ} (l n : ℕ) (p : ℕ → Occupation Y) : Occupation Y where
  a z x y := if x < l * n then (p (x / l)).a z (x % l) y else 0
  b z x y := if x < l * n then (p (x / l)).b z (x % l) y else 0
  h x y := if x < l * n then (p (x / l)).h (x % l) y else 0

section glue

variable {Y l n : ℕ} {p : ℕ → Occupation Y}

theorem mul_add_lt {i j : ℕ} (hi : i < n) (hj : j < l) : l * i + j < l * n :=
  calc l * i + j < l * i + l := by omega
    _ = l * (i + 1) := by ring
    _ ≤ l * n := Nat.mul_le_mul_left _ hi

theorem div_mod {i j : ℕ} (hj : j < l) : (l * i + j) / l = i ∧ (l * i + j) % l = j := by
  have hl : 0 < l := by omega
  constructor
  · rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hj, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem glue_a {i j : ℕ} (hi : i < n) (hj : j < l) (z : Bool) (y : ZMod Y) :
    (glue l n p).a z (l * i + j) y = (p i).a z j y := by
  simp [glue, mul_add_lt hi hj, div_mod hj]

theorem glue_b {i j : ℕ} (hi : i < n) (hj : j < l) (z : Bool) (y : ZMod Y) :
    (glue l n p).b z (l * i + j) y = (p i).b z j y := by
  simp [glue, mul_add_lt hi hj, div_mod hj]

theorem glue_h {i j : ℕ} (hi : i < n) (hj : j < l) (y : ZMod Y) :
    (glue l n p).h (l * i + j) y = (p i).h j y := by
  simp [glue, mul_add_lt hi hj, div_mod hj]

theorem isState_glue (hl : 0 < l) (hp : ∀ i, IsState l (p i)) : IsState (l * n) (glue l n p) where
  sum_eq_one z x y hx := by
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < l ∧ x = l * i + j :=
      ⟨x / l, x % l, Nat.mod_lt _ hl, (Nat.div_add_mod x l).symm⟩
    have hi : i < n := by
      by_contra hi
      have := Nat.mul_le_mul_left l (not_lt.1 hi)
      omega
    have e : left ((glue l n p).a z) (l * i + j) y = left ((p i).a z) j y := by
      rcases j with _ | j
      · rcases i with _ | i
        · rfl
        · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
          have := glue_a (l := k + 1) (n := n) (p := p) (show i < n by omega)
            (show k < k + 1 by omega) z y
          rw [show (k + 1) * (i + 1) + 0 = (k + 1) * i + k + 1 by ring]
          exact this.trans ((hp i).a_eq_zero z k y le_rfl)
      · exact glue_a hi (show j < l by omega) z y
    rw [e, glue_a hi hj, glue_b hi hj, glue_b hi hj, glue_h hi hj]
    exact (hp i).sum_eq_one z j y hj
  a_eq_zero z x y hx := by
    simp only [glue]
    split_ifs with h
    · refine (hp _).a_eq_zero z _ y ?_
      have h1 := Nat.div_add_mod x l
      have h2 : x / l < n := Nat.div_lt_of_lt_mul h
      have h3 := Nat.mul_le_mul_left l (show x / l + 1 ≤ n from h2)
      by_contra h4
      have : l * (x / l + 1) = l * (x / l) + l := by ring
      omega
    · rfl
  b_eq_zero z x y hx := by simp [glue, not_lt.2 hx]
  h_eq_zero x y hx := by simp [glue, not_lt.2 hx]

theorem sgn_mul_add (hl : Even l) (i j : ℕ) (y : ZMod Y) : sgn (l * i + j) y = sgn j y := by
  rw [sgn, sgn, pow_add, (hl.mul_right i).neg_one_pow, one_mul]

variable (hl : Even l) (hf : ∀ i, flux l (p i) = 0)

include hl in
theorem crossing_glue {i j : ℕ} (hi : i < n) (hj : j < l) (y : ZMod Y) :
    crossing (glue l n p) (l * i + j) y = crossing (p i) j y := by
  rw [crossing, crossing, glue_b hi hj, glue_b hi hj, sgn_mul_add hl]

include hl hf in
theorem chirality_glue_mul {i : ℕ} (hi : i ≤ n) (y : ZMod Y) :
    chirality (glue l n p) (l * i) y = 0 := by
  induction i with
  | zero => simp [chirality]
  | succ i ih =>
    have h := ih (by omega)
    rw [chirality] at h ⊢
    rw [mul_add, mul_one, sum_range_add, h, zero_add]
    rw [sum_congr rfl fun j hj ↦ crossing_glue hl (show i < n by omega) (mem_range.1 hj) y]
    exact congrFun (hf i) y

include hl hf in
theorem chirality_glue {i j : ℕ} (hi : i < n) (hj : j < l) (y : ZMod Y) :
    chirality (glue l n p) (l * i + j) y = chirality (p i) j y := by
  have h := chirality_glue_mul hl hf hi.le y
  rw [chirality] at h
  rw [chirality, sum_range_add, h, zero_add, chirality]
  refine sum_congr rfl fun k hk ↦ crossing_glue hl hi ?_ y
  have := mem_range.1 hk
  omega

include hl hf in
theorem flux_glue : flux (l * n) (glue l n p) = 0 :=
  funext fun y ↦ chirality_glue_mul hl hf le_rfl y

include hl hf in
/-- The word of a sequence of closed pieces without flux is the product of their words. -/
theorem word_glue {G : Type*} [Group G] (a : ℤ → G) :
    word a (l * n) (glue l n p) = ((List.range n).map fun i ↦ word a l (p i)).prod := by
  suffices H : ∀ k ≤ n, word a (l * k) (glue l n p) =
      ((List.range k).map fun i ↦ word a l (p i)).prod from H n le_rfl
  intro k hk
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← ih (by omega), List.map_singleton,
      List.prod_singleton, mul_add, mul_one, word, List.range_add, List.map_append,
      List.prod_append, word, word, List.map_map]
    congr 2
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.1 hj
    simp only [Function.comp, columnWord, letter]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    rw [chirality_glue hl hf (by omega) hj, sgn_mul_add hl, glue_h (by omega) hj]

include hl hf in
/-- The subcharges of a sequence of closed pieces without flux are the sums of theirs. -/
theorem subcharge_glue [NeZero Y] (φ : ℤ) :
    subcharge (l * n) (glue l n p) φ = ∑ i ∈ range n, subcharge l (p i) φ := by
  suffices H : ∀ k ≤ n, subcharge (l * k) (glue l n p) φ = ∑ i ∈ range k, subcharge l (p i) φ from
    H n le_rfl
  intro k hk
  induction k with
  | zero => simp [subcharge]
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega), mul_add, mul_one, subcharge, sum_range_add, subcharge,
      subcharge]
    congr 1
    refine sum_congr rfl fun j hj ↦ sum_congr rfl fun y _ ↦ ?_
    have hj := mem_range.1 hj
    rw [chirality_glue hl hf (by omega) hj, sgn_mul_add hl, glue_h (by omega) hj]

end glue

/-! ### The piece of length three -/

/-- The dimers along the cylinder in the piece of length 3. -/
def baseA (z : Bool) (j : ℕ) (y : ZMod 4) : ℕ :=
  if (j = 0 ∧ ((z = false ∧ (y = 0 ∨ y = 1)) ∨ (z = true ∧ (y = 1 ∨ y = 2)))) ∨
      (j = 1 ∧ ((z = false ∧ y = 2) ∨ (z = true ∧ y = 0))) then 1 else 0

/-- The dimers around the cylinder in the piece of length 3. -/
def baseB (z : Bool) (j : ℕ) (y : ZMod 4) : ℕ :=
  if (j = 0 ∧ ((z = false ∧ y = 2) ∨ (z = true ∧ y = 3))) ∨
      (j = 2 ∧ ((z = false ∧ y = 3) ∨ (z = true ∧ y = 2))) then 1 else 0

/-- The dimers between the layers in the piece of length 3. -/
def baseH (j : ℕ) (y : ZMod 4) : ℕ :=
  if (j = 1 ∧ y = 3) ∨ (j = 2 ∧ y = 1) then 1 else 0

/-- Two pieces of length 3, one after the other. Where the choice is `true`, the layers are
exchanged and the piece is rotated by one site. -/
def pair (c c' : Bool) : Occupation 4 where
  a z x y := if x < 3 then baseA (xor z c) x (y + if c then 1 else 0)
    else baseA (xor z c') (x - 3) (y + if c' then 1 else 0)
  b z x y := if x < 3 then baseB (xor z c) x (y + if c then 1 else 0)
    else baseB (xor z c') (x - 3) (y + if c' then 1 else 0)
  h x y := if x < 3 then baseH x (y + if c then 1 else 0)
    else baseH (x - 3) (y + if c' then 1 else 0)

theorem isState_pair (c c' : Bool) : IsState 6 (pair c c') where
  sum_eq_one := by
    have key : ∀ c c' z, ∀ x < 6, ∀ y, (pair c c').a z x y + left ((pair c c').a z) x y +
        (pair c c').b z x y + (pair c c').b z x (y - 1) + (pair c c').h x y = 1 := by decide
    exact fun z x y hx ↦ key c c' z x hx y
  a_eq_zero z x y hx := by
    simp only [pair, baseA]
    split_ifs <;> first | rfl | omega
  b_eq_zero z x y hx := by
    simp only [pair, baseB]
    split_ifs <;> first | rfl | omega
  h_eq_zero x y hx := by
    simp only [pair, baseH]
    split_ifs <;> first | rfl | omega

theorem flux_pair (c c' : Bool) : flux 6 (pair c c') = 0 := by
  have key : ∀ c c' y, flux 6 (pair c c') y = 0 := by decide
  exact funext (key c c')

/-- The two letters that do not commute; the letter of the chirality `0` is left out. -/
def freeLetter (φ : ℤ) : FreeGroup Bool :=
  if φ = 1 then FreeGroup.of false else if φ = -1 then FreeGroup.of true else 1

theorem commute_freeLetter (φ ψ : ℤ) (h : |φ - ψ| < (2 : ℕ)) :
    Commute (freeLetter φ) (freeLetter ψ) := by
  rw [abs_lt] at h
  unfold freeLetter
  split_ifs with h1 h2 h3 h4 h5
  all_goals first
    | exact Commute.refl _
    | exact Commute.one_left _
    | exact Commute.one_right _
    | (exfalso; push_cast at h; omega)

theorem word_pair (c c' : Bool) :
    word freeLetter 6 (pair c c') = FreeGroup.mk [(false, !c), (true, c')] := by
  apply FreeGroup.toWord_injective
  revert c c'
  decide

/-- Two pairs with opposite choices have no subcharges together. -/
theorem subcharge_pair (c c' : Bool) (φ : ℤ) :
    subcharge 6 (pair c c') φ + subcharge 6 (pair (!c) (!c')) φ = 0 := by
  by_cases h : φ ∈ Icc (-2 : ℤ) 2
  · revert c c'
    fin_cases h <;> decide
  · have key : ∀ c c', ∀ x < 6, ∀ y, chirality (pair c c') x y ∈ Icc (-2 : ℤ) 2 := by decide
    have h0 (c c' : Bool) : subcharge 6 (pair c c') φ = 0 := by
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ ?_
      have : chirality (pair c c') x y ≠ φ := fun e ↦
        h (e ▸ key c c' x (mem_range.1 hx) y)
      simp [this]
    rw [h0, h0, add_zero]

/-! ### The family -/

/-- The word of a sequence of pairs, as a list. The two letters alternate. -/
def pairsWord (n : ℕ) (c : ℕ → Bool × Bool) : List (Bool × Bool) :=
  (List.range n).flatMap fun i ↦ [(false, !(c i).1), (true, (c i).2)]

theorem isReduced_pairsWord (n : ℕ) (c : ℕ → Bool × Bool) :
    FreeGroup.IsReduced (pairsWord n c) ∧
      ∀ q ∈ (pairsWord n c).getLast?, q.1 = true := by
  induction n with
  | zero => simp [pairsWord, FreeGroup.IsReduced]
  | succ n ih =>
    have e : pairsWord (n + 1) c = pairsWord n c ++ [(false, !(c n).1), (true, (c n).2)] := by
      simp [pairsWord, List.range_succ]
    rw [e]
    refine ⟨?_, by simp⟩
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨ih.1, by simp, fun q hq r hr hqr ↦ ?_⟩
    have h1 := ih.2 q hq
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
    rw [← hr, h1] at hqr
    simp at hqr

theorem word_pairs (n : ℕ) (c : ℕ → Bool × Bool) :
    word freeLetter (6 * n) (glue 6 n fun i ↦ pair (c i).1 (c i).2) =
      FreeGroup.mk (pairsWord n c) := by
  rw [word_glue (by decide) fun i ↦ flux_pair _ _]
  induction n with
  | zero => simp [pairsWord, FreeGroup.one_eq_mk]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp [pairsWord, List.range_succ, word_pair, FreeGroup.mul_mk]

theorem pairsWord_injective {n : ℕ} {c c' : ℕ → Bool × Bool}
    (h : pairsWord n c = pairsWord n c') : ∀ i < n, c i = c' i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e (c : ℕ → Bool × Bool) :
        pairsWord (n + 1) c = pairsWord n c ++ [(false, !(c n).1), (true, (c n).2)] := by
      simp [pairsWord, List.range_succ]
    rw [e, e] at h
    have h' := List.append_inj' h rfl
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h'.1 i hi
    · have := h'.2
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true, Bool.not_inj_iff] at this
      exact Prod.ext this.1 this.2

/-- **Different sequences of pairs are in different fragments.** All these states have the flux
`0`. -/
theorem not_connected_pairs {n : ℕ} {c c' : ℕ → Bool × Bool}
    {s s' : State (6 * n) 4} (hs : s.val = glue 6 n fun i ↦ pair (c i).1 (c i).2)
    (hs' : s'.val = glue 6 n fun i ↦ pair (c' i).1 (c' i).2) (h : Connected (6 * n) s s') :
    ∀ i < n, c i = c' i := by
  have h1 := Connected.word_eq (m := 2) commute_freeLetter h
  rw [hs, hs', word_pairs, word_pairs] at h1
  have h2 := congrArg FreeGroup.toWord h1
  rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, (isReduced_pairsWord n c).1.reduce_eq,
    (isReduced_pairsWord n c').1.reduce_eq] at h2
  exact pairsWord_injective h2

/-- The choices with every second pair opposite to the one before. -/
def balanced (c : ℕ → Bool × Bool) (i : ℕ) : Bool × Bool :=
  if i % 2 = 0 then c (i / 2) else (!(c (i / 2)).1, !(c (i / 2)).2)

theorem flux_balanced (n : ℕ) (c : ℕ → Bool × Bool) :
    flux (6 * (2 * n)) (glue 6 (2 * n) fun i ↦ pair (balanced c i).1 (balanced c i).2) = 0 :=
  flux_glue (l := 6) (by decide) fun i ↦ flux_pair _ _

theorem subcharge_balanced (n : ℕ) (c : ℕ → Bool × Bool) (φ : ℤ) :
    subcharge (6 * (2 * n)) (glue 6 (2 * n) fun i ↦ pair (balanced c i).1 (balanced c i).2) φ =
      0 := by
  rw [subcharge_glue (by decide) fun i ↦ flux_pair _ _]
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : balanced c (2 * n) = c n := by simp [balanced]
    have h2 : balanced c (2 * n + 1) = (!(c n).1, !(c n).2) := by
      have : (2 * n + 1) / 2 = n := by omega
      simp [balanced, this]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, add_assoc,
      h1, h2, subcharge_pair, add_zero]

/-- **The labels are incomplete without flux.** On the cylinder of circumference 4 and length `12 n`
there are `4^n` states with the flux `0` and with all chiral subcharges `0`, and no two of them are
connected by flips. -/
theorem exists_flux_free_family (n : ℕ) : ∃ s : (Fin n → Bool × Bool) → State (12 * n) 4,
    (∀ c, flux (12 * n) (s c).val = 0 ∧ subcharge (12 * n) (s c).val = 0) ∧
    ∀ c c', c ≠ c' → ¬ Connected (12 * n) (s c) (s c') := by
  rw [show 12 * n = 6 * (2 * n) by ring]
  let e : (Fin n → Bool × Bool) → ℕ → Bool × Bool :=
    fun c i ↦ if h : i < n then c ⟨i, h⟩ else (false, false)
  let t (c : ℕ → Bool × Bool) : Occupation 4 :=
    glue 6 (2 * n) fun i ↦ pair (balanced c i).1 (balanced c i).2
  refine ⟨fun c ↦ ⟨t (e c), isState_glue (by norm_num) fun i ↦ isState_pair _ _⟩,
    fun c ↦ ⟨flux_balanced n (e c), ?_⟩, fun c c' hc h ↦ hc ?_⟩
  · exact funext fun φ ↦ subcharge_balanced n (e c) φ
  · have h1 := not_connected_pairs (c := balanced (e c)) (c' := balanced (e c')) rfl rfl h
    ext1 i
    have h2 := h1 (2 * i) (by omega)
    simpa [balanced, e] using h2

end LGT.BilayerDimer
