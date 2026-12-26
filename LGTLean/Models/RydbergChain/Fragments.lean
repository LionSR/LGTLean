/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RydbergChain.Defs
import LGTLean.Models.RydbergChain.Runs
import Mathlib.Tactic.IntervalCases

/-!
# The fragments are the patterns of net charges

For the constrained `U(1)` lattice gauge theory of arXiv:2505.18143v1, `main.tex`, two
configurations of the Rydberg chain lie in the same fragment if and only if the clusters of charges
have the same net charges, read from left to right (`reachable_iff`). The source states this in
words (line 89, and lines 702-704) and counts the fragments with it.

A configuration of `N` atoms, padded with two atoms in the ground state at each end and closed by an
excited atom, is a word of length `N + 5` (`word`). It is given by the lengths of its runs of atoms
in the ground state (`runs`), and all lists of runs with `IsRunList` and the total length `N + 5`
occur (`exists_config`). A flip of an atom is a step `RunStep` or its inverse. -/

namespace LGT.RydbergChain

variable {N : ℕ}

/-- The word of the padded chain, closed by an excited atom. -/
def word (s : Fin N → Bool) : List Bool :=
  false :: false :: (List.ofFn s ++ [false, false, true])

@[simp] theorem length_word (s : Fin N → Bool) : (word s).length = N + 5 := by simp [word]

theorem word_injective : Function.Injective (word (N := N)) := by
  intro s s' h
  simpa [word] using h

theorem getElem?_word (s : Fin N → Bool) {i : ℕ} (hi : i < N + 4) :
    (word s)[i]? = some (padded s i) := by
  match i with
  | 0 => simp [word, padded]
  | 1 => simp [word, padded]
  | i + 2 =>
    simp only [word, List.getElem?_cons_succ, padded, Nat.add_sub_cancel]
    rcases lt_or_ge i N with h | h
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    · rw [List.getElem?_append_right (by simpa using h)]
      simp only [List.length_ofFn]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : k < 2 := by omega
      interval_cases k <;> simp

theorem word_flip (s : Fin N → Bool) (j : Fin N) :
    word (flip s j) = (word s).set (j + 2) (!s j) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  rcases lt_or_ge i (N + 4) with hi | hi
  · rw [getElem?_word _ hi]
    split_ifs with h h'
    · rw [← h, padded_flip_self]
    · simp at h'; omega
    · rw [padded_flip_of_ne _ _ (Ne.symm h), getElem?_word _ hi]
  · rw [ite_eq_right (by omega)]
    rcases hi.eq_or_lt with rfl | hi
    · simp [word]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- A flip of an atom to the excited state, in terms of words. -/
inductive WordStep : List Bool → List Bool → Prop
  | left (u v : List Bool) : WordStep (u ++ false :: false :: false :: false :: true :: v)
      (u ++ false :: false :: true :: false :: true :: v)
  | right (u v : List Bool) : WordStep (u ++ true :: false :: false :: false :: false :: v)
      (u ++ true :: false :: true :: false :: false :: v)

theorem eq_append_of_getElem? {w : List Bool} {j : ℕ} {a b c d e : Bool} (ha : w[j]? = some a)
    (hb : w[j + 1]? = some b) (hc : w[j + 2]? = some c) (hd : w[j + 3]? = some d)
    (he : w[j + 4]? = some e) :
    w = w.take j ++ a :: b :: c :: d :: e :: w.drop (j + 5) := by
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hb
  obtain ⟨h3, h3'⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨h4, h4'⟩ := List.getElem?_eq_some_iff.1 hd
  obtain ⟨h5, h5'⟩ := List.getElem?_eq_some_iff.1 he
  conv_lhs => rw [← List.take_append_drop j w, List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3, List.drop_eq_getElem_cons h4,
    List.drop_eq_getElem_cons h5, h1', h2', h3', h4', h5']

theorem wordStep_flip {s : Fin N → Bool} {j : Fin N} (hj : CanFlip s j) (h : s j = false) :
    WordStep (word s) (word (flip s j)) := by
  have hN := j.isLt
  obtain ⟨h1, h3, h04⟩ := hj
  have hlen : (word s).length = N + 5 := length_word s
  have e := eq_append_of_getElem? (getElem?_word s (i := j) (by omega))
    (getElem?_word s (i := j + 1) (by omega)) (getElem?_word s (i := j + 2) (by omega))
    (getElem?_word s (i := j + 3) (by omega)) (getElem?_word s (i := j + 4) (by omega))
  have ht : ((word s).take j).length = j := by simp; omega
  rw [word_flip, h]
  generalize (word s).take j = u at e ht
  generalize (word s).drop (j + 5) = v at e
  rw [e, padded_add_two, h, h1, h3, ← ht]
  cases h0 : padded s j <;> cases h4 : padded s (j + 4) <;> simp only [h0, h4, ne_eq,
    not_true_eq_false, reduceCtorEq] at h04
  · rw [ht, h0, h4]
    simpa [List.set_append, ht] using WordStep.left u v
  · rw [ht, h0, h4]
    simpa [List.set_append, ht] using WordStep.right u v

theorem exists_flip_of_wordStep {s s' : Fin N → Bool} (h : WordStep (word s) (word s')) :
    ∃ j, CanFlip s j ∧ s' = flip s j := by
  have key (u v : List Bool) (a e : Bool) (hae : a ≠ e)
      (h1 : word s = u ++ a :: false :: false :: false :: e :: v)
      (h2 : word s' = u ++ a :: false :: true :: false :: e :: v) :
      ∃ j, CanFlip s j ∧ s' = flip s j := by
    have hl := congrArg List.length h1
    simp only [length_word, List.length_append, List.length_cons] at hl
    have g (i : ℕ) (hi : i < N + 4) : (word s)[i]? = some (padded s i) := getElem?_word s hi
    have g2 : (word s)[u.length + 2]? = some false := by rw [h1]; simp
    have g2' : (word s')[u.length + 2]? = some true := by rw [h2]; simp
    have hlt : u.length + 2 < N + 4 := by omega
    rw [getElem?_word s' hlt, Option.some_inj] at g2'
    have hj : u.length < N := by
      by_contra hj
      simp [padded, hj] at g2'
    refine ⟨⟨u.length, hj⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · have := g (u.length + 1) (by omega); rw [h1] at this; simpa using this.symm
    · have := g (u.length + 3) (by omega); rw [h1] at this; simpa using this.symm
    · have h0 := g u.length (by omega)
      have h4 := g (u.length + 4) (by omega)
      rw [h1] at h0 h4
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some_inj] at h0
      simp only [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some_inj] at h4
      change padded s u.length ≠ padded s (u.length + 4)
      rwa [← h0, ← h4]
    · apply word_injective
      have hs : s ⟨u.length, hj⟩ = false := by
        rw [g _ hlt, Option.some_inj] at g2
        rw [← padded_add_two s ⟨u.length, hj⟩]
        exact g2
      rw [word_flip, hs, h1, h2]
      simp
  generalize hw : word s = w at h
  generalize hw' : word s' = w' at h
  cases h with
  | left u v => exact key u v false true (by simp) hw hw'
  | right u v => exact key u v true false (by simp) hw hw'

theorem adj_iff_wordStep (c c' : Config N) :
    (fragmentGraph N).Adj c c' ↔ WordStep (word c.val) (word c'.val) ∨
      WordStep (word c'.val) (word c.val) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [h]
    cases hs : c.val j with
    | false => exact .inl (wordStep_flip hj hs)
    | true =>
      right
      have := wordStep_flip (canFlip_flip.2 hj) (by simp [flip, hs])
      rwa [flip_flip] at this
  · rintro (h | h)
    · exact exists_flip_of_wordStep h
    · exact SimpleGraph.Adj.symm (exists_flip_of_wordStep h : (fragmentGraph N).Adj c' c)

theorem RunStep.wordStep {l l' : List ℕ} (h : RunStep l l') :
    WordStep (decode l) (decode l') := by
  cases h with
  | @left a b m hm hb =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa [List.replicate_succ', List.append_assoc] using
      WordStep.left (decode a ++ List.replicate k false) (decode b)
  | @right a b m hm ha =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨a, x, rfl⟩ := (List.eq_nil_or_concat' a).resolve_left ha
    simpa [List.replicate_succ, List.append_assoc] using
      WordStep.right (decode a ++ List.replicate x false)
        (List.replicate k false ++ true :: decode b)

/-- The flips conserve the pattern of net charges. -/
theorem pattern_eq_of_wordStep {l l' : List ℕ} (h : WordStep (decode l) (decode l')) :
    pattern l = pattern l' := by
  generalize hw : decode l = w at h
  generalize hw' : decode l' = w' at h
  cases h with
  | left u v =>
    obtain ⟨b, rfl⟩ := exists_decode_eq_of_append
      (u := u ++ [false, false, false, false, true]) (v := v) (by simpa using hw)
    obtain ⟨a, j, rfl⟩ := exists_decode_append u
    obtain rfl : l = a ++ (j + 4) :: b := decode_injective (by
      rw [hw]; simp [List.replicate_succ', List.append_assoc])
    obtain rfl : l' = a ++ (j + 2) :: 1 :: b := decode_injective (by
      rw [hw']; simp [List.replicate_succ', List.append_assoc])
    simp [pattern_cons (show 2 ≤ j + 4 by omega), pattern_cons (show 2 ≤ j + 2 by omega),
      show (j + 4) % 2 = j % 2 by omega]
  | right u v =>
    obtain ⟨a, ha⟩ := exists_decode_eq u
    obtain ⟨b, rfl⟩ := exists_decode_eq_of_append
      (u := u ++ [true, false, false, false, false]) (v := v) (by simpa using hw)
    cases b with
    | nil =>
      obtain ⟨x, hx⟩ := exists_decode_eq_of_append
        (u := u ++ [true, false, false, false]) (v := [false]) (by simpa using hw)
      have : ∃ y ∈ decode x, y = true := by
        cases x with
        | nil => simp at hx
        | cons m x => simp
      simp [hx] at this
    | cons i b =>
      obtain rfl : l = a ++ (i + 4) :: b := decode_injective (by
        rw [hw, decode_append, ha]; simp [List.replicate_succ])
      obtain rfl : l' = a ++ 1 :: (i + 2) :: b := decode_injective (by
        rw [hw', decode_append, ha]; simp [List.replicate_succ])
      simp [pattern_cons (show 2 ≤ i + 4 by omega), pattern_cons (show 2 ≤ i + 2 by omega),
        show (i + 4) % 2 = i % 2 by omega]

/-- The words without neighbouring excited atoms are those where no run after the first is empty. -/
theorem isChain_decode_iff (m : ℕ) (l : List ℕ) :
    (decode (m :: l)).IsChain (fun x y ↦ ¬(x = true ∧ y = true)) ↔ ∀ x ∈ l, 1 ≤ x := by
  have h0 (m : ℕ) (u : List Bool) :
      (List.replicate m false ++ u).IsChain (fun x y ↦ ¬(x = true ∧ y = true)) ↔
        u.IsChain (fun x y ↦ ¬(x = true ∧ y = true)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, ← ih]
      cases h : List.replicate m false ++ u <;> simp
  rw [decode_cons, h0]
  induction l with
  | nil => simp
  | cons c l ih =>
    cases c with
    | zero => simp
    | succ c =>
      rw [decode_cons, List.replicate_succ, List.cons_append, List.isChain_cons_cons,
        ← List.cons_append, ← List.replicate_succ, h0]
      constructor
      · rintro ⟨-, h⟩ x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ih.1 h x hx
      · exact fun h ↦ ⟨by simp, ih.2 fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

theorem isChain_word_iff (s : Fin N → Bool) :
    (word s).IsChain (fun x y ↦ ¬(x = true ∧ y = true)) ↔ IsBlockaded s := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h i j hij
    have h1 := h (i + 2) (by rw [length_word]; omega)
    have e (k : ℕ) (hk : k < N + 4) : (word s)[k]'(by rw [length_word]; omega) = padded s k := by
      have := getElem?_word s hk
      exact (List.getElem?_eq_some_iff.1 this).2
    rw [e _ (by omega), e _ (by omega), show (i : ℕ) + 2 + 1 = j + 2 by omega, padded_add_two,
      padded_add_two] at h1
    exact h1
  · intro h k hk
    rw [length_word] at hk
    have e (k : ℕ) (hk : k < N + 4) : (word s)[k]'(by rw [length_word]; omega) = padded s k := by
      have := getElem?_word s hk
      exact (List.getElem?_eq_some_iff.1 this).2
    rw [e k (by omega)]
    rintro ⟨h1, h2⟩
    have hk1 : 2 ≤ k ∧ k - 2 < N := by
      by_contra hc
      simp [padded, hc] at h1
    rw [e (k + 1) (by omega)] at h2
    have hk2 : 2 ≤ k + 1 ∧ k + 1 - 2 < N := by
      unfold padded at h2
      by_contra hc
      simp only [hc, dite_false, Bool.false_eq_true] at h2
    simp only [padded, hk1, hk2, and_self, dite_true] at h1 h2
    exact h ⟨k - 2, hk1.2⟩ ⟨k + 1 - 2, hk2.2⟩ (by simp; omega) ⟨h1, h2⟩

theorem isRunList_of_decode_eq_word {s : Fin N → Bool} (hs : IsBlockaded s) {l : List ℕ}
    (h : decode l = word s) : IsRunList l := by
  cases l with
  | nil => simp [word] at h
  | cons m l =>
    have hm : 2 ≤ m := by
      match m with
      | 0 => simp [word] at h
      | 1 => simp [word, List.replicate_succ] at h
      | m + 2 => omega
    refine ⟨?_, by simpa using hm, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact (isChain_decode_iff m l).1 (by rw [h]; exact (isChain_word_iff s).2 hs) x hx
    · intro x hx
      obtain ⟨a, ha⟩ : ∃ a, m :: l = a ++ [x] :=
        ⟨_, (List.dropLast_append_getLast? x hx).symm⟩
      rw [ha] at h
      have h' : decode a ++ List.replicate x false ++ [true] =
          (false :: false :: List.ofFn s) ++ [false, false] ++ [true] := by
        simpa [word] using h
      have h2 := (List.append_inj' h' rfl).1
      have hr := congrArg List.reverse h2
      simp only [List.reverse_append, List.reverse_replicate] at hr
      by_contra hx2
      have hx3 : a = [] ∨ ∃ b y, a = b ++ [y] := List.eq_nil_or_concat' a
      rcases hx3 with rfl | ⟨b, y, rfl⟩
      · have := congrArg List.length hr
        simp at this
        omega
      · have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl <;> simp at hr

/-- Every configuration is given by a list of runs. -/
theorem exists_runs (c : Config N) : ∃ l, decode l = word c.val ∧ IsRunList l := by
  obtain ⟨l, hl⟩ := exists_decode_eq (false :: false :: (List.ofFn c.val ++ [false, false]))
  have h : decode l = word c.val := by rw [hl]; simp [word]
  exact ⟨l, h, isRunList_of_decode_eq_word c.property h⟩

/-- The lengths of the runs of atoms in the ground state, in the padded chain. -/
noncomputable def runs (c : Config N) : List ℕ := (exists_runs c).choose

theorem decode_runs (c : Config N) : decode (runs c) = word c.val := (exists_runs c).choose_spec.1

theorem isRunList_runs (c : Config N) : IsRunList (runs c) := (exists_runs c).choose_spec.2

theorem runLength_runs (c : Config N) : runLength (runs c) = N + 5 := by
  rw [← length_decode, decode_runs, length_word]

theorem runs_injective : Function.Injective (runs (N := N)) := by
  intro c c' h
  apply Subtype.ext
  apply word_injective
  rw [← decode_runs, ← decode_runs, h]

/-- Every list of runs of the right length comes from a configuration. -/
theorem exists_config {l : List ℕ} (hl : IsRunList l) (hN : runLength l = N + 5) :
    ∃ c : Config N, runs c = l := by
  have hne : l ≠ [] := by rintro rfl; simp at hN
  have h : ∃ s : Fin N → Bool, word s = decode l := by
    obtain ⟨a, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hne
    have hx : 2 ≤ x := hl.two_le_last x (by simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    have e : decode (a ++ [k + 2]) =
        (decode a ++ List.replicate k false) ++ [false, false, true] := by
      simp [List.replicate_succ', List.append_assoc]
    have hlen := length_decode (a ++ [k + 2])
    rw [hN, e] at hlen
    have hhead : ∀ m ∈ (a ++ [k + 2]).head?, 2 ≤ m := hl.two_le_head
    have h2 : ∃ v, decode a ++ List.replicate k false = false :: false :: v := by
      cases a with
      | nil =>
        have hk : k = N + 2 := by simpa using hlen
        exact ⟨List.replicate N false, by simp [hk, List.replicate_succ]⟩
      | cons m a =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hhead m (by simp))
        exact ⟨_, by simp [List.replicate_succ]; rfl⟩
    obtain ⟨v, hv⟩ := h2
    rw [hv] at hlen e
    obtain rfl : v.length = N := by simpa using hlen
    exact ⟨v.get, by rw [e]; simp [word]⟩
  obtain ⟨s, hs⟩ := h
  have hb : IsBlockaded s := by
    rw [← isChain_word_iff, hs]
    obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact (isChain_decode_iff m l).2 fun x hx ↦ hl.one_le x (List.mem_cons_of_mem _ hx)
  exact ⟨⟨s, hb⟩, decode_injective (by rw [decode_runs, hs])⟩

theorem adj_of_runStep {c c' : Config N} (h : RunStep (runs c) (runs c')) :
    (fragmentGraph N).Adj c c' := by
  rw [adj_iff_wordStep, ← decode_runs, ← decode_runs]
  exact .inl h.wordStep

theorem reachable_of_eqvGen {l l' : List ℕ} (h : Relation.EqvGen RunStep l l') :
    (IsRunList l ↔ IsRunList l') ∧
      ∀ c c' : Config N, runs c = l → runs c' = l' → (fragmentGraph N).Reachable c c' := by
  induction h with
  | rel _ _ h => exact ⟨h.isRunList_iff, by rintro c c' rfl rfl; exact (adj_of_runStep h).reachable⟩
  | refl _ => exact ⟨Iff.rfl, by rintro c c' rfl h; rw [runs_injective h]⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun c c' h h' ↦ (ih.2 c' c h' h).symm⟩
  | trans x y z hxy _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, ?_⟩
    rintro c c' rfl rfl
    obtain ⟨d, rfl⟩ := exists_config (N := N) (ih.1.1 (isRunList_runs c))
      (by rw [← runLength_eq_of_eqvGen hxy, runLength_runs])
    exact (ih.2 c d rfl rfl).trans (ih'.2 d c' rfl rfl)

/-- Two configurations lie in the same fragment if and only if their clusters have the same net
charges in the same order. -/
theorem reachable_iff (c c' : Config N) :
    (fragmentGraph N).Reachable c c' ↔ pattern (runs c) = pattern (runs c') := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih =>
      rw [adj_iff_wordStep, ← decode_runs, ← decode_runs] at h
      rw [← ih]
      exact h.elim pattern_eq_of_wordStep fun h ↦ (pattern_eq_of_wordStep h).symm
  · intro h
    exact (reachable_of_eqvGen (eqvGen_of_pattern_eq (isRunList_runs c) (isRunList_runs c')
      (by rw [runLength_runs, runLength_runs]) h)).2 c c' rfl rfl

end LGT.RydbergChain
