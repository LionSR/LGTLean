/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Runs of atoms in the ground state, and the pattern of net charges

A configuration of a chain of atoms, closed by an excited atom, is a word that ends in an excited
atom, so it is given by the lengths of the runs of atoms in the ground state before each excited
atom (`decode`). In the lattice gauge theory of arXiv:2505.18143, `main.tex`, a run of at least two
atoms is a cluster of charges, with a net charge if the run is even, and a run of one atom belongs
to the vacuum between two clusters.

A flip of the constrained Hamiltonian splits a run `m + 2` with `m ≥ 2` into `m, 1` or `1, m`, or it
undoes such a splitting (`RunStep`). The splitting `m, 1` needs an excited atom to the right and `1, m`
one to the left. So the parities of the runs of at least two atoms are conserved
(`RunStep.pattern_eq`), and this is the only conserved quantity: every list of runs is connected to
the one where all other runs are as short as possible and the first run takes the rest
(`exists_eqvGen_runStep`).
-/

namespace LGT.RydbergChain

/-- The word with the given runs of atoms in the ground state, each followed by an excited atom. -/
def decode (l : List ℕ) : List Bool := l.flatMap fun m ↦ List.replicate m false ++ [true]

@[simp] theorem decode_nil : decode [] = [] := rfl

@[simp] theorem decode_cons (m : ℕ) (l : List ℕ) :
    decode (m :: l) = List.replicate m false ++ true :: decode l := by
  simp [decode]

@[simp] theorem decode_append (l l' : List ℕ) : decode (l ++ l') = decode l ++ decode l' := by
  simp [decode]

/-- The number of atoms of the word. -/
def runLength (l : List ℕ) : ℕ := (l.map (· + 1)).sum

@[simp] theorem runLength_nil : runLength [] = 0 := rfl

@[simp] theorem runLength_cons (m : ℕ) (l : List ℕ) :
    runLength (m :: l) = m + 1 + runLength l := by simp [runLength]

@[simp] theorem runLength_append (l l' : List ℕ) :
    runLength (l ++ l') = runLength l + runLength l' := by simp [runLength]

theorem length_decode (l : List ℕ) : (decode l).length = runLength l := by
  induction l with
  | nil => rfl
  | cons m l ih => simp [ih]; ring

theorem replicate_append_cons_inj {m m' : ℕ} {u u' : List Bool}
    (h : List.replicate m false ++ true :: u = List.replicate m' false ++ true :: u') :
    m = m' ∧ u = u' := by
  induction m generalizing m' with
  | zero => cases m' <;> simp_all [List.replicate_succ]
  | succ m ih =>
    cases m' with
    | zero => simp [List.replicate_succ] at h
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg _ (ih h).1, (ih h).2⟩

theorem decode_injective : Function.Injective decode := by
  intro l
  induction l with
  | nil => intro l' h; cases l' <;> simp_all
  | cons m l ih =>
    intro l' h
    cases l' with
    | nil => simp at h
    | cons m' l' =>
      rw [decode_cons, decode_cons] at h
      obtain ⟨rfl, h'⟩ := replicate_append_cons_inj h
      rw [ih h']

/-- Every word consists of runs and a rest of atoms in the ground state. -/
theorem exists_decode_append (w : List Bool) :
    ∃ l j, w = decode l ++ List.replicate j false := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl⟩
  | append_singleton w b ih =>
    obtain ⟨l, j, rfl⟩ := ih
    cases b with
    | false => exact ⟨l, j + 1, by simp [List.replicate_succ']⟩
    | true => exact ⟨l ++ [j], 0, by simp⟩

/-- Every word that ends in an excited atom is given by its runs. -/
theorem exists_decode_eq (w : List Bool) : ∃ l, decode l = w ++ [true] := by
  obtain ⟨l, j, rfl⟩ := exists_decode_append w
  exact ⟨l ++ [j], by simp⟩

/-- The end of a word given by runs is given by runs. -/
theorem exists_decode_eq_of_append {u v : List Bool} {l : List ℕ} (h : decode l = u ++ v) :
    ∃ l', decode l' = v := by
  rcases List.eq_nil_or_concat' v with rfl | ⟨v, b, rfl⟩
  · exact ⟨[], rfl⟩
  · rcases List.eq_nil_or_concat' l with rfl | ⟨l, m, rfl⟩
    · simp at h
    · have h' : (decode l ++ List.replicate m false) ++ [true] = (u ++ v) ++ [b] := by
        simpa using h
      obtain rfl : true = b := by simpa using (List.append_inj' h' rfl).2
      exact exists_decode_eq v

/-- The conditions on the runs of a configuration without neighbouring excited atoms, with two
further atoms in the ground state at each end: no run is empty, and the first and the last one have
at least two atoms. -/
structure IsRunList (l : List ℕ) : Prop where
  one_le : ∀ m ∈ l, 1 ≤ m
  two_le_head : ∀ m ∈ l.head?, 2 ≤ m
  two_le_last : ∀ m ∈ l.getLast?, 2 ≤ m

/-- A flip of an atom to the excited state, in terms of the runs. -/
inductive RunStep : List ℕ → List ℕ → Prop
  | left (a : List ℕ) {b : List ℕ} {m : ℕ} (hm : 2 ≤ m) (hb : b ≠ []) :
    RunStep (a ++ (m + 2) :: b) (a ++ m :: 1 :: b)
  | right {a : List ℕ} (b : List ℕ) {m : ℕ} (hm : 2 ≤ m) (ha : a ≠ []) :
    RunStep (a ++ (m + 2) :: b) (a ++ 1 :: m :: b)

theorem RunStep.cons {l l' : List ℕ} (h : RunStep l l') (x : ℕ) :
    RunStep (x :: l) (x :: l') := by
  cases h with
  | left a hm hb => exact RunStep.left (x :: a) hm hb
  | right b hm ha => exact RunStep.right (a := x :: _) b hm (by simp)

theorem RunStep.runLength_eq {l l' : List ℕ} (h : RunStep l l') : runLength l' = runLength l := by
  cases h <;> simp <;> ring

theorem RunStep.isRunList_iff {l l' : List ℕ} (h : RunStep l l') :
    IsRunList l ↔ IsRunList l' := by
  cases h with
  | @left a b m hm hb =>
    obtain ⟨b, x, rfl⟩ := (List.eq_nil_or_concat' b).resolve_left hb
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩
    all_goals first
      | (simp only [List.mem_append, List.mem_cons] at h1 ⊢; grind)
      | (cases a <;> simp_all)
  | @right a b m hm ha =>
    obtain ⟨y, a, rfl⟩ := List.exists_cons_of_ne_nil ha
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩
    all_goals simp only [List.mem_append, List.mem_cons] at h1 ⊢; grind

/-- The pattern of net charges: for each run of at least two atoms, from left to right, whether it
is even, that is, whether the cluster has a net charge. -/
def pattern (l : List ℕ) : List Bool := (l.filter (2 ≤ ·)).map (· % 2 == 0)

@[simp] theorem pattern_nil : pattern [] = [] := rfl

@[simp] theorem pattern_append (l l' : List ℕ) : pattern (l ++ l') = pattern l ++ pattern l' := by
  simp [pattern]

@[simp] theorem pattern_one_cons (l : List ℕ) : pattern (1 :: l) = pattern l := by
  simp [pattern]

theorem pattern_cons {m : ℕ} (hm : 2 ≤ m) (l : List ℕ) :
    pattern (m :: l) = (m % 2 == 0) :: pattern l := by simp [pattern, hm]

/-- The flips conserve the pattern of net charges. -/
theorem RunStep.pattern_eq {l l' : List ℕ} (h : RunStep l l') : pattern l' = pattern l := by
  cases h with
  | left a hm hb => simp [pattern_cons hm, pattern_cons (Nat.le_add_right_of_le hm)]
  | right b hm ha => simp [pattern_cons hm, pattern_cons (Nat.le_add_right_of_le hm)]

/-- The shortest cluster with (`true`) or without (`false`) a net charge. -/
def minRun (c : Bool) : ℕ := if c then 2 else 3

theorem two_le_minRun (c : Bool) : 2 ≤ minRun c := by cases c <;> decide

theorem minRun_mod_two (c : Bool) : (minRun c % 2 == 0) = c := by cases c <;> rfl

theorem exists_eq_minRun_add {m : ℕ} (hm : 2 ≤ m) : ∃ i, m = minRun (m % 2 == 0) + 2 * i := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact ⟨(m - 2) / 2, by simp only [h, minRun]; simp; omega⟩
  · exact ⟨(m - 3) / 2, by simp only [h, minRun]; simp; omega⟩

open Relation

theorem eqvGen_cons {l l' : List ℕ} (h : EqvGen RunStep l l') (x : ℕ) :
    EqvGen RunStep (x :: l) (x :: l') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.cons x)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The atoms that a run has in excess can be moved to the run before it. -/
theorem eqvGen_move {m c : ℕ} (hm : 2 ≤ m) (hc : 2 ≤ c) (i : ℕ) (l : List ℕ) :
    EqvGen RunStep (m :: (c + 2 * i) :: l) ((m + 2 * i) :: c :: l) := by
  induction i generalizing m with
  | zero => exact .refl _
  | succ i ih =>
    have h1 : RunStep (m :: (c + 2 * i + 2) :: l) (m :: 1 :: (c + 2 * i) :: l) :=
      RunStep.right (a := [m]) l (by omega) (by simp)
    have h2 : RunStep ((m + 2) :: (c + 2 * i) :: l) (m :: 1 :: (c + 2 * i) :: l) :=
      RunStep.left [] hm (by simp)
    have h3 := ih (m := m + 2) (by omega)
    rw [show m + 2 + 2 * i = m + 2 * (i + 1) by ring] at h3
    exact .trans _ _ _ (.rel _ _ h1) (.trans _ _ _ (.symm _ _ (.rel _ _ h2)) h3)

/-- Every list of runs is connected to the list where the runs after the first one are the shortest
clusters with the same net charges. -/
theorem exists_eqvGen_runStep {m : ℕ} (hm : 2 ≤ m) (l : List ℕ) (h1 : ∀ x ∈ l, 1 ≤ x)
    (h2 : ∀ x ∈ l.getLast?, 2 ≤ x) :
    ∃ i, EqvGen RunStep (m :: l) ((m + 2 * i) :: (pattern l).map minRun) := by
  induction l generalizing m with
  | nil => exact ⟨0, .refl _⟩
  | cons c l ih =>
    have h1' : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx)
    rcases (h1 c (by simp)).eq_or_lt with rfl | hc
    · have hl : l ≠ [] := by rintro rfl; simp at h2
      have h2' : ∀ x ∈ l.getLast?, 2 ≤ x := by
        rwa [List.getLast?_cons_of_ne_nil hl] at h2
      obtain ⟨i, hi⟩ := ih (m := m + 2) (by omega) h1' h2'
      refine ⟨i + 1, .trans _ _ _ (.symm _ _ (.rel _ _ (RunStep.left [] hm hl))) ?_⟩
      rwa [pattern_one_cons, show m + 2 * (i + 1) = m + 2 + 2 * i by ring]
    · have h2' : ∀ x ∈ l.getLast?, 2 ≤ x := by
        rcases eq_or_ne l [] with rfl | hl
        · simp
        · rwa [List.getLast?_cons_of_ne_nil hl] at h2
      obtain ⟨i, hi⟩ := ih (m := c) hc h1' h2'
      obtain ⟨j, hj⟩ := exists_eq_minRun_add hc
      refine ⟨j + i, .trans _ _ _ (eqvGen_cons hi m) ?_⟩
      rw [pattern_cons hc, List.map_cons]
      have h3 := eqvGen_move hm (two_le_minRun (c % 2 == 0)) (j + i) ((pattern l).map minRun)
      rwa [show minRun (c % 2 == 0) + 2 * (j + i) = c + 2 * i by omega] at h3

theorem runLength_eq_of_eqvGen {l l' : List ℕ} (h : EqvGen RunStep l l') :
    runLength l = runLength l' := by
  induction h with
  | rel _ _ h => exact h.runLength_eq.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two lists of runs of the same length with the same pattern of net charges are connected. -/
theorem eqvGen_of_pattern_eq {l l' : List ℕ} (hl : IsRunList l) (hl' : IsRunList l')
    (hlen : runLength l = runLength l') (hp : pattern l = pattern l') :
    EqvGen RunStep l l' := by
  have key (l : List ℕ) (hl : IsRunList l) (h0 : l ≠ []) :
      ∃ c p k, pattern l = c :: p ∧
        EqvGen RunStep l ((minRun c + 2 * k) :: p.map minRun) := by
    obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    have hm : 2 ≤ m := hl.two_le_head m (by simp)
    obtain ⟨i, hi⟩ := exists_eqvGen_runStep hm l
      (fun x hx ↦ hl.one_le x (List.mem_cons_of_mem _ hx)) (by
        rcases eq_or_ne l [] with rfl | h
        · simp
        · have := hl.two_le_last; rwa [List.getLast?_cons_of_ne_nil h] at this)
    obtain ⟨j, hj⟩ := exists_eq_minRun_add hm
    refine ⟨_, _, j + i, pattern_cons hm l, ?_⟩
    rwa [show minRun (m % 2 == 0) + 2 * (j + i) = m + 2 * i by omega]
  rcases eq_or_ne l [] with rfl | h0
  · cases l' with
    | nil => exact .refl _
    | cons m l' => simp at hlen; omega
  · have h0' : l' ≠ [] := by
      rintro rfl
      obtain ⟨m, l, rfl⟩ := List.exists_cons_of_ne_nil h0
      simp at hlen
    obtain ⟨c, p, k, hc, h⟩ := key l hl h0
    obtain ⟨c', p', k', hc', h'⟩ := key l' hl' h0'
    obtain ⟨rfl, rfl⟩ : c = c' ∧ p = p' := by simpa [hc, hc'] using hp
    have e := runLength_eq_of_eqvGen h
    have e' := runLength_eq_of_eqvGen h'
    simp only [runLength_cons] at e e'
    obtain rfl : k = k' := by omega
    exact .trans _ _ _ h (.symm _ _ h')

end LGT.RydbergChain
