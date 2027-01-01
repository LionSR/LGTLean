/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Girth
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import Mathlib.Algebra.BigOperators.Fin

/-!
# Four links without a loose end form a plaquette

On the hypercubic torus of period `L ≥ 5`, in every dimension, a set of four links in which no
vertex is the end of exactly one link is the set of the links of a plaquette
(`LGT.exists_links_eq_of_isLeafless`). For `L = 4` this is false: a line around the torus has four
links.

*Proof.* The set contains a cycle, which has at least four links, so it is a cycle of length four.
The four steps are unit vectors with a sign, and they add up to zero modulo `L`, so also as
integers. Hence the first step is cancelled by one of the others. This is neither the next one nor
the last one, since no link is used twice.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-- A step in the direction `μ`, forward or backward. -/
private def unitStep (L : ℕ) {d : ℕ} (s : Bool) (μ : Fin d) : Fin d → ZMod L :=
  if s then Pi.single μ 1 else -Pi.single μ 1

/-- The link of a step from `v`. -/
private def stepLink (v : Fin d → ZMod L) (s : Bool) (μ : Fin d) : (Fin d → ZMod L) × Fin d :=
  (if s then v else v + unitStep L s μ, μ)

private theorem unitStep_not (s : Bool) (μ : Fin d) : unitStep L (!s) μ = -unitStep L s μ := by
  cases s <;> simp [unitStep]

/-- A step back uses the same link. -/
private theorem stepLink_back (v : Fin d → ZMod L) (s : Bool) (μ : Fin d) :
    stepLink (v + unitStep L s μ) (!s) μ = stepLink v s μ := by
  cases s <;> simp [stepLink, unitStep]

/-- Of four unit vectors with sum zero modulo `L ≥ 5` one is the opposite of the first. -/
private theorem exists_opposite (hL : 5 ≤ L) {s : Fin 4 → Bool} {μ : Fin 4 → Fin d}
    (h : ∑ i, unitStep L (s i) (μ i) = 0) : ∃ i, i ≠ 0 ∧ μ i = μ 0 ∧ s i = !s 0 := by
  have hnat : ∀ n : ℕ, 0 < n → n < 5 → (n : ZMod L) ≠ 0 := fun n h0 h5 h ↦ by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n L).1 h)
    omega
  have h1 : (1 : ZMod L) ≠ 0 := by simpa using hnat 1 (by omega) (by omega)
  have h2 : (1 : ZMod L) + 1 ≠ 0 := by
    have := hnat 2 (by omega) (by omega)
    norm_num at this ⊢
    exact this
  have h3 : (1 : ZMod L) + 1 + 1 ≠ 0 := by
    have := hnat 3 (by omega) (by omega)
    norm_num at this ⊢
    exact this
  have h4 : (1 : ZMod L) + 1 + 1 + 1 ≠ 0 := by
    have := hnat 4 (by omega) (by omega)
    norm_num at this ⊢
    exact this
  by_contra! hno
  have hval : ∀ i, unitStep L (s i) (μ i) (μ 0) =
      if μ i = μ 0 then (if s 0 then 1 else -1) else 0 := fun i ↦ by
    by_cases hi : μ i = μ 0
    · have hs : s i = s 0 := by
        by_cases h0 : i = 0
        · rw [h0]
        · have := hno i h0 hi
          cases h5 : s i <;> cases h6 : s 0 <;> simp_all
      rw [ite_eq_left hi, hs, hi]
      cases s 0 <;> simp [unitStep]
    · rw [ite_eq_right hi]
      cases s i <;> simp [unitStep, Ne.symm hi]
  have h5 := congrFun h (μ 0)
  rw [Finset.sum_apply, Fin.sum_univ_four] at h5
  simp only [hval, Pi.zero_apply, ite_true] at h5
  have hneg : ∀ x : ZMod L, x ≠ 0 → -x ≠ 0 := fun x hx ↦ neg_ne_zero.2 hx
  cases h0 : s 0 <;> simp only [h0, Bool.false_eq_true, ite_true, ite_false] at h5 <;>
    split_ifs at h5 <;> try simp only [add_zero] at h5
  · exact h4 (by linear_combination -h5)
  · exact h3 (by linear_combination -h5)
  · exact h3 (by linear_combination -h5)
  · exact h2 (by linear_combination -h5)
  · exact h3 (by linear_combination -h5)
  · exact h2 (by linear_combination -h5)
  · exact h2 (by linear_combination -h5)
  · exact h1 (by linear_combination -h5)
  · exact h4 h5
  · exact h3 h5
  · exact h3 h5
  · exact h2 h5
  · exact h3 h5
  · exact h2 h5
  · exact h2 h5
  · exact h1 h5

/-- The first step of a path. -/
private theorem exists_first_step {x y : Fin d → ZMod L} (p : (hypercubicTorus L d).Path x y)
    (hp : 0 < p.length) : ∃ (s : Bool) (μ : Fin d)
      (q : (hypercubicTorus L d).Path (x + unitStep L s μ) y),
      p.links = insert (stepLink x s μ) q.links ∧ p.length = q.length + 1 := by
  cases p with
  | nil => exact absurd hp (lt_irrefl _)
  | forward e q =>
    refine ⟨true, e.2, q.cast (by simp [unitStep]) rfl, ?_, ?_⟩
    · change insert e q.links = insert _ (Lattice.Path.cast _ _ q).links
      rw [Lattice.Path.links_cast]
      simp [stepLink]
    · simp [Lattice.Path.length]
  | backward e q =>
    refine ⟨false, e.2, q.cast (by simp [unitStep]) rfl, ?_, ?_⟩
    · change insert e q.links = insert _ (Lattice.Path.cast _ _ q).links
      rw [Lattice.Path.links_cast]
      simp [stepLink, unitStep]
    · simp [Lattice.Path.length]

/-- The links of a plaquette from its first corner and two steps. -/
private theorem exists_plaquette_of_steps (v : Fin d → ZMod L) (s t : Bool) (μ ν : Fin d) :
    ∃ x, ({stepLink v s μ, stepLink (v + unitStep L s μ) t ν,
      stepLink (v + unitStep L t ν) s μ, stepLink v t ν} :
        Finset ((Fin d → ZMod L) × Fin d)) = (hypercubicPlaquette x μ ν).links := by
  refine ⟨v + (if s then 0 else unitStep L s μ) + if t then 0 else unitStep L t ν, ?_⟩
  rw [links_hypercubicPlaquette]
  simp only [stepLink, unitStep]
  generalize (Pi.single μ 1 : Fin d → ZMod L) = a
  generalize (Pi.single ν 1 : Fin d → ZMod L) = b
  have h1 : v + -b + -a = v + -a + -b := add_right_comm _ _ _
  have h2 : v + -a + -b + a = v + -b := by abel
  have h3 : v + b + -a = v + -a + b := add_right_comm _ _ _
  have h4 : v + a + -b = v + -b + a := add_right_comm _ _ _
  cases s <;> cases t <;> ext e <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, add_zero, Finset.mem_insert,
      Finset.mem_singleton, neg_add_cancel_right, h1, h2, h3, h4] <;> tauto

/-- **Four links without a loose end form a plaquette** on the hypercubic torus of period
`L ≥ 5`. -/
theorem exists_links_eq_of_isLeafless (hL : 5 ≤ L) {S : Finset ((Fin d → ZMod L) × Fin d)}
    (hS : (hypercubicTorus L d).IsLeafless (· ∈ S)) (hcard : S.card = 4) :
    ∃ p, S = (hypercubicSquares L d p).2.links := by
  obtain ⟨x, p, h0, hp, hpS⟩ := hS.exists_closed_path (Finset.card_pos.1 (by omega))
  have h4 : 4 ≤ p.links.card :=
    (isTriangleFree_hypercubicTorus (by omega)).four_le_card (p.isLeafless_links hp)
      (Finset.card_pos.1 (by omega))
  have hSp : S = p.links := (Finset.eq_of_subset_of_card_le hpS (by omega)).symm
  have hl : p.length = 4 := by rw [← hp, ← hSp, hcard]
  obtain ⟨s₀, μ₀, p₁, hp₁, hl₁⟩ := exists_first_step p (by omega)
  obtain ⟨s₁, μ₁, p₂, hp₂, hl₂⟩ := exists_first_step p₁ (by omega)
  obtain ⟨s₂, μ₂, p₃, hp₃, hl₃⟩ := exists_first_step p₂ (by omega)
  obtain ⟨s₃, μ₃, p₄, hp₄, hl₄⟩ := exists_first_step p₃ (by omega)
  have hl0 : p₄.length = 0 := by omega
  have hend : x + unitStep L s₀ μ₀ + unitStep L s₁ μ₁ + unitStep L s₂ μ₂ + unitStep L s₃ μ₃ = x ∧
      p₄.links = ∅ := by
    generalize x + unitStep L s₀ μ₀ + unitStep L s₁ μ₁ + unitStep L s₂ μ₂ + unitStep L s₃ μ₃ = y
      at p₄ hl0
    cases p₄ with
    | nil => exact ⟨rfl, rfl⟩
    | forward e q => simp [Lattice.Path.length] at hl0
    | backward e q => simp [Lattice.Path.length] at hl0
  obtain ⟨hend, hlinks⟩ := hend
  rw [hlinks] at hp₄
  rw [hp₄] at hp₃
  rw [hp₃] at hp₂
  rw [hp₂] at hp₁
  set v₁ := x + unitStep L s₀ μ₀ with hv₁
  set v₂ := v₁ + unitStep L s₁ μ₁ with hv₂
  set v₃ := v₂ + unitStep L s₂ μ₂ with hv₃
  have hSe : S = {stepLink x s₀ μ₀, stepLink v₁ s₁ μ₁, stepLink v₂ s₂ μ₂, stepLink v₃ s₃ μ₃} := by
    rw [hSp, hp₁]; rfl
  -- the links are different
  have hne : ∀ a b c e : (Fin d → ZMod L) × Fin d, ({a, b, c, e} : Finset _).card = 4 →
      a ≠ b ∧ b ≠ c ∧ e ≠ a := fun a b c e h ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · have := (Finset.card_insert_le a {c, e}).trans
        (Nat.succ_le_succ (Finset.card_le_two (a := c) (b := e)))
      simp only [Finset.insert_idem] at h
      omega
    · have := Finset.card_le_three (a := a) (b := b) (c := e)
      simp only [Finset.insert_idem] at h
      omega
    · have := Finset.card_le_three (a := e) (b := b) (c := c)
      have h1 : ({e, b, c, e} : Finset ((Fin d → ZMod L) × Fin d)) = {e, b, c} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [h1] at h
      omega
  obtain ⟨h01, h12, h30⟩ := hne _ _ _ _ (hSe ▸ hcard)
  have hsum : unitStep L s₀ μ₀ + unitStep L s₁ μ₁ + unitStep L s₂ μ₂ + unitStep L s₃ μ₃ = 0 := by
    have h1 : x + (unitStep L s₀ μ₀ + unitStep L s₁ μ₁ + unitStep L s₂ μ₂ + unitStep L s₃ μ₃) =
        x + 0 := by
      rw [add_zero]
      conv_rhs => rw [← hend]
      simp only [hv₃, hv₂, hv₁, add_assoc]
    exact add_left_cancel h1
  obtain ⟨i, hi, hμ, hs⟩ := exists_opposite hL (s := ![s₀, s₁, s₂, s₃]) (μ := ![μ₀, μ₁, μ₂, μ₃])
    (by rw [Fin.sum_univ_four]; exact hsum)
  have h13 : μ₂ = μ₀ ∧ s₂ = !s₀ := by
    fin_cases i
    · exact absurd rfl hi
    · refine absurd ?_ h01
      change μ₁ = μ₀ at hμ
      change s₁ = !s₀ at hs
      rw [hμ, hs, hv₁, stepLink_back]
    · exact ⟨hμ, hs⟩
    · refine absurd ?_ h30
      change μ₃ = μ₀ at hμ
      change s₃ = !s₀ at hs
      have h1 : v₃ = v₁ := by
        rw [hv₁, ← hend, hμ, hs, unitStep_not, neg_add_cancel_right]
      rw [hμ, hs, h1, hv₁, stepLink_back]
  obtain ⟨rfl, rfl⟩ := h13
  rw [unitStep_not] at hsum hv₃
  have h1 : unitStep L s₃ μ₃ = -unitStep L s₁ μ₁ := by linear_combination hsum
  have hμ₃ : μ₃ = μ₁ ∧ s₃ = !s₁ := by
    have : Fact (1 < L) := ⟨by omega⟩
    have h2 : (1 : ZMod L) ≠ 0 := one_ne_zero
    have h3 : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
      have h4 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h4)
      omega
    have h4 : μ₃ = μ₁ := by
      by_contra hne
      have h5 := congrFun h1 μ₃
      cases s₃ <;> cases s₁ <;> simp [unitStep, hne] at h5
    refine ⟨h4, ?_⟩
    subst h4
    have h5 := congrFun h1 μ₃
    cases s₃ <;> cases s₁ <;> simp [unitStep] at h5 ⊢
    · exact h3 (by linear_combination -h5)
    · exact h3 (by linear_combination h5)
  obtain ⟨rfl, rfl⟩ := hμ₃
  -- the two directions are different
  have hμν : μ₂ ≠ μ₃ := by
    rintro rfl
    by_cases h2 : s₁ = s₀
    · subst h2
      exact h12 (by rw [hv₂, stepLink_back])
    · have h3 : s₁ = !s₀ := 
        (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ h2
      subst h3
      exact h01 (by rw [hv₁, stepLink_back])
  have h5 : stepLink v₂ (!s₀) μ₂ = stepLink (x + unitStep L s₁ μ₃) s₀ μ₂ := by
    rw [← stepLink_back (x + unitStep L s₁ μ₃), hv₂, hv₁, add_right_comm]
  have h6 : stepLink v₃ (!s₁) μ₃ = stepLink x s₁ μ₃ := by
    rw [← stepLink_back x]
    congr 1
    rw [hv₃, hv₂, hv₁]
    abel
  obtain ⟨y, hy⟩ := exists_plaquette_of_steps x s₀ s₁ μ₂ μ₃
  rw [h5, h6, hy] at hSe
  rcases lt_or_gt_of_ne hμν with h | h
  · exact ⟨(y, ⟨(μ₂, μ₃), h⟩), hSe⟩
  · refine ⟨(y, ⟨(μ₃, μ₂), h⟩), hSe.trans ?_⟩
    change _ = (hypercubicPlaquette y μ₃ μ₂).links
    rw [links_hypercubicPlaquette, links_hypercubicPlaquette]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

end LGT
