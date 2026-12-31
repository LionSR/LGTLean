/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CubicDimer.Defs
import LGTLean.Models.QuantumDimer.DimerLoop
import Mathlib.Data.Fintype.Pi

/-!
# The stacks of layers with winding zero form one fragment

In the sector of the cubic dimer model with maximal winding along `z`, arXiv:2508.03802v1,
`arXiv.tex`, lines 616-622, takes as a fragment the stacks in which every layer has the winding
zero. This file proves that they are one fragment, on an `a × b × c` lattice with `a` and `b` even:
from any such state the flips of plaquettes reach exactly the states of this kind
(`reflTransGen_isFlip_iff`).

For one layer this is the connectedness of the coverings of a torus by dimers with a given flux
(`exists_flips_layer`), which is known from arXiv:1601.06354v1 (Impellizieri, *Domino tilings of the
torus*), `flipconnectorus.tex`, Corollary `fluxconec`, line 620. It is used here in the form of
`LGT.QuantumDimer.DimerLoop.reflTransGen_move` with `M = 1`. The dimers are the links that point
towards the positive charges (`dimers`).

That this is the largest fragment is not proved.
-/

open Finset Relation LGT.QuantumDimer

namespace LGT.CubicDimer

/-! ### Flips preserve Gauss's law -/

section General

variable {V ι : Type*} [AddCommGroup V]

/-- A flip does not change the divergence. -/
theorem IsFlip.divergence_eq [Fintype ι] {u : ι → V} {e e' : Orientation V ι}
    (h : IsFlip u e e') (s : V) : divergence u e' s = divergence u e s := by
  classical
  obtain ⟨r, i, j, t, hij, h1, h2, h3, h4, h'⟩ := h
  have n1 : r + u j ≠ r := fun h ↦ by
    rw [h, h1] at h3
    cases t <;> simp at h3
  have n2 : r + u i ≠ r := fun h ↦ by
    rw [h, h4] at h2
    cases t <;> simp at h2
  have key (s : V) (k : ι) : intSign (e' s k) = intSign (e s k) - 2 * intSign t *
      ((if s = r ∧ k = i then 1 else 0) + (if s = r + u i ∧ k = j then 1 else 0) -
        (if s = r + u j ∧ k = i then 1 else 0) - if s = r ∧ k = j then 1 else 0) := by
    rw [h']
    simp only [plaquette, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    by_cases ki : k = i
    · subst ki
      by_cases s1 : s = r
      · subst s1
        simp [hij, h1, n1.symm]; ring
      · by_cases s2 : s = r + u j
        · subst s2
          simp [hij, h3, n1]; ring
        · simp [hij, s1, s2]
    · by_cases kj : k = j
      · subst kj
        by_cases s1 : s = r
        · subst s1
          simp [ki, h4, n2.symm]; ring
        · by_cases s2 : s = r + u i
          · subst s2
            simp [ki, h2, n2]; ring
          · simp [ki, s1, s2]
      · simp [ki, kj]
  have hs (p : V) (l : ι) : ∑ k, (if s = p ∧ k = l then (1 : ℤ) else 0) =
      if s = p then 1 else 0 := by simp [ite_and, sum_ite_eq']
  have hs' (p : V) (l : ι) : ∑ k, (if s - u k = p ∧ k = l then (1 : ℤ) else 0) =
      if s = p + u l then 1 else 0 := by
    rw [sum_eq_single l (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp [sub_eq_iff_eq_add]
  have e1 : divergence u e' s - divergence u e s = -2 * intSign t *
      ((∑ k, (if s = r ∧ k = i then (1 : ℤ) else 0)) +
        (∑ k, if s = r + u i ∧ k = j then (1 : ℤ) else 0) -
        (∑ k, if s = r + u j ∧ k = i then (1 : ℤ) else 0) -
        (∑ k, if s = r ∧ k = j then (1 : ℤ) else 0) -
        ((∑ k, (if s - u k = r ∧ k = i then (1 : ℤ) else 0)) +
        (∑ k, if s - u k = r + u i ∧ k = j then (1 : ℤ) else 0) -
        (∑ k, if s - u k = r + u j ∧ k = i then (1 : ℤ) else 0) -
        (∑ k, if s - u k = r ∧ k = j then (1 : ℤ) else 0))) := by
    simp only [divergence, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [key s k, key (s - u k) k]
    ring
  rw [← sub_eq_zero, e1]
  simp only [hs, hs']
  rw [add_right_comm r (u i) (u j)]
  ring

/-- Reversing all links exchanges the two senses of a flip. -/
theorem IsFlip.reverse {u : ι → V} {e e' : Orientation V ι} (h : IsFlip u e e') :
    IsFlip u (CubicDimer.reverse e) (CubicDimer.reverse e') := by
  classical
  obtain ⟨r, i, j, t, hij, h1, h2, h3, h4, h'⟩ := h
  refine ⟨r, i, j, !t, hij, ?_, ?_, ?_, ?_, fun s k ↦ ?_⟩ <;>
    simp only [CubicDimer.reverse, h1, h2, h3, h4, h']
  split_ifs <;> rfl

end General

/-! ### Orientations and dimers of a layer -/

variable {a b c : ℕ}

theorem parity_mul_parity [NeZero a] [NeZero b] (r : Site a b) :
    parity r.1 * parity r.2 = DimerLoop.sgn a b r.1 r.2 := by
  have h : (ZMod.cast r.1 : ZMod 2) + ZMod.cast r.2 = ((r.1.val + r.2.val : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, ZMod.natCast_val, ZMod.natCast_val]
  rw [parity, parity, ← pow_add, DimerLoop.sgn, checkerboard, h]
  rcases Nat.even_or_odd (r.1.val + r.2.val) with h1 | h1
  · rw [h1.neg_one_pow, ite_eq_left ((ZMod.natCast_eq_zero_iff_even).2 h1)]
  · rw [h1.neg_one_pow, ite_eq_right]
    rw [ZMod.natCast_eq_zero_iff_even]
    exact Nat.not_even_iff_odd.2 h1

/-- The directions of a layer in the two conventions. -/
def dir (t : Bool) : Fin 2 := if t then 0 else 1

/-- The dimers of an orientation: the links that point towards the positive charges. -/
def dimers (e : Orientation (Site a b) (Fin 2)) : DimerLoop.Link a b → ℤ :=
  fun l ↦ if intSign (e (l.1, l.2.1) (dir l.2.2)) = DimerLoop.sgn a b l.1 l.2.1 then 0 else 1

theorem sgn_eq_or (x : ZMod a) (y : ZMod b) :
    DimerLoop.sgn a b x y = 1 ∨ DimerLoop.sgn a b x y = -1 := by
  unfold DimerLoop.sgn
  split_ifs <;> simp

theorem two_mul_dimers (e : Orientation (Site a b) (Fin 2)) (x : ZMod a) (y : ZMod b) (t : Bool) :
    2 * dimers e (x, y, t) = 1 - DimerLoop.sgn a b x y * intSign (e (x, y) (dir t)) := by
  unfold dimers
  rcases sgn_eq_or x y with h | h <;> rw [h] <;> cases e (x, y) (dir t) <;> simp [intSign]

theorem dimers_injective : Function.Injective (dimers (a := a) (b := b)) := by
  intro e e' h
  ext ⟨x, y⟩ i
  obtain ⟨t, rfl⟩ : ∃ t, dir t = i := by fin_cases i; exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have h1 := two_mul_dimers e x y t
  rw [h, two_mul_dimers] at h1
  rcases sgn_eq_or x y with h2 | h2 <;> rw [h2] at h1 <;>
    cases h3 : e (x, y) (dir t) <;> cases h4 : e' (x, y) (dir t) <;> simp_all [intSign]

section Even

variable (ha : 2 ∣ a) (hb : 2 ∣ b) [NeZero a] [NeZero b]

include ha hb in
theorem isConfig_dimers_iff (e : Orientation (Site a b) (Fin 2)) :
    DimerLoop.IsConfig 1 (dimers e) ↔
      ∀ r, divergence (step a b) e r = 2 * (1 * (parity r.1 * parity r.2)) := by
  have key (x : ZMod a) (y : ZMod b) : 2 * (dimers e (x, y, true) + dimers e (x - 1, y, true) +
      dimers e (x, y, false) + dimers e (x, y - 1, false)) =
        4 - DimerLoop.sgn a b x y * divergence (step a b) e (x, y) := by
    have e1 : divergence (step a b) e (x, y) = intSign (e (x, y) 0) - intSign (e (x - 1, y) 0) +
        (intSign (e (x, y) 1) - intSign (e (x, y - 1) 1)) := by
      simp only [divergence, step, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.mk_sub_mk, sub_zero]
    have h1 := two_mul_dimers e x y true
    have h2 := two_mul_dimers e (x - 1) y true
    have h3 := two_mul_dimers e x y false
    have h4 := two_mul_dimers e x (y - 1) false
    rw [DimerLoop.sgn_sub_x ha] at h2
    rw [DimerLoop.sgn_sub_y hb] at h4
    simp only [dir, ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
    rw [e1]
    linear_combination h1 + h2 + h3 + h4
  constructor
  · rintro ⟨-, h⟩ ⟨x, y⟩
    rw [parity_mul_parity]
    have := key x y
    rw [h] at this
    rcases sgn_eq_or x y with h2 | h2 <;> simp only [h2] at this ⊢ <;> linarith
  · refine fun h ↦ ⟨fun l ↦ by unfold dimers; split_ifs <;> simp, fun x y ↦ ?_⟩
    have := key x y
    rw [h, parity_mul_parity] at this
    rcases sgn_eq_or x y with h2 | h2 <;> simp only [h2] at this <;> linarith

omit [NeZero a] [NeZero b] in
/-- Every covering by dimers comes from an orientation. -/
theorem exists_dimers_eq {m : DimerLoop.Link a b → ℤ} (h : DimerLoop.IsConfig 1 m) :
    ∃ e, dimers e = m := by
  have h1 (l) : m l = 0 ∨ m l = 1 := by
    obtain ⟨x, y, t⟩ := l
    have h2 := h.2 x y
    have p1 := h.1 (x, y, true)
    have p2 := h.1 (x - 1, y, true)
    have p3 := h.1 (x, y, false)
    have p4 := h.1 (x, y - 1, false)
    cases t <;> omega
  refine ⟨fun r i ↦ if m (r.1, r.2, i = 0) = 0 then DimerLoop.sgn a b r.1 r.2 = 1
    else DimerLoop.sgn a b r.1 r.2 = -1, ?_⟩
  ext ⟨x, y, t⟩
  have e1 : decide (dir t = 0) = t := by cases t <;> rfl
  unfold dimers
  simp only [e1]
  rcases h1 (x, y, t) with h2 | h2 <;> rcases sgn_eq_or x y with h3 | h3 <;>
    simp [h2, h3, intSign]

include ha hb in
/-- A move of the dimers is a flip of a plaquette. -/
theorem isFlip_of_isMove {e e' : Orientation (Site a b) (Fin 2)}
    (h : DimerLoop.IsMove 1 (dimers e) (dimers e')) : IsFlip (step a b) e e' := by
  classical
  obtain ⟨-, -, -, -, ⟨x, y⟩, t, ht, h⟩ := h
  have hx : (1 : ZMod a) ≠ 0 := by
    have : Fact (1 < a) := ⟨Nat.le_of_dvd (NeZero.pos a) ha⟩
    exact one_ne_zero
  have hy : (1 : ZMod b) ≠ 0 := by
    have : Fact (1 < b) := ⟨Nat.le_of_dvd (NeZero.pos b) hb⟩
    exact one_ne_zero
  have n01 : (1 : ZMod 2) ≠ 0 := by decide
  -- the change of the fluxes
  have k0 (x' : ZMod a) (y' : ZMod b) : intSign (e' (x', y') 0) = intSign (e (x', y') 0) -
      2 * t * ((if (x', y') = (x, y) then 1 else 0) - if (x', y') = (x, y + 1) then 1 else 0) := by
    have h1 := two_mul_dimers e x' y' true
    have h2 := two_mul_dimers e' x' y' true
    have h3 := h (x', y', true)
    have e1 : ((x', y' - 1) = (x, y)) ↔ ((x', y') = (x, y + 1)) := by
      simp [Prod.ext_iff, sub_eq_iff_eq_add]
    rcases DimerLoop.checkerboard_cases (x', y') with hp | hp <;>
      simp only [DimerLoop.sgn, DimerLoop.lowFace, DimerLoop.highFace, hp, e1, dir, ite_true, n01,
        ite_false] at h1 h2 h3 <;>
      linarith
  have k1 (x' : ZMod a) (y' : ZMod b) : intSign (e' (x', y') 1) = intSign (e (x', y') 1) +
      2 * t * ((if (x', y') = (x, y) then 1 else 0) - if (x', y') = (x + 1, y) then 1 else 0) := by
    have h1 := two_mul_dimers e x' y' false
    have h2 := two_mul_dimers e' x' y' false
    have h3 := h (x', y', false)
    have e1 : ((x' - 1, y') = (x, y)) ↔ ((x', y') = (x + 1, y)) := by
      simp [Prod.ext_iff, sub_eq_iff_eq_add]
    rcases DimerLoop.checkerboard_cases (x', y') with hp | hp <;>
      simp only [DimerLoop.sgn, DimerLoop.lowFace, DimerLoop.highFace, hp, e1, dir, ite_true, n01,
        ite_false, Bool.false_eq_true] at h1 h2 h3 <;>
      linarith
  obtain ⟨T, rfl⟩ : ∃ T, intSign T = t := by
    rcases ht with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  have up {p q : Bool} (h : intSign q = intSign p - 2 * intSign T) : p = T ∧ q = !p := by
    revert h; cases p <;> cases q <;> cases T <;> decide
  have down {p q : Bool} (h : intSign q = intSign p + 2 * intSign T) : p = !T ∧ q = !p := by
    revert h; cases p <;> cases q <;> cases T <;> decide
  have same {p q : Bool} (h : intSign q = intSign p) : q = p := by
    revert h; cases p <;> cases q <;> decide
  have a1 := up (by simpa [hy] using k0 x y)
  have a2 := down (by simpa [hy] using k0 x (y + 1))
  have a3 := down (by simpa [hx] using k1 x y)
  have a4 := up (by simpa [hx, sub_eq_add_neg] using k1 (x + 1) y)
  have s0 : (x, y) + step a b 0 = (x + 1, y) := by simp [step]
  have s1 : (x, y) + step a b 1 = (x, y + 1) := by simp [step]
  refine ⟨(x, y), 0, 1, T, by decide, a1.1, by rw [s0]; exact a4.1, by rw [s1]; exact a2.1, a3.1,
    ?_⟩
  rintro ⟨x', y'⟩ k
  rw [plaquette, s0, s1]
  fin_cases k
  · by_cases c1 : (x', y') = (x, y)
    · rw [c1, ite_eq_left (by simp)]; exact a1.2
    · by_cases c2 : (x', y') = (x, y + 1)
      · rw [c2, ite_eq_left (by simp)]; exact a2.2
      · rw [ite_eq_right (by
          rintro (h | h | h | h)
          all_goals first
            | exact c1 (congrArg Prod.fst h)
            | exact c2 (congrArg Prod.fst h)
            | exact absurd (congrArg (fun q ↦ q.2.val) h) (by simp))]
        exact same (by simpa [c1, c2] using k0 x' y')
  · by_cases c1 : (x', y') = (x, y)
    · rw [c1, ite_eq_left (by simp)]; exact a3.2
    · by_cases c2 : (x', y') = (x + 1, y)
      · rw [c2, ite_eq_left (by simp)]; exact a4.2
      · rw [ite_eq_right (by
          rintro (h | h | h | h)
          all_goals first
            | exact c1 (congrArg Prod.fst h)
            | exact c2 (congrArg Prod.fst h)
            | exact absurd (congrArg (fun q ↦ q.2.val) h) (by simp))]
        exact same (by simpa [c1, c2] using k1 x' y')

include ha hb in
/-- The flux through a line is that of the layer divided by the number of lines. -/
theorem fluxes_eq_zero {e : Orientation (Site a b) (Fin 2)}
    (he : ∀ r, divergence (step a b) e r = 2 * (1 * (parity r.1 * parity r.2)))
    (h : flux e = 0) : DimerLoop.fluxX (dimers e) = 0 ∧ DimerLoop.fluxY (dimers e) = 0 := by
  have hd (x : ZMod a) (y : ZMod b) : intSign (e (x, y) 0) - intSign (e (x - 1, y) 0) +
      (intSign (e (x, y) 1) - intSign (e (x, y - 1) 1)) = 2 * DimerLoop.sgn a b x y := by
    rw [← parity_mul_parity (x, y), ← one_mul (parity _ * parity _), ← he]
    simp only [divergence, step, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.mk_sub_mk, sub_zero]
  -- the flux through a line does not depend on the line
  have hX (y : ZMod b) : ∑ x, intSign (e (x, y) 1) = ∑ x, intSign (e (x, 0) 1) := by
    refine sub_eq_zero.1 (DimerLoop.eq_zero_of_periodic
      (g := fun y ↦ ∑ x, intSign (e (x, y) 1) - ∑ x, intSign (e (x, 0) 1)) (fun y ↦
          ?_) (sub_self _) y)
    have h1 := sum_congr (rfl : (univ : Finset (ZMod a)) = univ) fun x _ ↦ hd x y
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, DimerLoop.sum_sgn_x ha] at h1
    have h2 := (Equiv.subRight (1 : ZMod a)).sum_comp fun x ↦ intSign (e (x, y) 0)
    simp only [Equiv.subRight_apply] at h2
    linarith
  have hY (x : ZMod a) : ∑ y, intSign (e (x, y) 0) = ∑ y, intSign (e (0, y) 0) := by
    refine sub_eq_zero.1 (DimerLoop.eq_zero_of_periodic
      (g := fun x ↦ ∑ y, intSign (e (x, y) 0) - ∑ y, intSign (e (0, y) 0)) (fun x ↦
          ?_) (sub_self _) x)
    have h1 := sum_congr (rfl : (univ : Finset (ZMod b)) = univ) fun y _ ↦ hd x y
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, DimerLoop.sum_sgn_y hb] at h1
    have h2 := (Equiv.subRight (1 : ZMod b)).sum_comp fun y ↦ intSign (e (x, y) 1)
    simp only [Equiv.subRight_apply] at h2
    linarith
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [flux, Fintype.sum_prod_type] at h0
  rw [flux, Fintype.sum_prod_type_right] at h1
  simp only [hY, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero,
    Nat.cast_eq_zero, NeZero.ne a, false_or] at h0
  simp only [hX, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero,
    Nat.cast_eq_zero, NeZero.ne b, false_or] at h1
  have key (σ s m : ℤ) (hs : s = 1 ∨ s = -1) (hm : 2 * m = 1 - s * σ) : 2 * (s * m) = s - σ := by
    rcases hs with rfl | rfl <;> linarith
  constructor
  · have h2 : 2 * DimerLoop.fluxX (dimers e) = 0 := by
      rw [DimerLoop.fluxX, mul_sum, sum_congr rfl fun x _ ↦
        key _ _ _ (sgn_eq_or x 0) (two_mul_dimers e x 0 false), sum_sub_distrib,
        DimerLoop.sum_sgn_x ha]
      simpa [dir] using h1
    omega
  · have h2 : 2 * DimerLoop.fluxY (dimers e) = 0 := by
      rw [DimerLoop.fluxY, mul_sum, sum_congr rfl fun y _ ↦
        key _ _ _ (sgn_eq_or 0 y) (two_mul_dimers e 0 y true), sum_sub_distrib,
        DimerLoop.sum_sgn_y hb]
      simpa [dir] using h0
    omega

include ha hb in
/-- **The states of a layer with flux zero are connected by flips.** -/
theorem exists_flips_layer {e e' : Orientation (Site a b) (Fin 2)}
    (he : ∀ r, divergence (step a b) e r = 2 * (1 * (parity r.1 * parity r.2)))
    (he' : ∀ r, divergence (step a b) e' r = 2 * (1 * (parity r.1 * parity r.2)))
    (h : flux e = 0) (h' : flux e' = 0) : ReflTransGen (IsFlip (step a b)) e e' := by
  obtain ⟨f1, f2⟩ := fluxes_eq_zero ha hb he h
  obtain ⟨f1', f2'⟩ := fluxes_eq_zero ha hb he' h'
  have h1 := DimerLoop.reflTransGen_move ha hb ((isConfig_dimers_iff ha hb e).2 he)
    ((isConfig_dimers_iff ha hb e').2 he') (f1.trans f1'.symm) (f2.trans f2'.symm)
    (by rw [f1, f2]; norm_num)
  suffices H : ∀ m, ReflTransGen (DimerLoop.IsMove 1) (dimers e) m →
      ∃ e₁, dimers e₁ = m ∧ ReflTransGen (IsFlip (step a b)) e e₁ by
    obtain ⟨e₁, h2, h3⟩ := H _ h1
    rwa [dimers_injective h2] at h3
  intro m hm
  induction hm with
  | refl => exact ⟨e, rfl, .refl⟩
  | tail _ h2 ih =>
    obtain ⟨e₁, rfl, h3⟩ := ih
    obtain ⟨e₂, rfl⟩ := exists_dimers_eq h2.2.1
    exact ⟨e₂, rfl, h3.tail (isFlip_of_isMove ha hb h2)⟩

include ha hb in
/-- The same with either sign of the charges. -/
theorem exists_flips_layer_of_sign {s : ℤ} (hs : s = 1 ∨ s = -1)
    {e e' : Orientation (Site a b) (Fin 2)}
    (he : ∀ r, divergence (step a b) e r = 2 * (s * (parity r.1 * parity r.2)))
    (he' : ∀ r, divergence (step a b) e' r = 2 * (s * (parity r.1 * parity r.2)))
    (h : flux e = 0) (h' : flux e' = 0) : ReflTransGen (IsFlip (step a b)) e e' := by
  rcases hs with rfl | rfl
  · exact exists_flips_layer ha hb he he' h h'
  · have h1 := exists_flips_layer ha hb (e := reverse e) (e' := reverse e')
      (fun r ↦ by rw [divergence_reverse, he]; ring) (fun r ↦ by rw [divergence_reverse, he']; ring)
      (by ext i; rw [flux_reverse, h]; simp) (by ext i; rw [flux_reverse, h']; simp)
    have h2 := h1.lift reverse fun _ _ h ↦ h.reverse
    change ReflTransGen _ (reverse (reverse e)) (reverse (reverse e')) at h2
    rwa [reverse_reverse, reverse_reverse] at h2

end Even

/-! ### Stacks -/

/-- A flip of one layer is a flip of the stack. -/
theorem isFlip_stack_update [DecidableEq (ZMod c)] (f : ZMod c → Orientation (Site a b) (Fin 2))
    (z : ZMod c) {e e' : Orientation (Site a b) (Fin 2)} (h : IsFlip (step a b) e e') :
    IsFlip (step3 a b c) (stack (Function.update f z e)) (stack (Function.update f z e')) := by
  classical
  obtain ⟨r, i, j, t, hij, h1, h2, h3, h4, h'⟩ := h
  have hv (g : ZMod c → Orientation (Site a b) (Fin 2)) (s : Site a b) (z' : ZMod c) (k : Fin 2) :
      stack g (s, z') k.castSucc = g z' s k := by simp [stack]
  refine ⟨(r, z), i.castSucc, j.castSucc, t, fun h ↦ hij (Fin.castSucc_injective _ h), ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hv, Function.update_self, h1]
  · rw [step3_castSucc, Prod.mk_add_mk, add_zero, hv, Function.update_self, h2]
  · rw [step3_castSucc, Prod.mk_add_mk, add_zero, hv, Function.update_self, h3]
  · rw [hv, Function.update_self, h4]
  · rintro ⟨s, z'⟩ k
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · rw [ite_eq_right]
      · simp only [stack, Fin.snoc_last]
      · simp only [plaquette, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
          (Fin.castSucc_lt_last _).ne', and_false, or_self, not_false_eq_true]
    · rw [hv, hv]
      by_cases hz : z' = z
      · subst hz
        rw [Function.update_self, Function.update_self, h']
        refine if_congr ?_ rfl rfl
        simp [plaquette, step3_castSucc]
      · rw [Function.update_of_ne hz, Function.update_of_ne hz, ite_eq_right]
        simp [plaquette, step3_castSucc, hz]

/-- Stacks are connected by flips if their layers are. -/
theorem reflTransGen_stack [NeZero c] {f g : ZMod c → Orientation (Site a b) (Fin 2)}
    (h : ∀ z, ReflTransGen (IsFlip (step a b)) (f z) (g z)) :
    ReflTransGen (IsFlip (step3 a b c)) (stack f) (stack g) := by
  classical
  suffices H : ∀ S : Finset (ZMod c), ReflTransGen (IsFlip (step3 a b c)) (stack f)
      (stack fun z ↦ if z ∈ S then g z else f z) by simpa using H univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using ReflTransGen.refl
  | insert z S hz ih =>
    refine ih.trans ?_
    set F : ZMod c → Orientation (Site a b) (Fin 2) := fun z ↦ if z ∈ S then g z else f z with hF
    have h1 := (h z).lift (fun e ↦ stack (Function.update F z e))
      fun _ _ h' ↦ isFlip_stack_update F z h'
    have e1 : Function.update F z (f z) = F := by
      rw [Function.update_eq_self_iff]
      simp [hF, hz]
    have e2 : Function.update F z (g z) = fun z' ↦ if z' ∈ insert z S then g z' else f z' := by
      ext1 z'
      by_cases h2 : z' = z
      · subst h2; simp
      · simp [hF, h2]
    change ReflTransGen _ (stack (Function.update F z (f z))) (stack (Function.update F z (g z)))
      at h1
    rwa [e1, e2] at h1

/-- The states of the cubic dimer model in which all links in the direction `z` point upwards and
every layer has the flux zero. -/
def IsZeroStack [NeZero a] [NeZero b] (e : Orientation (Site3 a b c) (Fin 3)) : Prop :=
  IsDimerState e ∧ (∀ r, e r 2 = true) ∧ ∀ z, flux (layer e z) = 0

/-- **The stacks of layers with winding zero form one fragment**: the flips of plaquettes connect a
state of this kind exactly with the states of this kind. -/
theorem reflTransGen_isFlip_iff [NeZero a] [NeZero b] [NeZero c] (ha : 2 ∣ a) (hb : 2 ∣ b)
    {e : Orientation (Site3 a b c) (Fin 3)} (he : IsZeroStack e)
    (e' : Orientation (Site3 a b c) (Fin 3)) :
    ReflTransGen (IsFlip (step3 a b c)) e e' ↔ IsZeroStack e' := by
  constructor
  · intro h
    induction h with
    | refl => exact he
    | tail _ h ih =>
      exact ⟨fun r ↦ (h.divergence_eq r).trans (ih.1 r), (h.exists_layer ih.2.1).1,
        fun z ↦ (layerFlux_eq_of_isFlip h ih.2.1 z).trans (ih.2.2 z)⟩
  · intro he'
    rw [← stack_layer he.2.1, ← stack_layer he'.2.1]
    refine reflTransGen_stack fun z ↦ exists_flips_layer_of_sign ha hb
      (s := parity z) (neg_one_pow_eq_or ℤ _) (fun r ↦ ?_) (fun r ↦ ?_) (he.2.2 z) (he'.2.2 z)
    · rw [← divergence_eq_layer he.2.1]
      exact he.1 (r, z)
    · rw [← divergence_eq_layer he'.2.1]
      exact he'.1 (r, z)

end LGT.CubicDimer
