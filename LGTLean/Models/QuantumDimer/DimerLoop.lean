/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeightMoves
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local moves of fully packed dimers and loops on a torus

On the square lattice let every site be covered by a dimer or lie on a closed loop. With the number
`2` on the links with a dimer, `1` on the links of a loop and `0` on the others, these are the
functions `m` with values `0, 1, …` whose sum at every site is `M = 2`
(`LGT.QuantumDimer.DimerLoop.IsConfig`). For `M = 1` one has the dimer model. The staggered sums of
`m` across a horizontal and a vertical line are the two fluxes.

arXiv:2305.07012v3 (`fluxfrac_resubX.tex`, lines 668–670) constructs Hamiltonians of
Rokhsar–Kivelson type from "a minimal set of local moves which suffice to go from any dimer-loop
configuration to any other in a given fixed flux sector", and continues: "While we do not have a
rigorous proof of this fact, we believe that one such minimal set for the square lattice dimer-loop
model comprises four different types of updates acting on an elementary plaquette". In terms of `m`
three of these moves are one step that lowers two opposite links of a plaquette by one and raises
the other two: the exchange of parallel loop segments, the conversion of a loop of length four to
two dimers, and the absorption of a dimer by an adjacent loop segment. The fourth one, the exchange
of two parallel dimers, is two such steps, and is not needed.

* The statement is true for all fluxes with `|Φ_x| / a + |Φ_y| / b < M / 2` on an `a × b` torus
  (`LGT.QuantumDimer.DimerLoop.reflTransGen_move`), in particular without flux.
* It is false for some sectors with equality: on the `4 × 4` torus there are two different
  configurations of staggered dimers with the same flux on which no move is possible
  (`LGT.QuantumDimer.DimerLoop.exists_frozen`).

All fluxes satisfy `|Φ_x| / a + |Φ_y| / b ≤ M / 2`, as the sum over all links shows (not in Lean),
so equality describes the extreme ones.

## Proof

The difference of two configurations with the same flux is the difference of a height function on
the plaquettes, by a discrete Poincaré lemma on the torus. The general result on local moves
(`ManyBody.HeightMoves.reflTransGen_of_potential`) needs a function that increases along every empty
link, from one plaquette to the next. It is the height of `m` itself relative to the uniform
configuration `M / 4` and to a linear function given by the flux, with a correction that depends on
the sublattice of the plaquette.
-/

open Finset ManyBody

namespace LGT.QuantumDimer.DimerLoop

/-! ### A Poincaré lemma on the torus -/

section Poincare

variable {R : Type*} [AddCommGroup R]

theorem eq_zero_of_periodic {n : ℕ} [NeZero n] {g : ZMod n → R} (h : ∀ x, g x = g (x - 1))
    (h0 : g 0 = 0) (x : ZMod n) : g x = 0 := by
  have h1 (k : ℕ) : g (k : ZMod n) = 0 := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [h, Nat.cast_succ, add_sub_cancel_right, ih]
  simpa using h1 x.val

/-- A function on a cycle with sum zero is a difference. -/
theorem exists_primitive {n : ℕ} [NeZero n] (g : ZMod n → R) (h : ∑ x, g x = 0) :
    ∃ G : ZMod n → R, ∀ x, g x = G x - G (x - 1) := by
  have hsum : ∑ i ∈ range n, g (i : ZMod n) = 0 := by
    rw [← h]
    refine sum_nbij' (fun i ↦ (i : ZMod n)) ZMod.val (by simp)
      (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
      (fun i hi ↦ ZMod.val_cast_of_lt (mem_range.mp hi)) (by simp) (by simp)
  refine ⟨fun x ↦ ∑ i ∈ range (x.val + 1), g (i : ZMod n), fun x ↦ ?_⟩
  have hpred : ∑ i ∈ range ((x - 1).val + 1), g (i : ZMod n) =
      ∑ i ∈ range x.val, g (i : ZMod n) := by
    by_cases hx : x.val = 0
    · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp hx
      have h1 : (x - 1).val + 1 = n := by
        have h2 : ((x - 1).val + 1 : ℕ) = (n : ℕ) := by
          have h3 : (((x - 1).val + 1 : ℕ) : ZMod n) = 0 := by simp [hx0]
          have h4 := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp h3)
          exact le_antisymm (ZMod.val_lt _) h4
        exact h2
      rw [h1, hsum, hx, range_zero, sum_empty]
    · have h1 : (x - 1).val + 1 = x.val := by
        have h2 : x - 1 = ((x.val - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]
          simp
        rw [h2, ZMod.val_cast_of_lt (by have := ZMod.val_lt x; omega)]
        omega
      rw [h1]
  change _ = ∑ i ∈ range (x.val + 1), g (i : ZMod n) - ∑ i ∈ range ((x - 1).val + 1), g (i : ZMod n)
  rw [hpred, sum_range_succ]
  simp

/-- **Poincaré lemma on the torus.** The steps to the right `U` and up `V` between plaquettes come
from a height function if they are consistent around every site and along the two cycles. -/
theorem exists_height {a b : ℕ} [NeZero a] [NeZero b] (U V : ZMod a → ZMod b → R)
    (hcurl : ∀ x y, U x (y - 1) + V x y = V (x - 1) y + U x y) (hU : ∑ x, U x 0 = 0)
    (hV : ∑ y, V 0 y = 0) :
    ∃ H : ZMod a → ZMod b → R, (∀ x y, U x y = H x y - H (x - 1) y) ∧
      ∀ x y, V x y = H x y - H x (y - 1) := by
  obtain ⟨A, hA⟩ := exists_primitive (fun x ↦ U x 0) hU
  have hV' (x : ZMod a) : ∑ y, V x y = 0 := by
    refine eq_zero_of_periodic (g := fun x ↦ ∑ y, V x y) (fun x ↦ ?_) hV x
    have h1 : ∑ y, U x (y - 1) = ∑ y, U x y := (Equiv.subRight (1 : ZMod b)).sum_comp (U x)
    have h2 := Finset.sum_congr (rfl : (univ : Finset (ZMod b)) = univ) fun y _ ↦ hcurl x y
    rw [sum_add_distrib, sum_add_distrib, h1, add_comm] at h2
    exact add_right_cancel h2
  choose B hB using fun x ↦ exists_primitive (V x) (hV' x)
  refine ⟨fun x y ↦ A x + B x y - B x 0, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := eq_zero_of_periodic (n := b)
      (g := fun y ↦ U x y - ((A x + B x y - B x 0) - (A (x - 1) + B (x - 1) y - B (x - 1) 0)))
      (fun y ↦ by
        have h2 := hcurl x y
        rw [hB x y, hB (x - 1) y] at h2
        have h3 : U x y = U x (y - 1) + (B x y - B x (y - 1)) -
            (B (x - 1) y - B (x - 1) (y - 1)) := by
          rw [h2]
          abel
        rw [h3]
        abel) (by
        simp only [add_sub_cancel_right]
        rw [hA x, sub_self]) y
    exact sub_eq_zero.mp h1
  · change V x y = A x + B x y - B x 0 - (A x + B x (y - 1) - B x 0)
    rw [hB x y]
    generalize B x (y - 1) = c
    abel

end Poincare

/-! ### Configurations and moves -/

variable {a b : ℕ}

/-- The links of the torus: `(x, y, true)` joins the site `(x, y)` to `(x + 1, y)`, and
`(x, y, false)` joins it to `(x, y + 1)`. -/
abbrev Link (a b : ℕ) : Type := ZMod a × ZMod b × Bool

/-- The sublattice of a site: zero for even sites. The plaquette above and to the right of a site
has the same name. -/
def parity (a b : ℕ) (s : ZMod a × ZMod b) : ZMod 2 :=
  (ZMod.cast s.1 : ZMod 2) + ZMod.cast s.2

/-- The sign of a site. -/
def sgn (a b : ℕ) (x : ZMod a) (y : ZMod b) : ℤ :=
  if parity a b (x, y) = 0 then 1 else -1

/-- **Fully packed configurations**: nonnegative integers on the links with sum `M` at every site.
For `M = 2` these are the coverings by dimers and loops. -/
def IsConfig (M : ℤ) (m : Link a b → ℤ) : Prop :=
  (∀ e, 0 ≤ m e) ∧ ∀ x y, m (x, y, true) + m (x - 1, y, true) + m (x, y, false) +
    m (x, y - 1, false) = M

/-- The flux through a horizontal line. -/
def fluxX [NeZero a] (m : Link a b → ℤ) : ℤ :=
  ∑ x, sgn a b x 0 * m (x, 0, false)

/-- The flux through a vertical line. -/
def fluxY [NeZero b] (m : Link a b → ℤ) : ℤ :=
  ∑ y, sgn a b 0 y * m (0, y, true)

/-- The plaquette next to a link in which the link is lowered by the move. -/
def lowFace : Link a b → ZMod a × ZMod b
  | (x, y, true) => if parity a b (x, y) = 0 then (x, y) else (x, y - 1)
  | (x, y, false) => if parity a b (x, y) = 0 then (x - 1, y) else (x, y)

/-- The other plaquette next to a link. -/
def highFace : Link a b → ZMod a × ZMod b
  | (x, y, true) => if parity a b (x, y) = 0 then (x, y - 1) else (x, y)
  | (x, y, false) => if parity a b (x, y) = 0 then (x, y) else (x - 1, y)

/-- **The local moves**: two opposite links of a plaquette are lowered by one, and the other two are
raised by one. -/
def IsMove (M : ℤ) (m m' : Link a b → ℤ) : Prop :=
  IsConfig M m ∧ IsConfig M m' ∧ HeightMoves.IsMove lowFace highFace m m'

section Parity

variable (ha : 2 ∣ a) (hb : 2 ∣ b)

include ha in
theorem parity_sub_x (x : ZMod a) (y : ZMod b) :
    parity a b (x - 1, y) = parity a b (x, y) + 1 := by
  have h : ∀ p q : ZMod 2, p - 1 + q = p + q + 1 := by decide
  simp only [parity]
  rw [ZMod.cast_sub ha, ZMod.cast_one ha, h]

include hb in
theorem parity_sub_y (x : ZMod a) (y : ZMod b) :
    parity a b (x, y - 1) = parity a b (x, y) + 1 := by
  have h : ∀ p q : ZMod 2, p + (q - 1) = p + q + 1 := by decide
  simp only [parity]
  rw [ZMod.cast_sub hb, ZMod.cast_one hb, h]

theorem parity_cases (s : ZMod a × ZMod b) : parity a b s = 0 ∨ parity a b s = 1 := by
  generalize parity a b s = p
  revert p
  decide

include ha in
theorem sgn_sub_x (x : ZMod a) (y : ZMod b) : sgn a b (x - 1) y = -sgn a b x y := by
  rw [sgn, sgn, parity_sub_x ha]
  rcases parity_cases (x, y) with h | h <;> rw [h] <;> decide

include hb in
theorem sgn_sub_y (x : ZMod a) (y : ZMod b) : sgn a b x (y - 1) = -sgn a b x y := by
  rw [sgn, sgn, parity_sub_y hb]
  rcases parity_cases (x, y) with h | h <;> rw [h] <;> decide

include ha in
theorem sum_sgn_x [NeZero a] (y : ZMod b) : ∑ x, sgn a b x y = 0 := by
  have h := (Equiv.subRight (1 : ZMod a)).sum_comp fun x ↦ sgn a b x y
  simp only [Equiv.subRight_apply, sgn_sub_x ha, sum_neg_distrib] at h
  omega

include hb in
theorem sum_sgn_y [NeZero b] (x : ZMod a) : ∑ y, sgn a b x y = 0 := by
  have h := (Equiv.subRight (1 : ZMod b)).sum_comp fun y ↦ sgn a b x y
  simp only [Equiv.subRight_apply, sgn_sub_y hb, sum_neg_distrib] at h
  omega

/-! ### The heights -/

variable [NeZero a] [NeZero b]

include ha hb in
/-- Two configurations with the same flux differ by a height function. -/
theorem exists_height_sub {M : ℤ} {m m' : Link a b → ℤ} (hm : IsConfig M m) (hm' : IsConfig M m')
    (hx : fluxX m = fluxX m') (hy : fluxY m = fluxY m') :
    ∃ h : ZMod a × ZMod b → ℤ, ∀ e, m' e = m e + h (lowFace e) - h (highFace e) := by
  obtain ⟨H, h1, h2⟩ := exists_height
    (fun x y ↦ -(sgn a b x y * (m' (x, y, false) - m (x, y, false))))
    (fun x y ↦ sgn a b x y * (m' (x, y, true) - m (x, y, true))) (fun x y ↦ by
      have e1 := hm.2 x y
      have e2 := hm'.2 x y
      rw [sgn_sub_y hb, sgn_sub_x ha]
      linear_combination sgn a b x y * (e2 - e1)) (by
      simp only [fluxX] at hx
      simp only [mul_sub, sum_neg_distrib, sum_sub_distrib]
      linarith) (by
      simp only [fluxY] at hy
      simp only [mul_sub, sum_sub_distrib]
      linarith)
  refine ⟨fun s ↦ H s.1 s.2, ?_⟩
  rintro ⟨x, y, t⟩
  have h3 := h1 x y
  have h4 := h2 x y
  cases t
  · rcases parity_cases (x, y) with h | h <;> simp only [sgn, h, lowFace, highFace] at h3 ⊢ <;>
      simp at h3 ⊢ <;> linarith
  · rcases parity_cases (x, y) with h | h <;> simp only [sgn, h, lowFace, highFace] at h4 ⊢ <;>
      simp at h4 ⊢ <;> linarith

include ha hb in
/-- For fluxes inside of the polygon there is a function that increases along every empty link. -/
theorem exists_potential {M : ℤ} {m : Link a b → ℤ} (hm : IsConfig M m)
    (hflux : |(fluxX m : ℝ)| / a + |(fluxY m : ℝ)| / b < M / 2) :
    ∃ K : ZMod a × ZMod b → ℝ, ∀ e, m e = 0 → K (lowFace e) < K (highFace e) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  set p : ℝ := fluxX m / a with hp
  set q : ℝ := fluxY m / b with hq
  have hpq : |p| + |q| < M / 2 := by
    rw [hp, hq, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast]
    exact hflux
  obtain ⟨H, h1, h2⟩ := exists_height
    (fun x y ↦ -((sgn a b x y : ℝ) * (m (x, y, false) - M / 4)) + p)
    (fun x y ↦ (sgn a b x y : ℝ) * (m (x, y, true) - M / 4) - q) (fun x y ↦ by
      have e1 : (m (x, y, true) + m (x - 1, y, true) + m (x, y, false) + m (x, y - 1, false) : ℝ) =
        M := by exact_mod_cast hm.2 x y
      rw [sgn_sub_y hb, sgn_sub_x ha]
      push_cast
      linear_combination (sgn a b x y : ℝ) * e1) (by
      have e1 : ∑ x, (sgn a b x 0 : ℝ) = 0 := by
        have := congrArg (Int.cast : ℤ → ℝ) (sum_sgn_x ha (b := b) 0)
        push_cast at this
        exact this
      have e2 : ∑ x, (sgn a b x 0 : ℝ) * m (x, 0, false) = fluxX m := by
        rw [fluxX]
        push_cast
        rfl
      rw [sum_add_distrib, sum_neg_distrib]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [e1, e2, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hp]
      field_simp
      ring) (by
      have e1 : ∑ y, (sgn a b 0 y : ℝ) = 0 := by
        have := congrArg (Int.cast : ℤ → ℝ) (sum_sgn_y hb (a := a) 0)
        push_cast at this
        exact this
      have e2 : ∑ y, (sgn a b 0 y : ℝ) * m (0, y, true) = fluxY m := by
        rw [fluxY]
        push_cast
        rfl
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [e1, e2, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hq]
      field_simp
      ring)
  -- the correction for the odd plaquettes
  set c : ℝ := (|q| - |p|) / 2 with hc
  refine ⟨fun s ↦ H s.1 s.2 + if parity a b s = 0 then 0 else c, ?_⟩
  have hp1 := le_abs_self p
  have hp2 := neg_abs_le p
  have hq1 := le_abs_self q
  have hq2 := neg_abs_le q
  rintro ⟨x, y, t⟩ h0
  have h3 := h1 x y
  have h4 := h2 x y
  have n01 : (1 : ZMod 2) ≠ 0 := by decide
  have n11 : (1 : ZMod 2) + 1 = 0 := by decide
  cases t
  · rw [h0] at h3
    rcases parity_cases (x, y) with h | h
    · simp only [sgn, lowFace, highFace, h, ite_true, parity_sub_x ha, zero_add, n01, ite_false,
        Int.cast_one, Int.cast_zero] at h3 ⊢
      linarith
    · simp only [sgn, lowFace, highFace, h, ite_true, parity_sub_x ha, n11, n01, ite_false,
        Int.cast_neg, Int.cast_one, Int.cast_zero] at h3 ⊢
      linarith
  · rw [h0] at h4
    rcases parity_cases (x, y) with h | h
    · simp only [sgn, lowFace, highFace, h, ite_true, parity_sub_y hb, zero_add, n01, ite_false,
        Int.cast_one, Int.cast_zero] at h4 ⊢
      linarith
    · simp only [sgn, lowFace, highFace, h, ite_true, parity_sub_y hb, n11, n01, ite_false,
        Int.cast_neg, Int.cast_one, Int.cast_zero] at h4 ⊢
      linarith

include ha hb in
omit [NeZero a] [NeZero b] in
/-- The moves preserve the sum at every site. -/
theorem isConfig_of_move {M : ℤ} {m m' : Link a b → ℤ} (hm : IsConfig M m)
    (h : HeightMoves.IsMove lowFace highFace m m') : IsConfig M m' := by
  obtain ⟨-, h1, f, t, -, h2⟩ := h
  refine ⟨h1, fun x y ↦ ?_⟩
  rw [h2, h2, h2, h2, ← hm.2 x y]
  have n01 : (1 : ZMod 2) ≠ 0 := by decide
  have n11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases parity_cases (x, y) with h | h <;>
    simp only [lowFace, highFace, h, parity_sub_x ha, parity_sub_y hb, zero_add, n01, n11, ite_true,
      ite_false] <;> ring

include ha hb in
/-- **The local moves connect all configurations in a flux sector** if the flux satisfies
`|Φ_x| / a + |Φ_y| / b < M / 2`. For `M = 2` this is the statement that arXiv:2305.07012v3 (lines
668–670) gives without proof, except for the extreme fluxes, where it can fail. -/
theorem reflTransGen_move {M : ℤ} {m m' : Link a b → ℤ} (hm : IsConfig M m) (hm' : IsConfig M m')
    (hx : fluxX m = fluxX m') (hy : fluxY m = fluxY m')
    (hflux : |(fluxX m : ℝ)| / a + |(fluxY m : ℝ)| / b < M / 2) :
    Relation.ReflTransGen (IsMove M) m m' := by
  obtain ⟨h, h1⟩ := exists_height_sub ha hb hm hm' hx hy
  obtain ⟨K, hK⟩ := exists_potential ha hb hm hflux
  -- a height function with natural numbers as values
  obtain ⟨s₀, -, h0⟩ := exists_min_image univ h ⟨0, mem_univ _⟩
  set g : ZMod a × ZMod b → ℕ := fun s ↦ (h s - h s₀).toNat with hg
  have hg' (s : ZMod a × ZMod b) : (g s : ℤ) = h s - h s₀ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (h0 s (mem_univ s)))
  have h2 : m' = fun e ↦ m e + g (lowFace e) - g (highFace e) := by
    funext e
    rw [hg', hg', h1 e]
    ring
  have h3 := HeightMoves.reflTransGen_of_potential lowFace highFace m hm.1 K hK _ g rfl
    fun e ↦ by
      have := hm'.1 e
      rw [h2] at this
      exact this
  rw [← h2] at h3
  -- all configurations on the way are fully packed
  have h4 (m₁ : Link a b → ℤ)
      (h5 : Relation.ReflTransGen (HeightMoves.IsMove lowFace highFace) m m₁) :
      IsConfig M m₁ ∧ Relation.ReflTransGen (IsMove M) m m₁ := by
    induction h5 with
    | refl => exact ⟨hm, Relation.ReflTransGen.refl⟩
    | tail _ h6 ih =>
      have h7 := isConfig_of_move ha hb ih.1 h6
      exact ⟨h7, ih.2.tail ⟨ih.1, h7, h6⟩⟩
  exact (h4 m' h3).2

end Parity

/-! ### An extreme sector -/

/-- **On the `4 × 4` torus the statement fails for an extreme flux.** There are two different
configurations of dimers with the same flux, and no move is possible on the first one. -/
theorem exists_frozen : ∃ m m' : Link 4 4 → ℤ, IsConfig 2 m ∧ IsConfig 2 m' ∧ m ≠ m' ∧
    fluxX m = fluxX m' ∧ fluxY m = fluxY m' ∧ ∀ m'', ¬ IsMove 2 m m'' := by
  refine ⟨fun e ↦ if e.1 + e.2.1 = (if e.2.2 then 2 else 0) then 2 else 0,
    fun e ↦ if e.1 + e.2.1 = (if e.2.2 then 0 else 2) then 2 else 0,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro m'' ⟨-, -, -, h1, f, t, ht, h2⟩
    have key : ∀ f : ZMod 4 × ZMod 4, ∀ i : Bool, ∃ e : Link 4 4,
        (if e.1 + e.2.1 = (if e.2.2 then 2 else 0) then (2 : ℤ) else 0) + (if i then 1 else -1) *
          ((if lowFace e = f then 1 else 0) - if highFace e = f then 1 else 0) < 0 := by
      decide +kernel
    rcases ht with rfl | rfl
    · obtain ⟨e, he⟩ := key f true
      have h3 := h1 e
      rw [h2 e] at h3
      exact absurd h3 (not_le.mpr he)
    · obtain ⟨e, he⟩ := key f false
      have h3 := h1 e
      rw [h2 e] at h3
      exact absurd h3 (not_le.mpr he)

end LGT.QuantumDimer.DimerLoop
