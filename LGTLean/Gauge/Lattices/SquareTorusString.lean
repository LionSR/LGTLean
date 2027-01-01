/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusPoisson

/-!
# The field of a straight string on the torus is less than one half

On the `L × L` torus let `T` be the flux `a(x)` on the horizontal links of one row, with
`0 ≤ a ≤ 1`; for `a = 1` on `d` consecutive links and `0` on the others this is the string between
two static charges `±1` at the distance `d`. Let `ε` be the solution of `-Δ ε = rot T` of mean
zero, the field on the plaquettes of the static charges. Unless `a = 1` on the whole row,

`-1/2 < ε(p) < 1/2` for every plaquette `p`

(`LGT.SquareTorus.abs_lt_half_of_string`). The reflection of the torus that fixes the row of the
string changes the sign of `ε`, so that at a plaquette `p` next to the string and on the other side
of it the values are `ε(p)` and `-ε(p)`. At a maximum `M` next to the string the equation gives
`5 M ≤ 3 M + 1`, with equality only when the maximum is attained next to every link of the row,
and there is no maximum elsewhere, by the maximum principle.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, line 447, where the bound is stated
without proof; `ε` is defined in lines 646–657.

## Main definitions

* `LGT.SquareTorus.stringFlux` — a flux on one row.

## Main results

* `LGT.SquareTorus.abs_lt_half_of_string` — **the bound**, for every solution of mean zero.
* `LGT.SquareTorus.abs_poissonSolution_lt_half` — the bound for the Fourier sum.
-/

open Finset

noncomputable section

namespace LGT

namespace SquareTorus

variable {L : ℕ}

/-- The flux `a(x)` on the horizontal links of the row `d`, and zero on the other links. -/
def stringFlux (d : ZMod L) (a : ZMod L → ℝ) : (ZMod L × ZMod L) × Bool → ℝ
  | (v, false) => if v.2 = d then a v.1 else 0
  | (_, true) => 0

/-- The flux of the string around a plaquette: `+a` above the string and `-a` below it. -/
theorem rot_stringFlux (d : ZMod L) (a : ZMod L → ℝ) (v : ZMod L × ZMod L) :
    rot (stringFlux d a) v =
      (if v.2 = d then a v.1 else 0) - if v.2 = d - 1 then a v.1 else 0 := by
  simp only [rot, stringFlux, ← eq_sub_iff_add_eq]
  ring

variable [NeZero L]

/-- **A harmonic function on the torus of sum zero vanishes.** -/
theorem eq_zero_of_laplacian_eq_zero {φ : ZMod L × ZMod L → ℝ} (h : ∀ v, laplacian φ v = 0)
    (h0 : ∑ v, φ v = 0) : φ = 0 := by
  have h1 : ∑ e, coulombField φ e * coulombField φ e = 0 := by
    rw [sum_coulombField_mul]
    exact sum_eq_zero fun v _ ↦ by rw [divergence_coulombField, h, neg_zero, mul_zero]
  have h2 : ∀ e, coulombField φ e = 0 := fun e ↦ mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_self_nonneg (coulombField φ e)).mp h1 e (mem_univ e))
  have h3 : ∀ v, φ v = φ (0, 0) := fun v ↦ by
    have hx := Z2.apply_eq_apply_zero_of_add_one (fun x ↦ φ (x, v.2)) (fun x ↦ by
      have := h2 ((x, v.2), false)
      simp only [coulombField] at this
      linarith) v.1
    have hy := Z2.apply_eq_apply_zero_of_add_one (fun y ↦ φ (0, y)) (fun y ↦ by
      have := h2 ((0, y), true)
      simp only [coulombField] at this
      linarith) v.2
    exact hx.trans hy
  have h4 : φ (0, 0) = 0 := by
    rw [sum_congr rfl fun v _ ↦ h3 v, sum_const, card_univ, nsmul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact funext fun v ↦ (h3 v).trans h4

variable {d : ZMod L} {a : ZMod L → ℝ} {ε : ZMod L × ZMod L → ℝ}

/-- **The reflection at the row of the string changes the sign of the field.** -/
theorem apply_reflect_of_string (h : ∀ v, -laplacian ε v = rot (stringFlux d a) v)
    (h0 : ∑ v, ε v = 0) (v : ZMod L × ZMod L) : ε (v.1, 2 * d - 1 - v.2) = -ε v := by
  have hg : (fun v : ZMod L × ZMod L ↦ ε (v.1, 2 * d - 1 - v.2) + ε v) = 0 := by
    refine eq_zero_of_laplacian_eq_zero (fun v ↦ ?_) ?_
    · have h1 := h v
      have h2 := h (v.1, 2 * d - 1 - v.2)
      have e1 : (2 * d - 1 - v.2 = d) = (v.2 = d - 1) := propext
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      have e2 : (2 * d - 1 - v.2 = d - 1) = (v.2 = d) := propext
        ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
      rw [rot_stringFlux] at h1 h2
      simp only [e1, e2] at h2
      simp only [laplacian] at h1 h2 ⊢
      have e3 : 2 * d - 1 - (v.2 + 1) = 2 * d - 1 - v.2 - 1 := by ring
      have e4 : 2 * d - 1 - (v.2 - 1) = 2 * d - 1 - v.2 + 1 := by ring
      rw [e3, e4]
      linarith
    · rw [sum_add_distrib, h0, add_zero, ← h0]
      exact Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subLeft (2 * d - 1))) _ _ fun _ ↦ rfl
  exact eq_neg_of_add_eq_zero_left (congrFun hg v)

theorem lt_half_of_string (h : ∀ v, -laplacian ε v = rot (stringFlux d a) v)
    (h0 : ∑ v, ε v = 0) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (ha : ∃ x, a x ≠ 1)
    (v : ZMod L × ZMod L) : ε v < 1 / 2 := by
  obtain ⟨p, hp⟩ := Finite.exists_max ε
  refine (hp v).trans_lt ?_
  by_contra! hM
  have hr := apply_reflect_of_string h h0
  have hd1 : ∀ x, ε (x, d - 1) = -ε (x, d) := fun x ↦ by
    rw [← hr]
    congr 2
    ring
  simp only [rot_stringFlux, laplacian] at h
  -- the maximum is not attained below the string
  have hbelow : ∀ x, ε (x, d - 1) ≠ ε p := fun x hx ↦ by
    have h1 := h (x, d - 1)
    have h2 := hd1 x
    simp only [sub_add_cancel, ite_true] at h1
    have h3 := hp (x + 1, d - 1)
    have h4 := hp (x - 1, d - 1)
    have h5 := hp (x, d - 1 - 1)
    have h6 := ha0 x
    split_ifs at h1 <;> linarith
  -- a maximum above the string is attained at the next link as well, and the flux there is one
  have habove : ∀ x, ε (x, d) = ε p → a x = 1 ∧ ε (x + 1, d) = ε p := fun x hx ↦ by
    have h1 := h (x, d)
    have h2 := hd1 x
    simp only [ite_true] at h1
    have h3 := hp (x + 1, d)
    have h4 := hp (x - 1, d)
    have h5 := hp (x, d + 1)
    have h6 := ha0 x
    have h7 := ha1 x
    constructor <;> split_ifs at h1 <;> linarith
  have hdown : ∀ (k : ℕ) (x : ZMod L), ε (x, d + k) = ε p → ε (x, d) = ε p := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      have hk : d + ((k + 1 : ℕ) : ZMod L) - 1 = d + k := by
        push_cast
        ring
      by_cases h1 : d + ((k + 1 : ℕ) : ZMod L) = d
      · rwa [h1] at hx
      by_cases h2 : d + ((k + 1 : ℕ) : ZMod L) = d - 1
      · rw [h2] at hx
        exact absurd hx (hbelow x)
      · have h3 := h (x, d + ((k + 1 : ℕ) : ZMod L))
        simp only [h1, h2, ite_false, hk] at h3
        have h4 := hp (x + 1, d + ((k + 1 : ℕ) : ZMod L))
        have h5 := hp (x - 1, d + ((k + 1 : ℕ) : ZMod L))
        have h6 := hp (x, d + ((k + 1 : ℕ) : ZMod L) + 1)
        have h7 := hp (x, d + k)
        exact ih x (by linarith)
  have h1 : ε (p.1, d) = ε p := hdown (p.2 - d).val p.1 (by
    rw [ZMod.natCast_zmod_val, add_sub_cancel])
  have h2 : ∀ k : ℕ, ε (p.1 + k, d) = ε p := fun k ↦ by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have h3 := (habove _ ih).2
      rwa [add_assoc, ← Nat.cast_succ] at h3
  obtain ⟨x, hx⟩ := ha
  refine hx (habove x ?_).1
  have h3 := h2 (x - p.1).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h3

/-- **The field of a straight string is less than one half.** Let the flux on the links of one row
be `a(x)` with `0 ≤ a ≤ 1`, not all equal to one, and let `-Δ ε = rot T` with `Σ_p ε(p) = 0`. Then
`-1/2 < ε(p) < 1/2` for every plaquette `p`. Source: arXiv:2006.10038v2, line 447, for the string
between two charges `±1` on one row. -/
theorem abs_lt_half_of_string (h : ∀ v, -laplacian ε v = rot (stringFlux d a) v)
    (h0 : ∑ v, ε v = 0) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (ha : ∃ x, a x ≠ 1)
    (v : ZMod L × ZMod L) : |ε v| < 1 / 2 := by
  have h1 := lt_half_of_string h h0 ha0 ha1 ha
  refine abs_lt.mpr ⟨?_, h1 v⟩
  have h2 := h1 (v.1, 2 * d - 1 - v.2)
  rw [apply_reflect_of_string h h0] at h2
  linarith

/-- The Fourier sum without the term `k = 0` has mean zero. -/
theorem sum_poissonSolution (Q : ZMod L × ZMod L → ℝ) : ∑ x, poissonSolution Q x = 0 := by
  have hw : ∀ k : ZMod L × ZMod L, k ≠ 0 → ∑ x, wave k x = 0 := fun k hk ↦ by
    have h1 := sum_wave k
    rw [ite_eq_right hk] at h1
    rw [← h1]
    exact sum_congr rfl fun x _ ↦ by rw [wave, wave, mul_comm k.1, mul_comm k.2]
  have h : ∑ x, fourierSum Q x = 0 := by
    simp only [fourierSum]
    rw [sum_comm]
    refine sum_eq_zero fun y _ ↦ ?_
    rw [← mul_sum, sum_comm]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun k hk ↦ ?_)
    rw [← sum_div, Fintype.sum_equiv (Equiv.subRight y) (fun x ↦ wave k (x - y)) (wave k)
      fun _ ↦ rfl, hw k (ne_of_mem_erase hk), zero_div]
  simp only [poissonSolution]
  rw [← Complex.re_sum, ← mul_sum, h, mul_zero, Complex.zero_re]

/-- **The bound for the solution of the Poisson equation by the Fourier sum.** -/
theorem abs_poissonSolution_lt_half (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1) (ha : ∃ x, a x ≠ 1)
    (v : ZMod L × ZMod L) : |poissonSolution (rot (stringFlux d a)) v| < 1 / 2 :=
  abs_lt_half_of_string (neg_laplacian_poissonSolution (sum_rot _)) (sum_poissonSolution _) ha0 ha1
    ha v

end SquareTorus

end LGT

end
