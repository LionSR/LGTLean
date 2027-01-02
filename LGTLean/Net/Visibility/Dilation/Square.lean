/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# A square grid of readouts

Let `A j` be `L ^ 2` sets of sites (`L ≥ 1`), such as the crosses of a row and a column of an
`L × L` grid, and suppose that in every circuit of depth at most `d` the forward light cone of each
site is disjoint from at least `(L - m) ^ 2` of them, as for a cone that meets at most `m` rows and
`m` columns. Let `Y ≤ W` be subspaces with `dim W ≥ 2`, and let observables outside `A j`
distinguish joint vectors with components in `W` and equal reduced states on an environment with
advantage at most `ε ≥ 0` (`Private X W (A j) ε`). If a protocol of depth at most `d` reaches the
weight `F` in `Y`, then

    (L - m) ^ 2 ≤ L ^ 2 (1 - (F - ε)),

with the difference `L - m` replaced by zero for `m > L`. This relation between `L`, `m` and
`F - ε` is the proposition `Constraint L m (F - ε)`. Its consequences are lower bounds on `m`: for
`Constraint L m F`,

* `(1 - √(1 - F)) L ≤ m`;
* `F L ≤ 2 m`;
* `L ≤ m` if `F = 1`;
* `2 L < 7 m` if `F ≥ 1 / 2`.

## Main definitions

* `ManyBody.Visibility.Dilation.Constraint`: the inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)`.

## Main results

* `ManyBody.Visibility.Dilation.Achieves.square`: the inequality for protocols.
* `ManyBody.Visibility.Dilation.Constraint.scale`,
  `ManyBody.Visibility.Dilation.Constraint.linear`,
  `ManyBody.Visibility.Dilation.Constraint.perfect`,
  `ManyBody.Visibility.Dilation.Constraint.half`: lower bounds on `m`.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {L m : ℕ} [NeZero L] {F : ℝ}

/-- The inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)`, in which `L - m` is the truncated difference of
natural numbers. -/
def Constraint (L m : ℕ) (F : ℝ) : Prop :=
  ((L - m : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (1 - F)

omit [NeZero L] in
/-- The inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)` implies `(1 - √(1 - F)) L ≤ m`. -/
theorem Constraint.scale (h : Constraint L m F) :
    (1 - Real.sqrt (1 - F)) * L ≤ (m : ℝ) := by
  have hs : (L : ℝ) - m ≤ ((L - m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact_mod_cast (show L ≤ L - m + m by omega)
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at hr
  linarith

/-- For `L ≥ 1`, the inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)` implies `F L ≤ 2 m`. -/
theorem Constraint.linear (h : Constraint L m F) : F * L ≤ 2 * (m : ℝ) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hu := h.scale
  have hF : F ≤ 1 := by
    unfold Constraint at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by positivity))
  have he := Real.sq_sqrt (sub_nonneg.mpr hF)
  have hb : F ≤ 2 * (1 - Real.sqrt (1 - F)) := by
    nlinarith [sq_nonneg (1 - Real.sqrt (1 - F))]
  exact (mul_le_mul_of_nonneg_right hb hl.le).trans (by rw [mul_assoc]; gcongr)

omit [NeZero L] in
/-- At `F = 1` the inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)` implies `L ≤ m`. -/
theorem Constraint.perfect (h : Constraint L m 1) : L ≤ m := by
  have he := h.scale
  simp only [sub_self, Real.sqrt_zero, sub_zero, one_mul] at he
  exact_mod_cast he

/-- For `L ≥ 1` and `F ≥ 1 / 2`, the inequality `(L - m) ^ 2 ≤ L ^ 2 (1 - F)` implies `2 L < 7 m`.
-/
theorem Constraint.half (h : Constraint L m F) (hf : 1 / 2 ≤ F) : 2 * L < 7 * m := by
  have hu := h.scale
  have hr : Real.sqrt (1 - F) < 5 / 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hl : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have hlt : 2 * (L : ℝ) < 7 * m := by nlinarith
  exact_mod_cast hlt

section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {A : I → Finset V}
  {Y W : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {Γ : QuantumCircuit.Geometry V} {d : ℕ} {ε : ℝ}

/-- Let `Y ≤ W` with `dim W ≥ 2`, and let `A j`, `j ∈ I`, be `L ^ 2` sets of sites with `L ≥ 1`.
Suppose that in every circuit of depth at most `d` the light cone of each site misses at least
`(L - m) ^ 2` of them, and that `Private X W (A j) ε` holds with `ε ≥ 0`. If a protocol of depth
at most `d` reaches the weight `F` in `Y`, then `(L - m) ^ 2 ≤ L ^ 2 (1 - (F - ε))`. -/
theorem Achieves.square (h : Achieves Γ X Y F d) (hW : 1 < Module.finrank ℂ W) (hY : Y ≤ W)
    (hi : Fintype.card I = L ^ 2) (hc : Coverage Γ A d ((L - m) ^ 2))
    (hε : 0 ≤ ε) (ha : ∀ j, Private X W (A j) ε) :
    Constraint L m (F - ε) := by
  have hp := NeZero.pos L
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hi]; positivity)
  have hb := h.bound hW hY hc (δ := fun _ ↦ ε) (fun _ ↦ hε) ha
  rw [sum_const, card_univ, nsmul_eq_mul, hi, Nat.cast_pow, Nat.cast_pow, ← mul_add] at hb
  rwa [Constraint, show 1 - (F - ε) = 1 - F + ε by ring]

end

end ManyBody.Visibility.Dilation

end
