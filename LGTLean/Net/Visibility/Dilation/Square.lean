/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# Cones and infidelity on a square grid of readouts

For a uniform testing error the effective code weight is reduced by
that error. One can read the result both as an overlap bound and as
an explicit lower bound on a light cone's linear extent.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {L m : ℕ} [NeZero L] {F : ℝ}

/-- Exact finite-size inequality on each of the two length scales. -/
def Constraint (L m : ℕ) (F : ℝ) : Prop :=
  ((L - m : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * (1 - F)

omit [NeZero L] in
theorem Constraint.scale (h : Constraint L m F) :
    (1 - Real.sqrt (1 - F)) * L ≤ (m : ℝ) := by
  have hs : (L : ℝ) - m ≤ ((L - m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact_mod_cast (show L ≤ L - m + m by omega)
  have hr := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at hr
  linarith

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
theorem Constraint.perfect (h : Constraint L m 1) : L ≤ m := by
  have he := h.scale
  simp only [sub_self, Real.sqrt_zero, sub_zero, one_mul] at he
  exact_mod_cast he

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
