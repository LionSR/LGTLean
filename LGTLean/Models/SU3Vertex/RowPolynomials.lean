/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SymmetricRow

/-!
# Compiling label data to two cubics and two affine functions

The symmetric formula leaves just seven integer constants
and the length. There is no per-site dependence on a
three-by-three array or a permutation.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

/-- A monic cubic with zero constant term. -/
structure VolumeCubic where
  linear : ℤ
  quadratic : ℤ
deriving Repr

def compileVolume (x : Fin 3 → ℕ) :=
  (⟨second (counts x), perimeter (counts x)⟩ : VolumeCubic)

def VolumeCubic.eval (x : VolumeCubic) (i : ℕ) :=
  (i : ℤ) * (i * (i + x.quadratic) + x.linear)

theorem counts_rise {R : Type*} [CommRing R] (x : Fin 3 → ℕ) (i : ℕ) :
    (counts (rise x i) : Fin 3 → R) = counts x + fun _ ↦ (i : R) := by
  funext j
  simp [counts, rise]

theorem counts_rise_sub {R : Type*} [CommRing R] (x : Fin 3 → ℕ) {i n : ℕ} (hi : i ≤ n) :
    (counts (rise x (n - i)) : Fin 3 → R) = counts (rise x n) - fun _ ↦ (i : R) := by
  rw [counts_rise, counts_rise, Nat.cast_sub hi]
  funext j
  simp [add_sub_assoc]

theorem eval_volume (x : Fin 3 → ℕ) (hx : ∃ k, x k = 0) (i : ℕ) :
    (compileVolume x).eval i = volume (counts (rise x i)) := by
  obtain ⟨k, hk⟩ := hx
  rw [counts_rise, volume_shift, volume_zero _ hk, zero_add]
  rfl

theorem affine_left (x y : Fin 3 → ℕ) (t : ℕ) {n i : ℕ} (hi : i ≤ n) :
    edgeNear (rise x i) (rise y (n - i)) t =
      intercept (counts x) (counts (rise y n)) (t : ℤ) -
      decrement (counts x) (counts (rise y n)) (t : ℤ) * i -
      volume (counts (rise x i)) + 2 * volume (counts (rise y (n - i))) := by
  rw [edgeNear_symmetric, counts_rise_sub y hi, counts_rise x i, intercept_shift]

theorem affine_right (x y : Fin 3 → ℕ) (t : ℕ) {n i : ℕ} (hi : i ≤ n) :
    edgeNear (rise y (n - i)) (rise x i) t =
      intercept (counts (rise y n)) (counts x) (t : ℤ) +
      decrement (counts x) (counts (rise y n)) (t : ℤ) * i -
      volume (counts (rise y (n - i))) + 2 * volume (counts (rise x i)) := by
  have h := intercept_shift (counts (rise y n)) (counts x) (t : ℤ) (-(i : ℤ))
  have h₁ : counts (rise y n) + (fun _ ↦ -(i : ℤ)) = counts (rise y (n - i)) := by
    rw [counts_rise_sub y hi]; rfl
  have h₂ : counts x - (fun _ ↦ -(i : ℤ)) = counts (rise x i) := by
    rw [counts_rise]
    funext j
    simp
  rw [h₁, h₂, decrement_symm, mul_neg, sub_neg_eq_add] at h
  rw [edgeNear_symmetric, h]

end LGT.SU3Vertex.LoopChart

end
