/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CasimirFactors

/-!
# Integer arithmetic for the factors

The formulas for the cleared entries are integral polynomials in
the occupations. They commute with any ring homomorphism.
In particular a whole column can be computed in the integers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

section Arithmetic

variable (r x y : Fin 3 → R) (t : R)

theorem map_volume : f (volume r) = volume (f ∘ r) := by
  simp only [volume, Function.comp_apply, map_mul]

theorem map_near : f (near r x y) = near (f ∘ r) (f ∘ x) (f ∘ y) := by
  simp only [near, Function.comp_apply, map_add, map_sub, map_mul, map_one]

theorem map_stay : f (stay r x y t) = stay (f ∘ r) (f ∘ x) (f ∘ y) (f t) := by
  simp only [stay, minorStay, perimeter, Function.comp_apply, map_add, map_sub, map_mul, map_one,
    map_ofNat, map_volume]

theorem map_drift : f (drift r x) = drift (f ∘ r) (f ∘ x) := by
  simp only [drift, Function.comp_apply, map_add, map_sub, map_mul, map_one]

theorem map_counts_succ : f ∘ (x + 1) = f ∘ x + 1 := by
  funext i
  simp

theorem map_counts_pred : f ∘ (x - 1) = f ∘ x - 1 := by
  funext i
  simp

end Arithmetic

variable (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

theorem map_counts : f ∘ counts x = counts x := by
  funext i
  simp [counts]

theorem map_rates : f ∘ rates s x y t = rates s x y t := by
  funext i
  fin_cases i <;> cases s <;> simp [rates, factors, counts, map_ofNat]

theorem map_denominator : f (denominator s x y t) = denominator s x y t := by
  rw [denominator, map_volume, map_rates, denominator]

theorem map_center : f (center s x y t) = center s x y t := by
  cases s <;>
    simp only [center, Bool.false_eq_true, ite_true, ite_false, activeCenter, passiveCenter,
      map_add, map_one, map_mul, map_near, map_stay, map_volume, map_counts_succ, map_counts,
      map_rates, map_natCast]

theorem map_adjacent : f (adjacent s x y t) = adjacent s x y t := by
  cases s <;>
    simp only [adjacent, Bool.false_eq_true, ite_true, ite_false, activeNear, passiveNear,
      map_near, map_volume, map_counts_succ, map_counts_pred, map_counts, map_rates,
      map_add, map_one, map_sub, map_mul, map_natCast, map_drift]

theorem map_firstEntry : f (firstEntry s x y t) = firstEntry s x y t := by
  rw [firstEntry, map_mul, map_adjacent, map_volume, map_counts, firstEntry]

theorem map_secondSize : f (secondSize x) = secondSize x := by
  rw [secondSize, map_mul, map_volume, map_volume, map_counts, map_counts, secondSize]

end LGT.SU3Vertex.LoopChart

end
