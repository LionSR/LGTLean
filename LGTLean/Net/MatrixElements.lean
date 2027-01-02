/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint

/-!
# Operators whose matrix elements vanish off a relation

For a basis `b` indexed by `X` and a relation `r` on `X`, `ManyBody.ElementsIn b r A` says that the
matrix element `⟨x| A |x'⟩` vanishes unless `r x x'`. Selection rules are statements of this form:
`r x x'` may say that `x` and `x'` have the same value of a conserved quantity, or that the values
differ by a given amount. The property passes to linear combinations, and to products when the
relations compose.

## Main definitions

* `ManyBody.ElementsIn`.

## Main results

* `ManyBody.ElementsIn.mul`, `ManyBody.ElementsIn.sum`.
-/

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}

variable (b) in
/-- **The matrix elements of `A` vanish off the relation `r`.** -/
def ElementsIn (r : X → X → Prop) (A : Module.End ℂ M) : Prop :=
  ∀ x x', b.repr (A (b x')) x ≠ 0 → r x x'

namespace ElementsIn

variable {r r' r'' : X → X → Prop} {A B : Module.End ℂ M}

/-- The property passes to a larger relation. -/
theorem mono (hA : ElementsIn b r A) (h : ∀ x x', r x x' → r' x x') : ElementsIn b r' A :=
  fun x x' hx ↦ h x x' (hA x x' hx)

theorem zero : ElementsIn b r (0 : Module.End ℂ M) := fun x x' hx ↦ by simp at hx

theorem one (h : ∀ x, r x x) : ElementsIn b r (1 : Module.End ℂ M) := fun x x' hx ↦ by
  rw [one_apply_eq_self, b.repr_self] at hx
  by_cases h1 : x = x'
  · rw [h1]
    exact h x'
  · exact absurd (Finsupp.single_eq_of_ne h1) hx

/-- If the matrix elements of `A` vanish off `r`, those of `B` vanish off `r'`, and `r x y` and
`r' y z` imply `r'' x z`, then the matrix elements of `A B` vanish off `r''`. -/
theorem mul (h : ∀ x y z, r x y → r' y z → r'' x z) (hA : ElementsIn b r A)
    (hB : ElementsIn b r' B) : ElementsIn b r'' (A * B) := fun x x' hx ↦ by
  rw [mul_apply_eq_comp, ← b.linearCombination_repr (B (b x')), Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_sum, Finsupp.finsetSum_apply] at hx
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [map_smul, map_smul, Finsupp.smul_apply] at hy
  exact h x y x' (hA x y (right_ne_zero_of_smul hy)) (hB y x' (left_ne_zero_of_smul hy))

theorem smul (c : ℂ) (hA : ElementsIn b r A) : ElementsIn b r (c • A) := fun x x' hx ↦ by
  rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply] at hx
  exact hA x x' (right_ne_zero_of_smul hx)

theorem add (hA : ElementsIn b r A) (hB : ElementsIn b r B) : ElementsIn b r (A + B) :=
  fun x x' hx ↦ by
    rw [LinearMap.add_apply, map_add, Finsupp.add_apply] at hx
    by_cases h : b.repr (A (b x')) x = 0
    · rw [h, zero_add] at hx
      exact hB x x' hx
    · exact hA x x' h

/-- The property passes to finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M}
    (hA : ∀ i ∈ s, ElementsIn b r (A i)) : ElementsIn b r (∑ i ∈ s, A i) := fun x x' hx ↦ by
  rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at hx
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact hA i hi x x' h

end ElementsIn

end ManyBody
