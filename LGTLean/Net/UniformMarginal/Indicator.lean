/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Transition

/-!
# Sums of basis vectors with a uniform marginal

Let `V` be a finite set of sites with product basis `Config X`, let `P` be a property of
configurations, and let `indicatorWave P` be the unnormalized sum of the basis vectors with this
property. Let `D` be a set of sites. The entry at `(a, b)` of the partial trace of this state onto
`D` is the number of configurations `c` of the other sites for which both `(a, c)` and `(b, c)`
have the property `P`.

Suppose that the marginal on `D` is uniform, a multiple of the identity
(`UniformMarginal X D (indicatorWave P)`). Then

* two configurations with the property `P` that agree outside `D` are equal;
* if `P` holds for at least one configuration, then every configuration of `D` is the restriction
  of a configuration with the property `P`.

## Main definitions

* `ManyBody.indicatorWave`.

## Main results

* `ManyBody.UniformMarginal.no_collision`, `ManyBody.UniformMarginal.full_support`: the two
  statements above.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {u v : Config X → ℂ}

local notation "𝓚" => EuclideanSpace ℂ (Config X)

open scoped Classical in
/-- The unnormalized sum of the basis vectors with the property `P`: the function with value one
where `P` holds and zero elsewhere. -/
def indicatorWave {α : Type*} (P : α → Prop) (x : α) : ℂ := if P x then 1 else 0

/-- The indicator vector is nonzero at `x` exactly when `P x` holds. -/
theorem indicatorWave_ne_zero {α : Type*} {P : α → Prop} {x : α} :
    indicatorWave P x ≠ 0 ↔ P x := by
  classical
  simp [indicatorWave]

variable {P : Config X → Prop}

omit [∀ v, DecidableEq (X v)] in
/-- The entry at `(a, b)` of the partial trace onto `D` of the state `indicatorWave P` is nonzero
exactly when for some configuration `c` of the other sites both `(a, c)` and `(b, c)` have the
property `P`. -/
theorem indicatorWave_entry {a b : RegionConfig X D} :
    regionMatrix (vecMulVec (indicatorWave P) (star (indicatorWave P))) D a b ≠ 0 ↔
      ∃ c : ComplConfig X D, P ((cutEquiv X D).symm (a, c)) ∧
        P ((cutEquiv X D).symm (b, c)) := by
  classical
  let R := fun c : ComplConfig X D ↦ P ((cutEquiv X D).symm (a, c)) ∧
    P ((cutEquiv X D).symm (b, c))
  have h : regionMatrix (vecMulVec (indicatorWave P) (star (indicatorWave P))) D a b =
      ((univ.filter R).card : ℂ) := by
    rw [regionMatrix_apply, ← sum_boole (R := ℂ) (s := univ) (p := R)]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [vecMulVec_apply, Pi.star_apply, R, indicatorWave]
    split_ifs <;> simp_all
  rw [h, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty, R]

/-- If the indicator vector of `P` has a uniform marginal on `D`, then two configurations with the
property `P` that agree outside `D` are equal. -/
theorem UniformMarginal.no_collision (h : UniformMarginal X D (indicatorWave P))
    {x y : Config X} (hx : P x) (hy : P y) (he : ∀ v ∉ D, x v = y v) : x = y := by
  have hc : (cutEquiv X D x).2 = (cutEquiv X D y).2 := cutEquiv_snd_eq_iff.2 he
  apply (cutEquiv X D).injective
  refine Prod.ext (Classical.byContradiction fun hn ↦ ?_) hc
  refine indicatorWave_entry.2 ?_ (h.eq_zero hn)
  refine ⟨(cutEquiv X D x).2, ?_, ?_⟩
  · simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using hx
  rw [hc, Prod.mk.eta, Equiv.symm_apply_apply]
  exact hy

/-- If the indicator vector of `P` has a uniform marginal on `D` and `P` holds for some
configuration, then every configuration of `D` extends to a configuration with the property `P`. -/
theorem UniformMarginal.full_support (h : UniformMarginal X D (indicatorWave P))
    {x : Config X} (hx : P x) (a : RegionConfig X D) :
    ∃ y : Config X, P y ∧ (cutEquiv X D y).1 = a := by
  have hp : P ((cutEquiv X D).symm (cutEquiv X D x)) := by rwa [Equiv.symm_apply_apply]
  have hz := indicatorWave_entry (P := P) (a := (cutEquiv X D x).1)
    (b := (cutEquiv X D x).1) |>.2 ⟨(cutEquiv X D x).2, hp, hp⟩
  rw [h.diagonal _ a] at hz
  obtain ⟨c, hc, -⟩ := indicatorWave_entry.1 hz
  exact ⟨_, hc, by simp⟩

end ManyBody

end
