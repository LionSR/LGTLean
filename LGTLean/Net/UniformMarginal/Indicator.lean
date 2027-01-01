/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Transition

/-!
# Counting overlaps of fibres of an indicator vector

For a superposition of distinct basis states with all coefficients one,
a uniform marginal forces every local label to occur and rules out any
collision on the complementary coordinates.

The finite tensor product arguments belong in QICLean.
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
/-- The unnormalized sum of the basis vectors with the indicated property. -/
def indicatorWave {α : Type*} (P : α → Prop) (x : α) : ℂ := if P x then 1 else 0

theorem indicatorWave_ne_zero {α : Type*} {P : α → Prop} {x : α} :
    indicatorWave P x ≠ 0 ↔ P x := by
  classical
  simp [indicatorWave]

variable {P : Config X → Prop}

omit [∀ v, DecidableEq (X v)] in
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
