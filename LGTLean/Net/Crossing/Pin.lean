/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support

/-!
# Projections that fix the state of a region

Consider a finite system with sites `V`, and let `D` be a region. An orthogonal projection `P` on
`D` of the form `|ψ⟩⟨ψ| ⊗ 1`, with `ψ` a pure state of `D`, removes `D` from the support of every
operator: if `A` acts on a region `S`, then

    P A P = Y P    for some operator Y on S \ D.

The structure `IsPin X D P` records this property, together with the fact that `P` is a projection
on `D`. Consequently, if `A` acts on `S` and `B` on `T` with `S ∩ T ⊆ D`, the compressions `P A P`
and `P B P` commute, although `A` and `B` need not. The property is preserved by conjugation with
a unitary on `D`.

## Main definitions

* `ManyBody.Crossing.IsPin`.

## Main results

* `ManyBody.Crossing.IsPin.commute`: the compressions commute.
* `ManyBody.Crossing.IsPin.conjugate`: invariance under unitaries on `D`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S T : Finset V}
  {P U A B : Matrix (Config X) (Config X) ℂ}

/-- `P` is an orthogonal projection on the region `D` such that, for every operator `A` on a
region `S`, `P A P = Y P` with an operator `Y` on `S \ D`. Projections onto a pure state of `D`
have this property. -/
structure IsPin (X : V → Type*) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (D : Finset V) (P : Matrix (Config X) (Config X) ℂ) : Prop where
  /-- `P` is an orthogonal projection. -/
  proj : IsStarProjection P
  /-- `P` acts on the sites of `D` only. -/
  mem : P ∈ supportedOperators X D
  /-- The compression by `P` of an operator on `S` is `P` times an operator on `S \ D`. -/
  compress : ∀ S, ∀ A ∈ supportedOperators X S,
    ∃ Y ∈ supportedOperators X (S \ D), P * A * P = Y * P

/-- If `P` is a pinning projection for `D`, and `A`, `B` act on regions `S`, `T` with `S ∩ T ⊆ D`,
then `P A P` and `P B P` commute. -/
theorem IsPin.commute (h : IsPin X D P) (hA : A ∈ supportedOperators X S)
    (hB : B ∈ supportedOperators X T) (hST : S ∩ T ⊆ D) :
    Commute (P * A * P) (P * B * P) := by
  obtain ⟨Y, hY, hy⟩ := h.compress S A hA
  obtain ⟨Z, hZ, hz⟩ := h.compress T B hB
  have hd : Disjoint (S \ D) (T \ D) := by
    refine disjoint_left.2 fun i hi hi' ↦ (mem_sdiff.1 hi).2 (hST ?_)
    exact mem_inter.2 ⟨(mem_sdiff.1 hi).1, (mem_sdiff.1 hi').1⟩
  have h1 := commute_of_mem_supportedOperators_of_disjoint hY hZ hd
  have h2 := commute_of_mem_supportedOperators_of_disjoint hY h.mem sdiff_disjoint
  have h3 := commute_of_mem_supportedOperators_of_disjoint h.mem hZ disjoint_sdiff
  rw [hy, hz]
  exact (h1.mul_right h2).mul_left (h3.mul_right (Commute.refl P))

private theorem remove_conjugation (h : IsPin X D P) (hU : U ∈ supportedOperators X D)
    (hA : A ∈ supportedOperators X S) :
    ∃ Y ∈ supportedOperators X (S \ D),
      U * P * star U * A * (U * P * star U) = Y * (U * P * star U) := by
  have h1 := supportedOperators_mono (subset_union_right (s₁ := S)) hU
  have h2 := supportedOperators_mono (subset_union_left (s₂ := D)) hA
  obtain ⟨Y, hY, he⟩ := h.compress (S ∪ D) _ (mul_mem (mul_mem (star_mem h1) h2) h1)
  rw [union_sdiff_right] at hY
  have hc := commute_of_mem_supportedOperators_of_disjoint hY hU sdiff_disjoint
  refine ⟨Y, hY, ?_⟩
  calc
    _ = U * (P * (star U * A * U) * P) * star U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he, ← Matrix.mul_assoc, ← hc.eq]; simp only [Matrix.mul_assoc]

/-- If `P` is a pinning projection for `D` and `U` is a unitary on `D`, then `U P U*` is one. -/
theorem IsPin.conjugate (h : IsPin X D P) (hU : U ∈ supportedOperators X D)
    (hu : U ∈ unitary (Matrix (Config X) (Config X) ℂ)) : IsPin X D (U * P * star U) := by
  refine ⟨⟨?_, ?_⟩, mul_mem (mul_mem hU h.mem) (star_mem hU),
    fun _ _ hA ↦ remove_conjugation h hU hA⟩
  · rw [IsIdempotentElem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (star U) U,
      Unitary.star_mul_self_of_mem hu, Matrix.mul_one, Matrix.mul_assoc U P P,
      h.proj.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_mul, star_mul, star_star, h.proj.isSelfAdjoint.star_eq,
      Matrix.mul_assoc]

end ManyBody.Crossing

end
