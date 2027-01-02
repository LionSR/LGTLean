/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BasisPin
import LGTLean.Net.RegisterStates

/-!
# States that are pure on a region

Consider a finite system with sites `V` and a region `D`. A pinning projection for `D`
(`ManyBody.Crossing.IsPin`) is a projection `P` on `D` such that `P A P = Y P` with `Y` on `S \ D`
for every operator `A` on a region `S`; the projection onto a pure state of `D` is an example. A
vector `w` is `Pinned X D w` if some pinning projection for `D` fixes it. This holds for every
product vector

    w(x) = f(x on D) g(x off D),

with arbitrary `f` and `g`, hence for a product over the sites. The property is preserved by every
operator on a region disjoint from `D`, unitary or not, and by the unitaries on `D`.

For a product vector one takes a unitary on `D` whose column at a basis configuration is
proportional to `f`, and conjugates the projection onto that configuration.

## Main definitions

* `ManyBody.Crossing.Pinned`.

## Main results

* `ManyBody.Crossing.pinned_of_tensor`, `ManyBody.Crossing.pinned_product`: product vectors.
* `ManyBody.Crossing.Pinned.outside`, `ManyBody.Crossing.Pinned.inside`: invariance.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S T : Finset V}
  {P U A B : Matrix (Config X) (Config X) ℂ}
  {w : Config X → ℂ}

/-- Some pinning projection for the region `D` fixes the vector `w`. -/
def Pinned (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (D : Finset V) (w : Config X → ℂ) : Prop :=
  ∃ P, IsPin X D P ∧ P *ᵥ w = w

/-- If `w` is fixed by a pinning projection for `D` and `A` acts on a region disjoint from `D`,
then `A w` is fixed by one. -/
theorem Pinned.outside (h : Pinned X D w) (hA : A ∈ supportedOperators X S)
    (hd : Disjoint D S) : Pinned X D (A *ᵥ w) := by
  obtain ⟨P, hp, hw⟩ := h
  have hc := commute_of_mem_supportedOperators_of_disjoint hp.mem hA hd
  exact ⟨P, hp, by rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hw]⟩

/-- If `w` is fixed by a pinning projection for `D` and `U` is a unitary on `D`, then `U w` is
fixed by one. -/
theorem Pinned.inside (h : Pinned X D w) (hU : U ∈ supportedOperators X D)
    (hu : U ∈ unitary (Matrix (Config X) (Config X) ℂ)) : Pinned X D (U *ᵥ w) := by
  obtain ⟨P, hp, hw⟩ := h
  refine ⟨_, hp.conjugate hU hu, ?_⟩
  rw [mulVec_mulVec, Matrix.mul_assoc _ (star U), Unitary.star_mul_self_of_mem hu, Matrix.mul_one,
    ← mulVec_mulVec, hw]

private def tensorAt (D : Finset V) (f : RegionConfig X D → ℂ) (g : ComplConfig X D → ℂ) :
    Config X → ℂ := fun x ↦ f (cutEquiv X D x).1 * g (cutEquiv X D x).2

private theorem place_tensorAt (C : Matrix (RegionConfig X D) (RegionConfig X D) ℂ)
    (f : RegionConfig X D → ℂ) (g : ComplConfig X D → ℂ) :
    place D C *ᵥ tensorAt D f g = tensorAt D (C *ᵥ f) g := by
  funext x
  rw [place_mulVec_apply, tensorAt, mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [tensorAt, Equiv.apply_symm_apply, mul_assoc]
  rfl

variable [∀ v, Nonempty (X v)]

/-- A product `f(x on D) g(x off D)` of two arbitrary functions is fixed by a pinning projection
for `D`. -/
theorem pinned_of_tensor (D : Finset V) (f : RegionConfig X D → ℂ) (g : ComplConfig X D → ℂ) :
    Pinned X D (fun x ↦ f (fun i ↦ x i) * g (fun i ↦ x i)) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (RegionConfig X D))
  obtain ⟨B, hB, z, hz⟩ := Registers.unitary_column a f
  change Pinned X D (tensorAt D f g)
  rw [← hz, ← place_tensorAt]
  refine Pinned.inside ?_ (place_mem_supportedOperators _) (place_mem_unitaryGroup_iff.2 hB)
  refine ⟨_, basisPin_isPin a, ?_⟩
  funext x
  rw [basisPin, SpectralFlow.labelTest, mulVec_diagonal]
  change (if (cutEquiv X D x).1 = a then (1 : ℂ) else 0) * _ = _
  by_cases h : (cutEquiv X D x).1 = a
  · rw [ite_eq_left h, one_mul]
  · simp only [tensorAt, ite_eq_right h, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, zero_mul]

/-- A product over the sites, `∏ i, p i (x i)`, is fixed by a pinning projection for every
region. -/
theorem pinned_product (D : Finset V) (p : ∀ v, X v → ℂ) :
    Pinned X D (fun x ↦ ∏ i, p i (x i)) := by
  have h := pinned_of_tensor (X := X) D (fun u ↦ ∏ i : {j // j ∈ D}, p i (u i))
    (fun v ↦ ∏ i : {j // j ∉ D}, p i (v i))
  convert h using 1
  funext x
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∈ D) (fun v ↦ p v (x v))]
  congr 2
  ext i
  simp

end ManyBody.Crossing

end
