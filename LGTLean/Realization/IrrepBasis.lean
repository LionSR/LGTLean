/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentationLinkBasis
import LGTLean.Realization.RepresentativeFunctionsFourier

/-!
# The representation basis of the representative functions, by its values

Let `D` be a faithful continuous unitary matrix representation of a compact group `G` and `D^J` the
irreducible representations of `G`. The basis `√(d_J) conj D^J_{ac}` of the representative functions
of `D` is `LGT.RepFunctions.repBasis`. The predicate `LGT.RepFunctions.IsIrrepBasis` contains only
the values of its functions, so that later statements do not depend on the measure and on the
properties of `D` from which the basis is constructed.

* `LGT.RepFunctions.isIrrepBasis_repBasis`: the basis `repBasis` has the property.
* `LGT.RepFunctions.IsIrrepBasis.leftHom_apply`, `LGT.RepFunctions.IsIrrepBasis.rightHom_apply`: the
  left translations act on the index `a` by `D^J` and the right translations on `c` by its complex
  conjugate.

Except for the notation the file mentions no gauge theory; it belongs in QICLean, with the
Peter–Weyl theorem.
-/

open Matrix ManyBody MeasureTheory Module LGT.CompactGroup

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hD : Continuous D)
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

/-- **The representation basis**: the functions `√(d_J) conj D^J_{ac}`. -/
structure IsIrrepBasis (b : Basis (Σ J, d J × d J) ℂ (Space D)) : Prop where
  val_eq : ∀ J a c g, (b ⟨J, a, c⟩).val g = sqrtDim d J * star (R.rep J g a c)

/-- **The representation basis exists**: it is `LGT.RepFunctions.repBasis`. -/
theorem isIrrepBasis_repBasis (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hinj : Function.Injective D) :
    IsIrrepBasis R (repBasis μ hD R hU hinj) where
  val_eq J a c g := by
    rw [repBasis_apply]
    exact repFun_apply μ hD R hU hinj ⟨J, a, c⟩ g

variable {R}

/-- **The left translations** act on the first index by `D^J`. -/
theorem IsIrrepBasis.leftHom_apply {b : Basis (Σ J, d J × d J) ℂ (Space D)} (hb : IsIrrepBasis R b)
    (h : G) (J : ι) (a c : d J) :
    leftHom D h (b ⟨J, a, c⟩) = ∑ a', R.rep J h a' a • b ⟨J, a', c⟩ := ext fun g ↦ by
  change (b ⟨J, a, c⟩).val (h⁻¹ * g) = _
  rw [hb.val_eq, map_mul, Matrix.mul_apply, star_sum, sum_smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have h1 : star (R.rep J h⁻¹ a a') = R.rep J h a' a := R.star_rep_inv J h a a'
  rw [star_mul', hb.val_eq, h1]
  ring

/-- **The right translations** act on the second index by the complex conjugate of `D^J`. -/
theorem IsIrrepBasis.rightHom_apply {b : Basis (Σ J, d J × d J) ℂ (Space D)}
    (hb : IsIrrepBasis R b) (h : G) (J : ι) (a c : d J) :
    rightHom D h (b ⟨J, a, c⟩) = ∑ c', star (R.rep J h c' c) • b ⟨J, a, c'⟩ := ext fun g ↦ by
  change (b ⟨J, a, c⟩).val (g * h) = _
  rw [hb.val_eq, map_mul, Matrix.mul_apply, star_sum, sum_smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [star_mul', hb.val_eq]
  ring

end RepFunctions

end LGT

end
