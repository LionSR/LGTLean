/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutantNet
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The net of the invariant local operators

Let `𝔄` be a net of local algebras and `M` a set of operators, for example the gauge transformations
at the vertices of a lattice. The local operators that commute with the operators of `M` form a net
of local algebras (`ManyBody.LocalNet.invariantNet`). If the regions of `𝔄` are commutants and `M`
is closed under the adjoint, the regions of the new net are commutants
(`ManyBody.LocalNet.IsCommutantNet.invariantNet`), so that its operators generate a C*-algebra
(`ManyBody.LocalNet.starQuasiLocal`). This algebra carries the order in which the positive elements
are the `X* X`.

The elements of `M` need not be local. The operators of the new C*-algebra are limits of local
operators that commute with `M`, not only operators that commute with `M` and are limits of local
ones.

The file mentions no gauge theory; it moves to QICLean with `ManyBody.LocalNet`.
-/

noncomputable section

namespace ManyBody

namespace LocalNet

section Net

variable {𝕜 V 𝒜 : Type*} [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]

/-- **The net of the local operators that commute with the operators of `M`.** -/
def invariantNet (𝔄 : LocalNet 𝕜 V 𝒜) (M : Set 𝒜) : LocalNet 𝕜 V 𝒜 where
  region Y := 𝔄.region Y ⊓ Subalgebra.centralizer 𝕜 M
  mono _ _ h := inf_le_inf_right _ (𝔄.mono h)
  commute_of_disjoint _ _ h _ hA _ hB := 𝔄.commute_of_disjoint h hA.1 hB.1

variable {𝔄 : LocalNet 𝕜 V 𝒜} {M : Set 𝒜} {Y : Finset V} {A : 𝒜}

theorem mem_invariantNet_region :
    A ∈ (𝔄.invariantNet M).region Y ↔ A ∈ 𝔄.region Y ∧ ∀ C ∈ M, Commute C A :=
  Algebra.mem_inf.trans (and_congr_right fun _ ↦ Subalgebra.mem_centralizer_iff 𝕜)

end Net

variable {V 𝒜 : Type*} [CStarAlgebra 𝒜] {𝔄 : LocalNet ℂ V 𝒜} {M : Set 𝒜}

/-- **The regions of the invariant operators are commutants**, if those of the net are and `M` is
closed under the adjoint. -/
theorem IsCommutantNet.invariantNet (h : 𝔄.IsCommutantNet) (hM : ∀ C ∈ M, star C ∈ M) :
    (𝔄.invariantNet M).IsCommutantNet where
  star_mem Y A hA := by
    rw [mem_invariantNet_region] at hA ⊢
    exact ⟨h.star_mem hA.1, fun C hC ↦ by simpa using (hA.2 _ (hM C hC)).star_star⟩
  mem_of_commute Y A hA := mem_invariantNet_region.2
    ⟨h.mem_of_commute fun C hC ↦ hA C fun B hB ↦ hC B (mem_invariantNet_region.1 hB).1,
      fun C hC ↦ hA C fun _ hB ↦ (mem_invariantNet_region.1 hB).2 C hC⟩

/-- The order of the C*-algebra of the local operators: the positive elements are the `X* X`. -/
instance (priority := high) (h : 𝔄.IsCommutantNet) : PartialOrder (starQuasiLocal h) :=
  CStarAlgebra.spectralOrder _

instance (priority := high) (h : 𝔄.IsCommutantNet) : StarOrderedRing (starQuasiLocal h) :=
  CStarAlgebra.spectralOrderedRing _

end LocalNet

end ManyBody

end
