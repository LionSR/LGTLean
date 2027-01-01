/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.Reduction.BoxEntropyBasis

/-!
# The entropy of a set of links does not depend on the eigenbasis of a link

A square-summable state of the pure theory of a compact gauge group is given by its coefficients in
an orthonormal basis `b` of the matrix-coefficient functions on the group, one factor for every
link. If `b'` is another basis that is orthonormal for the same inner product, a state has
coefficients `Ω` in the one and `Ω'` in the other. They describe the same state if the two vectors
have the same inner products with all matrix-coefficient functions `x` of the links. Then

`S_Ω(A) = S_Ω'(A)`

for every set `A` of links (`LGT.YangMills.configEntropy_eq_of_basis`). So the entropies in the
statements on compact gauge groups are those of the state in the tensor product of the spaces
`L²(G)` of the links, and the eigenbasis of the electric energy is a tool of the proof. Two bases as
in `LGT.YangMills.IsLinkBasis`, for the same normalized Haar measure, satisfy the assumption
(`LGT.YangMills.IsLinkBasis.configEntropy_eq`).
-/

open ManyBody MeasureTheory LGT.BoxEntropy
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ κ' : Type*} {b : Module.Basis κ ℂ (Space D)} {b' : Module.Basis κ' ℂ (Space D)}
  {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- The coefficients of the one product basis in the other. -/
theorem repr_configBasis_configBasis (k' : E → κ') (k : E → κ) :
    (configBasis b V E).repr (configBasis b' V E k') k = ∏ e, b.repr (b' (k' e)) (k e) := by
  rw [configBasis_apply, configBasis, Module.Basis.repr_reindex_apply, pureBasis, pureBasis,
    productBasis_apply, productBasis]
  change ((Basis.piTensorProduct _).tensorProduct (Basis.piTensorProduct _)).repr _ (_, k) = _
  rw [Module.Basis.tensorProduct_repr_tmul_apply, Basis.piTensorProduct_repr_tprod_apply,
    ← Basis.piTensorProduct_apply (noMatterBasis V), Module.Basis.repr_self, smul_eq_mul]
  have h1 : ((Equiv.uniqueProd (E → κ) (V → Unit)).symm k).1 = default := Subsingleton.elim _ _
  simp

private theorem configEntropy_le_of_basis (hbb : basisInner b' = basisInner b)
    {Ω : ConfigL2 E κ} {Ω' : ConfigL2 E κ'}
    (h : ∀ x, ⟪toL2 (configBasis b' V E) x, Ω'⟫_ℂ = ⟪toL2 (configBasis b V E) x, Ω⟫_ℂ)
    (A : Finset E) : configEntropy Ω' A ≤ configEntropy Ω A := by
  classical
  refine configEntropy_le_of_change (r := fun l j ↦ star (b.repr (b' l) j))
    (S := fun l ↦ (b.repr (b' l)).support) (fun s l l' hl hl' ↦ ?_) (fun s k' hs ↦ ?_) A
  · have h1 := basisInner_basis b' l l'
    rw [hbb, basisInner_eq_sum b hl] at h1
    rw [Finset.sum_coe_sort s fun j ↦ star (b.repr (b' l) j) * star (star (b.repr (b' l') j))]
    simp only [star_star]
    exact h1
  · have h1 := h (configBasis b' V E k')
    rw [toL2_basis_eq_ketL2, inner_ketL2, lp.inner_eq_tsum] at h1
    rw [h1, tsum_eq_sum (s := Fintype.piFinset fun _ : E ↦ s) fun k hk ↦ ?_]
    · refine (Finset.sum_bij' (fun (x : E → s) _ e ↦ (x e : κ))
        (fun k hk e ↦ ⟨k e, Fintype.mem_piFinset.1 hk e⟩)
        (fun x _ ↦ Fintype.mem_piFinset.2 fun e ↦ (x e).property) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun x _ ↦ ?_).symm
      rw [toL2_apply, repr_configBasis_configBasis, RCLike.inner_apply, map_prod, mul_comm]
      simp only [starRingEnd_apply]
    · obtain ⟨e, he⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 hk)
      have h2 : ∏ e, b.repr (b' (k' e)) (k e) = 0 := Finset.prod_eq_zero (Finset.mem_univ e)
        (Finsupp.notMem_support_iff.1 fun h2 ↦ he (hs e h2))
      rw [toL2_apply, repr_configBasis_configBasis, h2, inner_zero_left]

/-- **The entropy of a set of links does not depend on the basis of a link.** Let `b` and `b'` be
bases of the matrix-coefficient functions that are orthonormal for the same inner product, and let
`Ω` and `Ω'` be the coefficients of the same state in the two product bases: they have the same
inner products with all matrix-coefficient functions of the links. Then the entropies of every set
of links agree, as numbers in `[0, ∞]`. -/
theorem configEntropy_eq_of_basis (hbb : basisInner b' = basisInner b)
    {Ω : ConfigL2 E κ} {Ω' : ConfigL2 E κ'}
    (h : ∀ x, ⟪toL2 (configBasis b' V E) x, Ω'⟫_ℂ = ⟪toL2 (configBasis b V E) x, Ω⟫_ℂ)
    (A : Finset E) : configEntropy Ω' A = configEntropy Ω A :=
  (configEntropy_le_of_basis hbb h A).antisymm
    (configEntropy_le_of_basis hbb.symm (fun x ↦ (h x).symm) A)

/-- **The entropy is the same for all eigenbases of the electric energy of a link.** -/
theorem IsLinkBasis.configEntropy_eq [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {μ : Measure G}
    [IsProbabilityMeasure μ] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {T' : ι' → lieAlgebra D} {ev : κ → ℝ} {ev' : κ' → ℝ} {o : κ} {o' : κ'}
    {c c' : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) (hb' : IsLinkBasis μ hD hU T' b' ev' o' c')
    {Ω : ConfigL2 E κ} {Ω' : ConfigL2 E κ'}
    (h : ∀ x, ⟪toL2 (configBasis b' V E) x, Ω'⟫_ℂ = ⟪toL2 (configBasis b V E) x, Ω⟫_ℂ)
    (A : Finset E) : configEntropy Ω' A = configEntropy Ω A :=
  configEntropy_eq_of_basis (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    rw [← hb.haarInner_eq, ← hb'.haarInner_eq]) h A

end YangMills

end LGT

end
