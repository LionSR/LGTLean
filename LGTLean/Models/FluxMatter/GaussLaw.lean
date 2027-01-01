/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.MatterElimination

/-!
# The Gauss law of the `U(1)` theory with hard-core matter

For integer flux the Gauss law at a vertex `v` is an equation between operators applied to a
state: the flux leaving `v`, minus the flux entering it, plus the background charge, equals the
occupation of `v`. The states in the range of the map `W'` of the elimination of matter satisfy
it at every vertex, and over a field of characteristic zero every state that satisfies it at every
vertex is in the range of `W'`: the range of `W'` is exactly the physical subspace.

Source: Zohar and Cirac, arXiv:1905.00652v2, `Gdef` and `GaussG`, lines 299–326:
`G(x) = D(x) + s(x)` with `D(x) = Σ_i (E(x, i) - E(x - e_i, i))`, and `G(x) |ψ⟩ = n(x) |ψ⟩`.

## Main definitions

* `LGT.FluxMatter.gaussOp` — the Gauss-law operator `G(v) - n(v)` of a vertex.

## Main results

* `LGT.FluxMatter.gaussOp_comp_embedFlux` — the Gauss law holds on the range of `W'`.
* `LGT.FluxMatter.mem_range_embedFlux_of_gaussLaw` — **conversely, every state on which the Gauss
  law holds is in the range of `W'`**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- The Gauss-law operator `G(v) - n(v)` of the vertex `v`: the flux leaving `v`, minus the flux
entering it, plus the background charge, minus the occupation. Source: arXiv:1905.00652v2,
`Gdef`, `GaussG`. -/
def gaussOp (v : V) : Module.End 𝕜 (StateSpace 𝕜 ℤ V E) :=
  ∑ e, (if Λ.src e = v then
      (system (integerPairing c) 1 (integerPairing_one c) Λ s).linkEmb e
        (fluxOperator fun l : ℤ ↦ (l : 𝕜)) else 0) -
    ∑ e, (if Λ.dst e = v then
      (system (integerPairing c) 1 (integerPairing_one c) Λ s).linkEmb e
        (fluxOperator fun l : ℤ ↦ (l : 𝕜)) else 0) +
    ((s v : ℤ) : 𝕜) • 1 -
    (system (integerPairing c) 1 (integerPairing_one c) Λ s).matterEmb v (number 𝕜)

/-- The Gauss-law operator is diagonal on product basis states, with the Gauss charge minus the
occupation as eigenvalue. -/
theorem gaussOp_tensorBasis (v : V) (occ : V → Bool) (l : E → ℤ) :
    gaussOp c Λ s v (tensorBasis 𝕜 occ l) =
      ((gaussCharge Λ s l v - if occ v then 1 else 0 : ℤ) : 𝕜) • tensorBasis 𝕜 occ l := by
  have hite : ∀ (P : E → Prop) [DecidablePred P],
      (∑ e, if P e then (system (integerPairing c) 1 (integerPairing_one c) Λ s).linkEmb e
        (fluxOperator fun l : ℤ ↦ (l : 𝕜)) else 0) (tensorBasis 𝕜 occ l) =
        ((∑ e, if P e then l e else 0 : ℤ) : 𝕜) • tensorBasis 𝕜 occ l := by
    intro P _
    rw [LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · exact fluxOperator_tensorBasis _ _ _ Λ s e _ occ l
    · simp
  simp only [gaussOp, LinearMap.sub_apply, LinearMap.add_apply, hite, LinearMap.smul_apply,
    one_apply_eq_self, number_tensorBasis, gaussCharge, Lattice.divergence]
  push_cast
  split_ifs <;> module

/-- **The Gauss law holds on the range of `W'`.** -/
theorem gaussOp_comp_embedFlux (v : V) : gaussOp c Λ s v ∘ₗ embedFlux 𝕜 Λ s = 0 := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  rw [LinearMap.comp_apply, embedFlux_single, map_smul, gaussOp_tensorBasis, LinearMap.zero_apply]
  have h : gaussCharge Λ s l.val v - (if occOf Λ s l.val v then 1 else 0) = 0 := by
    rcases l.property v with h | h <;> simp [occOf, h]
  rw [h, Int.cast_zero, zero_smul, smul_zero]

/-- **The states on which the Gauss law holds are the range of `W'`.** Over a field of
characteristic zero, a state of the `U(1)` theory with hard-core matter that satisfies the Gauss
law at every vertex is the image under `W'` of a state of the gauge field alone. With
`LGT.FluxMatter.gaussOp_comp_embedFlux`, the range of `W'` is exactly the physical subspace.
Source: arXiv:1905.00652v2, `GaussG` and lines 328–338. -/
theorem mem_range_embedFlux_of_gaussLaw [Finite V] [IsDomain 𝕜] [CharZero 𝕜]
    (ψ : StateSpace 𝕜 ℤ V E)
    (hψ : ∀ v, gaussOp c Λ s v ψ = 0) : ψ ∈ LinearMap.range (embedFlux 𝕜 Λ s) := by
  set b := tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)
  have hsupp : ∀ p ∈ (b.repr ψ).support,
      ∀ v, gaussCharge Λ s p.2 v = if p.1 v then 1 else 0 := by
    intro p hp v
    have hp0 : b.repr ψ p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have h := b.repr_apply_eq_mul_of_apply_eq_smul _ _
      (fun q ↦ by rw [tensorBasisBasis_apply]; exact gaussOp_tensorBasis c Λ s v q.1 q.2) ψ p
    rw [hψ v, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h
    have h' := h.resolve_right hp0
    rw [Int.cast_eq_zero, sub_eq_zero] at h'
    exact h'
  rw [← b.linearCombination_repr ψ, Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  have hp' := hsupp p (Finsupp.mem_support_iff.mpr hp)
  have hadm : Admissible Λ s p.2 := fun v ↦ by
    rw [hp' v]
    split_ifs <;> simp
  refine ⟨Finsupp.single ⟨p.2, hadm⟩ 1, ?_⟩
  rw [embedFlux_single, one_smul, tensorBasisBasis_apply]
  congr 1
  funext v
  simp only [occOf, hp' v]
  cases p.1 v <;> simp

end FluxMatter

end LGT

end
