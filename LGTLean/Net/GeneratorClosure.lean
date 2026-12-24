/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CompactResolvent
import LGTLean.Net.ProductFormula.Unbounded

/-!
# The generator of an evolution is the closure of its Hamiltonian

Let `b` be a basis of a complex vector space `M`, dense in `ℓ²(κ, ℂ)` by the coefficients, and
`H = D + A` an operator on `M` with `D` diagonal in `b`, with real eigenvalues without any bound,
and `A` symmetric and bounded in the norm of `ℓ²`. There is exactly one strongly continuous unitary
group `U` with `d/dt U(t) x = -i H x` at `t = 0` for `x` in `M`
(`ManyBody.existsUnique_isGeneratedBy`). This file identifies its generator: it is `-i H̄`, for the
closure `H̄` of `H` on `M`, that is, `M` is a core.

* `ManyBody.IsGeneratedBy.generatorGraph_eq_closure` — the graph of the generator is the closure of
  `{(x, -i H x) | x ∈ M}`.
* `ManyBody.IsGeneratedBy.mem_generatorGraph_iff` — `(x, -i y)` is in it exactly when `(x, y)` is
  in the graph of the closure of `H`.

The eigenvalues of `D` may have any multiplicity and any accumulation points; no resolvent is
compact here. For an operator with compact resolvent on any Hilbert space see
`LGTLean/Net/ResolventFlow.lean`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {U : UnitaryFlow ℓ²(κ, ℂ)} {H A : Module.End ℂ M} {ω : κ → ℝ} {C : ℝ}

namespace IsGeneratedBy

/-- **The generator is the closure of the Hamiltonian on finitely supported vectors**, for a
Hamiltonian that is diagonal up to a bounded symmetric operator. -/
theorem generatorGraph_eq_closure (h : IsGeneratedBy b U H)
    (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k)) (hA : IsL2Bounded b A C)
    (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) :
    U.generatorGraph =
      (LinearMap.range ((toL2 b).prod (-Complex.I • toL2 b ∘ₗ H))).topologicalClosure := by
  have hs := isSymmetric_extendL2 hA hAs
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _ ?_ U.isClosed_generatorGraph)
  · rintro ⟨x, v⟩ hx
    rw [h.eq_perturb hH hA hs] at hx
    have hx' := UnitaryFlow.mem_generatorGraph_of_perturb hs hx
    let D : Module.End ℂ M := b.constr ℂ fun k ↦ (ω k : ℂ) • b k
    have hD : ∀ k, D (b k) = (ω k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
    have hHD : ∀ m, H m = D m + A m := LinearMap.congr_fun (b.ext fun k ↦ by
      rw [LinearMap.add_apply, hH, hD] : H = D + A)
    have hcore := isInvariantCore_diagonalFlow hD
    let φ : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) → ℓ²(κ, ℂ) × ℓ²(κ, ℂ) := fun p ↦
      (p.1, p.2 - Complex.I • extendL2 b A p.1)
    have hφ : Continuous φ := by fun_prop
    have h1 : φ (x, v + Complex.I • extendL2 b A x) = (x, v) := by simp [φ]
    rw [← h1, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine map_mem_closure (f := fun z : (diagonalFlow ω).generatorGraph ↦ φ z.val)
      (hφ.comp continuous_subtypeVal) (hcore.denseRange_toGraph ⟨_, hx'⟩) ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨m, Prod.ext rfl ?_⟩
    change -Complex.I • toL2 b (H m) = -Complex.I • toL2 b (D m) - Complex.I • extendL2 b A _
    rw [hcore.toGraph_fst, extendL2_toL2 hA, hHD, map_add]
    module
  · rintro _ ⟨m, rfl⟩
    exact h m

/-- **The generator is `-i H̄`**, for the closure `H̄` of the Hamiltonian on the finitely supported
vectors: `(x, -i y)` is in the graph of the generator exactly when `x` is in the domain of `H̄` and
`H̄ x = y`. -/
theorem mem_generatorGraph_iff (h : IsGeneratedBy b U H)
    (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k)) (hA : IsL2Bounded b A C)
    (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) (x y : ℓ²(κ, ℂ)) :
    (x, -Complex.I • y) ∈ U.generatorGraph ↔
      (x, y) ∈ (operatorOn (toL2 b) H).closure.graph := by
  -- the closure of the graph of `H`, and that of `-iH`
  let e : (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) ≃L[ℂ] (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) :=
    (ContinuousLinearEquiv.refl ℂ _).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)))
  have he : ∀ p, e p = (p.1, -Complex.I • p.2) := fun _ ↦ rfl
  have hcl : ∀ p, p ∈ (LinearMap.range ((toL2 b).prod (toL2 b ∘ₗ H))).topologicalClosure ↔
      e p ∈ U.generatorGraph := fun p ↦ by
    rw [h.generatorGraph_eq_closure hH hA hAs, ← SetLike.mem_coe, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe]
    have h1 : (LinearMap.range ((toL2 b).prod (-Complex.I • toL2 b ∘ₗ H)) :
        Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ))) = e '' LinearMap.range ((toL2 b).prod (toL2 b ∘ₗ H)) := by
      rw [LinearMap.coe_range, LinearMap.coe_range, ← Set.range_comp]
      rfl
    rw [h1]
    change _ ↔ e p ∈ closure (e.toHomeomorph '' _)
    rw [← e.toHomeomorph.image_closure]
    exact (e.injective.mem_set_image).symm
  have hzero : ∀ p ∈ (LinearMap.range ((toL2 b).prod (toL2 b ∘ₗ H))).topologicalClosure,
      p.1 = 0 → p.2 = 0 := fun p hp h0 ↦ by
    have h1 := (hcl p).1 hp
    rw [he, h0] at h1
    have h2 := UnitaryFlow.snd_eq_of_mem h1 U.generatorGraph.zero_mem
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 Complex.I_ne_zero)
  have hgr : (operatorOn (toL2 b) H).graph = LinearMap.range ((toL2 b).prod (toL2 b ∘ₗ H)) :=
    Submodule.toLinearPMap_graph_eq _ fun p hp ↦ hzero p (Submodule.le_topologicalClosure _ hp)
  have hc : (operatorOn (toL2 b) H).IsClosable := by
    refine ⟨(operatorOn (toL2 b) H).graph.topologicalClosure.toLinearPMap,
      (Submodule.toLinearPMap_graph_eq _ ?_).symm⟩
    rw [hgr]
    exact fun p hp ↦ hzero p hp
  rw [← hc.graph_closure_eq_closure_graph, hgr, hcl, he]

end IsGeneratedBy

end ManyBody

end
