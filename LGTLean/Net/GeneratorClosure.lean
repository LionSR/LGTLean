/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Unbounded
import LGTLean.Net.StoneTheorem

/-!
# The generator of an evolution is the closure of its Hamiltonian

Let `b` be a basis of a complex vector space `M`, dense in `ℓ²(κ, ℂ)` by the coefficients, and
`H = D + A` an operator on `M` with `D` diagonal in `b`, with real eigenvalues without any bound,
and `A` symmetric and bounded in the norm of `ℓ²`. There is exactly one strongly continuous unitary
group `U` with `d/dt U(t) x = -i H x` at `t = 0` for `x` in `M`
(`ManyBody.existsUnique_isGeneratedBy`). The closure `H̄` of `H` on `M` is self-adjoint
(`ManyBody.isSelfAdjoint_closure_diagonal_add`), and `-i H̄` is the generator of `U`
(`ManyBody.IsGeneratedBy.mem_generatorGraph_iff`), that is, `M` is a core.

*Proof of self-adjointness.* If `ψ` is orthogonal to the range of `H + i μ`, then
`(ω_k - i μ) ψ_k = -(A ψ)_k` for every `k`. The imaginary part of the product with the conjugate of
`ψ_k`, summed over `k`, is `μ ‖ψ‖² = Im ⟨ψ, A ψ⟩ = 0`.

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

/-- **A Hamiltonian that is diagonal up to a bounded symmetric operator is essentially
self-adjoint.** -/
theorem isSelfAdjoint_closure_diagonal_add (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k))
    (hA : IsL2Bounded b A C) (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  have hs := isSymmetric_extendL2 hA hAs
  obtain ⟨V, hV, -⟩ := existsUnique_isGeneratedBy hH hA hAs
  refine isSelfAdjoint_closure_operatorOn (denseRange_toL2 b)
    (inner_symm_of_mem_generatorGraph hV) fun μ hμ ψ hψ ↦ ?_
  have hb : ∀ k (φ : ℓ²(κ, ℂ)), ⟪toL2 b (b k), φ⟫_ℂ = φ k := fun k φ ↦ by
    rw [show toL2 b (b k) = lp.single 2 k 1 from lp.ext (funext fun j ↦ by
      rw [toL2_apply, b.repr_self, lp.coeFn_single, Finsupp.single_eq_pi_single]),
      lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  have h1 : ∀ k, (⟪ψ k, extendL2 b A ψ k⟫_ℂ).im = μ * ‖ψ k‖ ^ 2 := fun k ↦ by
    have h2 := hψ (b k)
    rw [hH, map_add, map_smul, ← extendL2_toL2 hA, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, show ⟪extendL2 b A (toL2 b (b k)), ψ⟫_ℂ = _ from hs _ _,
      ContinuousLinearMap.coe_coe, hb, hb] at h2
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at h2 ⊢
    rw [show extendL2 b A ψ k = -(ω k - μ * Complex.I) * ψ k by linear_combination h2, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [-Complex.ofReal_pow]
  have h2 := (Complex.hasSum_im (lp.hasSum_inner ψ (extendL2 b A ψ)))
  have h3 : HasSum (fun k ↦ μ * ‖ψ k‖ ^ 2) (μ * ‖ψ‖ ^ 2) := by
    have h4 := Complex.hasSum_re (lp.hasSum_inner ψ ψ)
    simp only [inner_self_eq_norm_sq_to_K] at h4
    exact_mod_cast h4.mul_left μ
  simp only [h1] at h2
  have h4 := h2.unique h3
  have h5 : (⟪ψ, extendL2 b A ψ⟫_ℂ).im = 0 := by
    have h6 := congrArg Complex.im (hs ψ ψ)
    simp only [ContinuousLinearMap.coe_coe] at h6
    rw [← inner_conj_symm, Complex.conj_im] at h6
    linarith
  rw [h5] at h4
  have h6 := (mul_eq_zero.mp h4.symm).resolve_left (abs_ne_zero.mp (hμ ▸ one_ne_zero))
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h6)

/-- **The generator is `-i H̄`**, for the closure `H̄` of the Hamiltonian on the finitely supported
vectors: `(x, -i y)` is in the graph of the generator exactly when `x` is in the domain of `H̄` and
`H̄ x = y`. -/
theorem IsGeneratedBy.mem_generatorGraph_iff (h : IsGeneratedBy b U H)
    (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k)) (hA : IsL2Bounded b A C)
    (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) (x y : ℓ²(κ, ℂ)) :
    (x, -Complex.I • y) ∈ U.generatorGraph ↔
      (x, y) ∈ (operatorOn (toL2 b) H).closure.graph :=
  mem_generatorGraph_iff_operatorOn (denseRange_toL2 b)
    (isSelfAdjoint_closure_diagonal_add hH hA hAs) h x y

end ManyBody

end
