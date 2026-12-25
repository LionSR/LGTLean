/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffSpectrum

/-!
# The largest eigenvalue of a sum of squares of sums

Let `A_a` and `B_a` be finitely many operators such that the sums `A_a + B_a` are symmetric and
preserve a finite-dimensional space `N`, with `Σ_a ‖A_a Ψ‖² ≤ s ‖Ψ‖²` and
`Σ_a ‖B_a Ψ‖² ≤ t ‖Ψ‖²` on `N`. Then `N` is spanned by eigenvectors of `Σ_a (A_a + B_a)²` with
eigenvalues at most `(√s + √t)²` (`ManyBody.le_span_eigenvectors_sum_sq`): the vector
`((A_a + B_a) Ψ)_a` is the sum of two vectors of norm at most `√s ‖Ψ‖` and `√t ‖Ψ‖`.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {N : Submodule ℂ M} {r : ℝ}

/-- **A finite-dimensional space preserved by a symmetric operator is spanned by eigenvectors**, and
an upper bound of the quadratic form on the space bounds their eigenvalues. -/
theorem le_span_eigenvectors_of_le [FiniteDimensional ℂ N] (hH : IsAdjoint b H H)
    (hN : ∀ x ∈ N, H x ∈ N) (hr : ∀ x ∈ N, (basisInner b x (H x)).re ≤ r * ‖toL2 b x‖ ^ 2) :
    N ≤ Submodule.span ℂ {x | ∃ t : ℝ, t ≤ r ∧ H x = (t : ℂ) • x} := by
  let c := Submodule.equivMapOfInjective (toL2 b) (toL2_injective b) N
  have hc : ∀ x : N, (c x : _) = toL2 b x := fun x ↦ rfl
  let S := c.conj (H.restrict hN)
  have hSc : ∀ x : N, S (c x) = c (H.restrict hN x) := fun x ↦ by simp [S, LinearEquiv.conj_apply]
  have : FiniteDimensional ℂ (N.map (toL2 b)) := inferInstance
  have hS : S.IsSymmetric := fun x y ↦ by
    obtain ⟨x, rfl⟩ := c.surjective x
    obtain ⟨y, rfl⟩ := c.surjective y
    rw [hSc, hSc, Submodule.coe_inner, Submodule.coe_inner, hc, hc, hc, hc, inner_toL2, inner_toL2]
    exact hH x y
  let e := hS.eigenvectorBasis rfl
  have key : ∀ i, (c.symm (e i) : M) ∈
      {x | ∃ t : ℝ, t ≤ r ∧ H x = (t : ℂ) • x} := fun i ↦ by
    have h1 := hS.apply_eigenvectorBasis rfl i
    have h2 : H (c.symm (e i)) = (hS.eigenvalues rfl i : ℂ) • (c.symm (e i) : M) := by
      have h3 := hSc (c.symm (e i))
      rw [c.apply_symm_apply] at h3
      have h4 := congrArg c.symm (h3.symm.trans h1)
      rw [c.symm_apply_apply, map_smul] at h4
      exact congrArg Subtype.val h4
    refine ⟨hS.eigenvalues rfl i, ?_, h2⟩
    have h5 := hr _ (c.symm (e i)).property
    have h6 : ‖toL2 b (c.symm (e i) : M)‖ = 1 := by
      rw [← hc, c.apply_symm_apply]
      exact e.orthonormal.1 i
    rw [h2, map_smul, smul_eq_mul, Complex.re_ofReal_mul, re_basisInner_self, h6] at h5
    linarith
  intro x hx
  have h1 := e.sum_repr (c ⟨x, hx⟩)
  have h2 := congrArg (fun y ↦ ((c.symm y : N) : M)) h1
  simp only [map_sum, map_smul, c.symm_apply_apply, Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [← h2]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (key i))

/-- **The largest eigenvalue of `Σ_a (A_a + B_a)²`** is at most `(√s + √t)²`, if `Σ_a A_a² ≤ s` and
`Σ_a B_a² ≤ t` in the sense of quadratic forms. -/
theorem le_span_eigenvectors_sum_sq [FiniteDimensional ℂ N] {ι : Type*} [Fintype ι]
    {A B : ι → Module.End ℂ M} (hAB : ∀ a, IsAdjoint b (A a + B a) (A a + B a))
    (hN : ∀ a, ∀ x ∈ N, (A a + B a) x ∈ N) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : ∀ x ∈ N, ∑ a, ‖toL2 b (A a x)‖ ^ 2 ≤ s * ‖toL2 b x‖ ^ 2)
    (hB : ∀ x ∈ N, ∑ a, ‖toL2 b (B a x)‖ ^ 2 ≤ t * ‖toL2 b x‖ ^ 2) :
    N ≤ Submodule.span ℂ {x | ∃ u : ℝ, u ≤ (√s + √t) ^ 2 ∧
      (∑ a, (A a + B a) * (A a + B a)) x = (u : ℂ) • x} := by
  have hsq : ∀ a, IsAdjoint b ((A a + B a) * (A a + B a)) ((A a + B a) * (A a + B a)) :=
    fun a x y ↦ by
      simp only [mul_apply_eq_comp]
      rw [hAB a, hAB a]
  refine le_span_eigenvectors_of_le (.sum _ fun a _ ↦ hsq a) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun a _ ↦ hN a _ (hN a x hx)
  have h1 : (basisInner b x ((∑ a, (A a + B a) * (A a + B a)) x)).re =
      ∑ a, ‖toL2 b (A a x) + toL2 b (B a x)‖ ^ 2 := by
    rw [LinearMap.sum_apply, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_apply_eq_comp, ← hAB a, re_basisInner_self, LinearMap.add_apply, map_add]
  rw [h1]
  set n := ‖toL2 b x‖
  have h2 : ∑ a, ‖toL2 b (A a x)‖ * ‖toL2 b (B a x)‖ ≤ √s * √t * n ^ 2 := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt (hA x hx)) (Real.sqrt_le_sqrt (hB x hx))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hs, Real.sqrt_mul ht, Real.sqrt_sq (norm_nonneg _)]
    ring
  calc ∑ a, ‖toL2 b (A a x) + toL2 b (B a x)‖ ^ 2
      ≤ ∑ a, (‖toL2 b (A a x)‖ ^ 2 + 2 * (‖toL2 b (A a x)‖ * ‖toL2 b (B a x)‖) +
          ‖toL2 b (B a x)‖ ^ 2) := Finset.sum_le_sum fun a _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (le_of_eq (by ring))
    _ ≤ s * n ^ 2 + 2 * (√s * √t * n ^ 2) + t * n ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [hA x hx, hB x hx]
    _ = (√s + √t) ^ 2 * n ^ 2 := by
        nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]

end ManyBody

end
