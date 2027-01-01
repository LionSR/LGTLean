/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Net.Leakage.Monomial

/-!
# Adjoint monomial operators of one vertex or one link

A pair of adjoint monomial operators on the states of one vertex, or of one link, is a pair of
adjoint monomial operators on the tensor product of all matter and link spaces, in the basis of
product states: the coefficients are those at the vertex or the link, and the state of the vertex or
the link is changed. With `ManyBody.IsAdjointPair.mul` this gives the terms of a Hamiltonian that
are products of operators of vertices and links, for instance hopping terms.

## Main results

* `LGT.GaugeSystem.isAdjointPair_tensor_matterEmb`, `LGT.GaugeSystem.isAdjointPair_tensor_linkEmb`.
-/

open ManyBody

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] {D : G →* Matrix n n ℂ}
  {XL : E → Type*} {XM : V → Type*} (Λ : Lattice V E)
  (link : ∀ e, GaugeLink D (Module.End ℂ (XL e →₀ ℂ)))
  (matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ)))

/-- **Adjoint monomial operators of a vertex** are adjoint monomial operators in the basis of
product states. -/
theorem GaugeSystem.isAdjointPair_tensor_matterEmb (v : V) {A B : Module.End ℂ (XM v →₀ ℂ)}
    {a a' : XM v → ℂ} {σ σ' : XM v → XM v}
    (h : IsAdjointPair Finsupp.basisSingleOne A B a a' σ σ') :
    IsAdjointPair (tensorBasisBasis ℂ XM XL)
      ((GaugeSystem.tensor Λ link matter).matterEmb v A)
      ((GaugeSystem.tensor Λ link matter).matterEmb v B)
      (fun q ↦ a (q.1 v)) (fun q ↦ a' (q.1 v))
      (fun q ↦ (Function.update q.1 v (σ (q.1 v)), q.2))
      (fun q ↦ (Function.update q.1 v (σ' (q.1 v)), q.2)) where
  left q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
    exact tensor_matterEmb_tensorBasis Λ link matter v A q.1 q.2 _ _
      (by simpa using h.left (q.1 v))
  right q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
    exact tensor_matterEmb_tensorBasis Λ link matter v B q.1 q.2 _ _
      (by simpa using h.right (q.1 v))
  left_inv q hq := by
    obtain ⟨h1, h2⟩ := h.left_inv _ hq
    exact ⟨Prod.ext (by simp [h1]) rfl, by simp [h2]⟩
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq
    exact ⟨Prod.ext (by simp [h1]) rfl, by simp [h2]⟩

/-- **Adjoint monomial operators of a link** are adjoint monomial operators in the basis of product
states. -/
theorem GaugeSystem.isAdjointPair_tensor_linkEmb (e : E) {A B : Module.End ℂ (XL e →₀ ℂ)}
    {a a' : XL e → ℂ} {σ σ' : XL e → XL e}
    (h : IsAdjointPair Finsupp.basisSingleOne A B a a' σ σ') :
    IsAdjointPair (tensorBasisBasis ℂ XM XL)
      ((GaugeSystem.tensor Λ link matter).linkEmb e A)
      ((GaugeSystem.tensor Λ link matter).linkEmb e B)
      (fun q ↦ a (q.2 e)) (fun q ↦ a' (q.2 e))
      (fun q ↦ (q.1, Function.update q.2 e (σ (q.2 e))))
      (fun q ↦ (q.1, Function.update q.2 e (σ' (q.2 e)))) where
  left q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
    exact tensor_linkEmb_tensorBasis Λ link matter e A q.1 q.2 _ _
      (by simpa using h.left (q.2 e))
  right q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
    exact tensor_linkEmb_tensorBasis Λ link matter e B q.1 q.2 _ _
      (by simpa using h.right (q.2 e))
  left_inv q hq := by
    obtain ⟨h1, h2⟩ := h.left_inv _ hq
    exact ⟨Prod.ext rfl (by simp [h1]), by simp [h2]⟩
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq
    exact ⟨Prod.ext rfl (by simp [h1]), by simp [h2]⟩

end LGT
