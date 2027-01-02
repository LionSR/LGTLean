/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.Tensor.Network.Defs

/-!
# Sums over labels at the vertices of a tensor network

Let `A` be a projected entangled pair state on a graph. Apply to it a sum of products of operators
on single vertices: every vertex `v` has a label `h v` with `F` values, the operator `K v` at the
vertex `v` depends on `h v` and on the labels at the second ends of the edges at `v`, and the sum
runs over all labels. The result is a projected entangled pair state on the same graph, with `F`
times the bond dimension: every edge carries the label of its second end in addition to its virtual
index (`TNLean.PEPS.Tensor.labelSum`, `TNLean.PEPS.stateCoeff_labelSum`).

The average of a state over the gauge transformations of a lattice gauge theory has this form, with
the group element at a vertex as its label. It is not a local operation with commuting diagonal
weights as in `LGTLean.States.GroundStatePEPS.LocalConstraint`, which suffices in the electric basis
of an abelian group.

The statements mention no gauge theory; the file moves to TNLean.
-/

open Finset ManyBody

noncomputable section

namespace TNLean

namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **The sum over labels at the vertices** of products of operators on the vertices, as a tensor
network: every edge carries in addition to its virtual index a label in `Fin F`, that of its second
end. The operator `K v` at the vertex `v` depends on the label of `v` and on the labels on its
edges. -/
def Tensor.labelSum (A : Tensor G d) {F : ℕ}
    (K : (v : V) → Fin F → (IncidentEdge G v → Fin F) → Fin d → Fin d → ℂ) : Tensor G d where
  bondDim e := A.bondDim e * F
  component v η p := ∑ h : Fin F,
    if ∀ ie : IncidentEdge G v, ie.val.val.2 = v → (finProdFinEquiv.symm (η ie)).2 = h then
      ∑ p', K v h (fun ie ↦ (finProdFinEquiv.symm (η ie)).2) p p' *
        A.component v (fun ie ↦ (finProdFinEquiv.symm (η ie)).1) p'
    else 0

/-- **The state of the network of the sum over labels.** -/
theorem stateCoeff_labelSum (A : Tensor G d) {F : ℕ}
    (K : (v : V) → Fin F → (IncidentEdge G v → Fin F) → Fin d → Fin d → ℂ) (c : V → Fin d) :
    stateCoeff (A.labelSum K) c =
      ∑ h : V → Fin F, ∑ c' : V → Fin d,
        (∏ v, K v (h v) (fun ie ↦ h ie.val.val.2) (c v) (c' v)) * stateCoeff A c' := by
  classical
  -- the virtual indices of the network are pairs of virtual indices and labels
  let E₁ : VirtualConfig A × (Edge G → Fin F) ≃ VirtualConfig (A.labelSum K) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have h1 (η : VirtualConfig A) (μ : Edge G → Fin F) :
      ∏ v, (A.labelSum K).component v (fun ie ↦ E₁ (η, μ) ie.val) (c v) =
        ∑ h : V → Fin F, if μ = fun e ↦ h e.val.2 then
          ∑ c' : V → Fin d, (∏ v, K v (h v) (fun ie ↦ h ie.val.val.2) (c v) (c' v)) *
            ∏ v, A.component v (fun ie ↦ η ie.val) (c' v) else 0 := by
    have h2 (v : V) : (A.labelSum K).component v (fun ie ↦ E₁ (η, μ) ie.val) (c v) =
        ∑ h : Fin F, if ∀ ie : IncidentEdge G v, ie.val.val.2 = v → μ ie.val = h then
          ∑ p', K v h (fun ie ↦ μ ie.val) (c v) p' * A.component v (fun ie ↦ η ie.val) p'
        else 0 := by
      change (∑ h : Fin F, if ∀ ie : IncidentEdge G v, ie.val.val.2 = v →
        (finProdFinEquiv.symm (finProdFinEquiv (η ie.val, μ ie.val))).2 = h then
          ∑ p', K v h
            (fun ie ↦ (finProdFinEquiv.symm (finProdFinEquiv (η ie.val, μ ie.val))).2) (c v)
            p' * A.component v
              (fun ie ↦ (finProdFinEquiv.symm (finProdFinEquiv (η ie.val, μ ie.val))).1) p'
          else 0) = _
      simp only [Equiv.symm_apply_apply]
    have h3 := prod_univ_sum (fun _ : V ↦ (univ : Finset (Fin F)))
      fun v h ↦ if ∀ ie : IncidentEdge G v, ie.val.val.2 = v → μ ie.val = h then
        ∑ p', K v h (fun ie ↦ μ ie.val) (c v) p' * A.component v (fun ie ↦ η ie.val) p' else 0
    rw [Fintype.piFinset_univ] at h3
    rw [prod_congr rfl fun v _ ↦ h2 v, h3]
    refine sum_congr rfl fun h _ ↦ ?_
    split_ifs with hμ
    · subst hμ
      have h4 (v : V) (ie : IncidentEdge G v) (hie : ie.val.val.2 = v) :
          h ie.val.val.2 = h v := by rw [hie]
      have h5 := prod_univ_sum (fun _ : V ↦ (univ : Finset (Fin d)))
        fun v p' ↦ K v (h v) (fun ie ↦ h ie.val.val.2) (c v) p' *
          A.component v (fun ie ↦ η ie.val) p'
      rw [Fintype.piFinset_univ] at h5
      rw [prod_congr rfl fun v _ ↦ ite_eq_left (h4 v), h5]
      exact sum_congr rfl fun c' _ ↦ prod_mul_distrib
    · obtain ⟨e, he⟩ := Function.ne_iff.1 hμ
      exact prod_eq_zero (mem_univ e.val.2) (ite_eq_right fun h3 ↦ he (h3 ⟨e, Or.inr rfl⟩ rfl))
  rw [stateCoeff, ← E₁.sum_comp, Fintype.sum_prod_type]
  simp only [h1]
  calc _ = ∑ η : VirtualConfig A, ∑ h : V → Fin F, ∑ c' : V → Fin d,
        (∏ v, K v (h v) (fun ie ↦ h ie.val.val.2) (c v) (c' v)) *
          ∏ v, A.component v (fun ie ↦ η ie.val) (c' v) := by
        refine sum_congr rfl fun η _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun h _ ↦ ?_
        rw [sum_ite_eq' univ (fun e : Edge G ↦ h e.val.2), ite_eq_left (mem_univ _)]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun h _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun c' _ ↦ ?_
        rw [stateCoeff, mul_sum]

end PEPS

end TNLean
