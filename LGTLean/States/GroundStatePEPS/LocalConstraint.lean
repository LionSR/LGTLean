/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.Tensor.Network.Defs

/-!
# Tensor networks restricted to a local constraint

Let `A` be a projected entangled pair state on a graph, and let a function of the basis states of
the vertices be a product `Π_v ω_v` of weights, where `ω_v` depends on the state at `v` and on
labels of the edges at `v`, the label of an edge being a function of the state at its first end. The
state times this function is a projected entangled pair state on the same graph: every edge carries
its label in addition to its virtual index, and the bond dimension is multiplied by the number of
labels (`TNLean.PEPS.Tensor.constrain`, `TNLean.PEPS.stateCoeff_constrain`).

With weights zero and one this is the restriction to the configurations that satisfy a condition at
every vertex which involves the vertex and its neighbours. In the electric basis of a lattice gauge
theory Gauss' law is such a condition, with the electric flux of a link as the label of an edge.
That a gauge-invariant state carries the flux on its bonds is the construction of the
gauge-invariant projected entangled pair states of E. Zohar, M. Burrello, T. B. Wahl and
J. I. Cirac, arXiv:1407.1025, and of E. Zohar and M. Burrello, arXiv:1511.08426; here it is a
projection that applies to every tensor network.

The statements mention no gauge theory; the file moves to TNLean.
-/

open Finset ManyBody

noncomputable section

namespace TNLean

namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The label on the edge `e`, a function `f e` of the physical index of the first end of `e`. -/
def edgeLabel {F : ℕ} (f : Edge G → Fin d → Fin F) (c : V → Fin d) (e : Edge G) : Fin F :=
  f e (c e.1.1)

/-- **The restriction of a tensor network to a local constraint.** Every edge carries in addition
to its virtual index a label in `Fin F`, which the first end of the edge sets to `f e` of its
physical index; the weight `ω v` of the vertex `v` is a function of its physical index and of the
labels on its edges. -/
def Tensor.constrain (A : Tensor G d) {F : ℕ} (f : Edge G → Fin d → Fin F)
    (ω : (v : V) → (IncidentEdge G v → Fin F) → Fin d → ℂ) : Tensor G d where
  bondDim e := A.bondDim e * F
  component v η p :=
    if ∀ ie : IncidentEdge G v, ie.1.1.1 = v → (finProdFinEquiv.symm (η ie)).2 = f ie.1 p then
      A.component v (fun ie ↦ (finProdFinEquiv.symm (η ie)).1) p *
        ω v (fun ie ↦ (finProdFinEquiv.symm (η ie)).2) p
    else 0

/-- The components of the constrained tensor in terms of the virtual indices and the labels. -/
theorem constrain_component (A : Tensor G d) {F : ℕ} (f : Edge G → Fin d → Fin F)
    (ω : (v : V) → (IncidentEdge G v → Fin F) → Fin d → ℂ) (η : VirtualConfig A)
    (μ : Edge G → Fin F) (v : V) (p : Fin d) :
    (A.constrain f ω).component v (fun ie ↦ finProdFinEquiv (η ie.1, μ ie.1)) p =
      if ∀ ie : IncidentEdge G v, ie.1.1.1 = v → μ ie.1 = f ie.1 p then
        A.component v (fun ie ↦ η ie.1) p * ω v (fun ie ↦ μ ie.1) p else 0 := by
  simp only [Tensor.constrain, Equiv.symm_apply_apply]

/-- **The state of the constrained network** is the state of the network times the weights. -/
theorem stateCoeff_constrain (A : Tensor G d) {F : ℕ} (f : Edge G → Fin d → Fin F)
    (ω : (v : V) → (IncidentEdge G v → Fin F) → Fin d → ℂ) (c : V → Fin d) :
    stateCoeff (A.constrain f ω) c =
      stateCoeff A c * ∏ v, ω v (fun ie ↦ edgeLabel f c ie.1) (c v) := by
  classical
  -- the virtual indices of the constrained network are pairs of virtual indices and labels
  let E₁ : VirtualConfig A × (Edge G → Fin F) ≃ VirtualConfig (A.constrain f ω) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have h1 (η : VirtualConfig A) (μ : Edge G → Fin F) :
      ∏ v, (A.constrain f ω).component v (fun ie ↦ E₁ (η, μ) ie.1) (c v) =
        if μ = edgeLabel f c then (∏ v, A.component v (fun ie ↦ η ie.1) (c v)) *
          ∏ v, ω v (fun ie ↦ edgeLabel f c ie.1) (c v) else 0 := by
    refine (Finset.prod_congr rfl fun v _ ↦ constrain_component A f ω η μ v (c v)).trans ?_
    split_ifs with h
    · have h3 (v : V) (ie : IncidentEdge G v) (hie : ie.1.1.1 = v) : μ ie.1 = f ie.1 (c v) := by
        rw [h, edgeLabel, hie]
      rw [← Finset.prod_mul_distrib, ← h]
      exact Finset.prod_congr rfl fun v _ ↦ ite_eq_left (h3 v)
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (mem_univ e.1.1)
        (ite_eq_right fun h3 ↦ he (h3 ⟨e, Or.inl rfl⟩ rfl))
  rw [stateCoeff, stateCoeff, ← E₁.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  simp only [h1, Finset.sum_ite_eq', mem_univ, ite_true]

end PEPS

end TNLean
