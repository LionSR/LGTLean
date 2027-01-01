/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStatePEPS.GaussLaw

/-!
# Projected entangled pair states with matter at the vertices

A state of a gauge theory with matter on the open square `{0, …, L - 1}²` is a function of the state
of the matter at every vertex and of the electric flux on every link. The matter sits at its vertex
and a link at the vertex where it starts (`LGT.GroundStatePEPS.matterPos`), and the state is a
projected entangled pair state if it is one for this distribution, with the edges of the square as
bonds (`LGT.GroundStatePEPS.IsMatterPEPS`). A projected entangled pair state of variables that
encode the matter gives one of the matter (`LGT.GroundStatePEPS.IsGridPEPS.isMatterPEPS`).
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation

noncomputable section

namespace TNLean

namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d d' : ℕ}

/-- **Another labelling of the physical basis**: the basis state `p` of the new tensor at the vertex
`v` is the basis state `f v p` of the old one. -/
def Tensor.comapPhysical (A : Tensor G d) (f : V → Fin d' → Fin d) : Tensor G d' where
  bondDim := A.bondDim
  component v η p := A.component v η (f v p)

theorem stateCoeff_comapPhysical (A : Tensor G d) (f : V → Fin d' → Fin d) (c : V → Fin d') :
    stateCoeff (A.comapPhysical f) c = stateCoeff A fun v ↦ f v (c v) := rfl

end PEPS

end TNLean

namespace LGT

namespace GroundStatePEPS

variable {L : ℕ}

/-! ### The positions of the matter and of the links -/

/-- **The matter of a vertex sits at the vertex, a link at the vertex where it starts**: the first
place of a vertex is that of the matter, and the other two are those of the links to the right and
above. -/
def matterPos (L : ℕ) :
    (Fin 2 → Fin L) ⊕ HypercubicOpenLink L 2 ↪ SquareLatticeVertex L L × Fin 3 where
  toFun := Sum.elim (fun v ↦ (vertexEquiv L v, 0)) fun e ↦ ((linkPos L e).1, (linkPos L e).2.succ)
  inj' := by
    rintro (v | e) (v' | e') h
    · exact congrArg Sum.inl ((vertexEquiv L).injective (Prod.ext_iff.1 h).1)
    · exact absurd (Prod.ext_iff.1 h).2.symm (Fin.succ_ne_zero _)
    · exact absurd (Prod.ext_iff.1 h).2 (Fin.succ_ne_zero _)
    · exact congrArg Sum.inr ((linkPos L).injective
        (Prod.ext (Prod.ext_iff.1 h).1 (Fin.succ_injective _ (Prod.ext_iff.1 h).2)))

/-- **A state of matter at the vertices and of the links that is a projected entangled pair state**
of bond dimension at most `D`: the basis states of a vertex of the square are given by the state of
the matter and by the states of the link to the right and of the link above, which are `b₀` if there
is no such link, and the bonds are the edges of the square. -/
def IsMatterPEPS {M B : Type*} [DecidableEq B] (b₀ : B) (D : ℝ)
    (Ψ : ((Fin 2 → Fin L) → M) × (HypercubicOpenLink L 2 → B) → ℂ) : Prop :=
  ∃ (q : ℕ) (σ : Fin q ≃ M × (Fin 2 → B)) (A : Tensor (squareLatticeGraph L L) q),
    (∀ e, 0 < A.bondDim e ∧ (A.bondDim e : ℝ) ≤ D) ∧
      ∀ x : SquareLatticeVertex L L → M × (Fin 2 → B), stateCoeff A (fun v ↦ σ.symm (x v)) =
        if ∀ s : Dummy (linkPos L), (x s.1.1).2 s.1.2 = b₀ then
          Ψ (fun v ↦ (x (vertexEquiv L v)).1, fun e ↦ (x (linkPos L e).1).2 (linkPos L e).2) else 0

/-- **A projected entangled pair state of variables at the vertices and on the links** is one of
matter and links, if the states of the matter are encoded in the variables at the vertices. -/
theorem IsGridPEPS.isMatterPEPS {M B : Type*} [Fintype M] [Fintype B] [DecidableEq B]
    {b₀ : B} {D : ℝ} {Ψ : EuclideanSpace ℂ ((Fin 2 → Fin L) ⊕ HypercubicOpenLink L 2 → B)}
    (h : IsGridPEPS (matterPos L) b₀ D Ψ) (f : (Fin 2 → Fin L) → M → B) :
    IsMatterPEPS b₀ D fun c : ((Fin 2 → Fin L) → M) × (HypercubicOpenLink L 2 → B) ↦
      Ψ (Sum.elim (fun v ↦ f v (c.1 v)) c.2) := by
  classical
  obtain ⟨q, σ, A, hA, hΨ⟩ := h
  let σ' : Fin (Fintype.card (M × (Fin 2 → B))) ≃ M × (Fin 2 → B) := (Fintype.equivFin _).symm
  refine ⟨_, σ', A.comapPhysical fun v p ↦
    σ.symm (Fin.cons (f ((vertexEquiv L).symm v) (σ' p).1) (σ' p).2), hA, fun x ↦ ?_⟩
  rw [stateCoeff_comapPhysical, hΨ]
  set c : SquareLatticeVertex L L → Fin q := fun v ↦ σ.symm (Fin.cons
    (f ((vertexEquiv L).symm v) (σ' (σ'.symm (x v))).1) (σ' (σ'.symm (x v))).2) with hc
  have h1 (v) (a) : σ (c v) a =
      (Fin.cons (f ((vertexEquiv L).symm v) (x v).1) (x v).2 : Fin 3 → B) a := by
    rw [hc]
    simp only [Equiv.apply_symm_apply]
  have h2 : (gridEquiv (matterPos L) σ c).1 = Sum.elim (fun v ↦ f v (x (vertexEquiv L v)).1)
      fun e ↦ (x (linkPos L e).1).2 (linkPos L e).2 := by
    funext i
    refine (h1 _ _).trans ?_
    cases i with
    | inl v => exact congrArg (fun a ↦ f a (x (vertexEquiv L v)).1) (Equiv.symm_apply_apply _ v)
    | inr e => rfl
  have h3 : ((gridEquiv (matterPos L) σ c).2 = fun _ ↦ b₀) ↔
      ∀ s : Dummy (linkPos L), (x s.1.1).2 s.1.2 = b₀ := by
    refine ⟨fun h s ↦ ?_, fun h ↦ funext fun s ↦ ?_⟩
    · have h4 : ¬∃ i, matterPos L i = (s.1.1, s.1.2.succ) := by
        rintro ⟨v | e, h5⟩
        · exact absurd (Prod.ext_iff.1 h5).2.symm (Fin.succ_ne_zero _)
        · exact s.2 ⟨e, Prod.ext (Prod.ext_iff.1 h5).1
            (Fin.succ_injective _ (Prod.ext_iff.1 h5).2)⟩
      exact (h1 _ _).symm.trans (congrFun h ⟨_, h4⟩)
    · obtain ⟨⟨v, a⟩, hs⟩ := s
      refine (h1 _ _).trans ?_
      obtain rfl | ⟨μ, rfl⟩ := Fin.eq_zero_or_eq_succ a
      · exact absurd ⟨.inl ((vertexEquiv L).symm v),
          Prod.ext (Equiv.apply_symm_apply _ v) rfl⟩ hs
      · exact h ⟨(v, μ), fun ⟨e, he⟩ ↦ hs ⟨.inr e, Prod.ext (Prod.ext_iff.1 he).1
          (congrArg Fin.succ (Prod.ext_iff.1 he).2)⟩⟩
  change Ψ (gridEquiv (matterPos L) σ c).1 *
    (if (gridEquiv (matterPos L) σ c).2 = fun _ ↦ b₀ then 1 else 0) = _
  rw [h2]
  by_cases h4 : ∀ s : Dummy (linkPos L), (x s.1.1).2 s.1.2 = b₀
  · rw [ite_eq_left (h3.2 h4), ite_eq_left h4, mul_one]
  · rw [ite_eq_right (h3.not.2 h4), ite_eq_right h4, mul_zero]

end GroundStatePEPS

end LGT
