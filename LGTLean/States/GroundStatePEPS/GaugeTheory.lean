/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Gauge.Lattices.HypercubicOpenPathDistance
import LGTLean.Net.LocalPotential
import LGTLean.Reduction.PenalizedGap
import LGTLean.States.GroundStatePEPS.GaussLaw

/-!
# Hamiltonians of the links of a square as Hamiltonians of the vertices

A Hamiltonian of a lattice gauge theory in 2+1 dimensions is a sum of terms on single links, on the
links of the plaquettes and possibly on the links at the vertices. With the links stored at the
vertices where they start, each of these regions meets one vertex and its nearest neighbours only
(`LGT.GroundStatePEPS.IsAround`), and is of range two on the grid.

The theorem on ground states needs a gap among all states. It is enough that the gap exists among
the physical states, those that obey Gauss' law with given static charges, if no state has a lower
energy than the physical ground state: a penalty `Δ` for the violation of Gauss' law at every vertex
(`LGT.GroundStatePEPS.penalizedInteraction`) gives a Hamiltonian with the same ground state and a
gap among all states (`LGT.GroundStatePEPS.isGapped_penalizedInteraction`). The penalty is a device
of the proof and not a part of the model.

The space of a link is finite: a finite gauge group, or a truncation of the electric flux.
-/

open Finset Matrix ManyBody TNLean.PEPS TNLean.PEPS.Approximation
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace GroundStatePEPS

variable {L : ℕ}

/-! ### Regions of links around a vertex -/

/-- **A set of links around a vertex**: there is a vertex `v` such that every link of the set starts
at `v` or at a nearest neighbour of `v`. A link, the links of a plaquette and the links at a vertex
have this property. -/
def IsAround (S : Finset (HypercubicOpenLink L 2)) : Prop :=
  S.Nonempty ∧ ∃ v, ∀ e ∈ S, vertexEquiv L e.1.1 = v ∨
    (squareLatticeGraph L L).Adj (vertexEquiv L e.1.1) v

/-- The vertices at which the links of such a set are stored have distance at most two. -/
theorem IsAround.hasGridRange {S : Finset (HypercubicOpenLink L 2)} (h : IsAround S) :
    HasGridRange (linkPos L) 2 S := by
  obtain ⟨hne, v, hv⟩ := h
  refine hasGridRange_of_walk (r := 1) hne (v := v) fun e he ↦ ?_
  rcases hv e he with h1 | h1
  · subst h1
    exact ⟨SimpleGraph.Walk.nil, zero_le_one⟩
  · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, le_rfl⟩

/-- A single link. -/
theorem isAround_singleton (e : HypercubicOpenLink L 2) : IsAround {e} :=
  ⟨singleton_nonempty e, _, fun e' he ↦ Or.inl (by rw [mem_singleton.1 he])⟩

/-- **The links of a plaquette.** -/
def squareLinks (p : HypercubicOpenSquare L 2) : Finset (HypercubicOpenLink L 2) :=
  univ.filter fun e ↦ (hypercubicOpenSquare p).2.flow e ≠ 0

theorem isAround_squareLinks (p : HypercubicOpenSquare L 2) : IsAround (squareLinks p) := by
  refine ⟨⟨p.1.link₁, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, vertexEquiv L p.1.1.1, fun e he ↦ ?_⟩
  · change (hypercubicOpenPlaquette p.1).flow p.1.link₁ ≠ 0
    have h1 : p.1.link₁ ≠ p.1.link₂ := fun h ↦ p.1.1.2.2 (congrArg (fun l ↦ l.1.2) h)
    have h2 : p.1.link₁ ≠ p.1.link₃ := fun h ↦
      hypercubicOpenStep_ne _ _ p.1.2.2 (congrArg (fun l ↦ l.1.1) h).symm
    have h3 : p.1.link₁ ≠ p.1.link₄ := fun h ↦ p.1.1.2.2 (congrArg (fun l ↦ l.1.2) h)
    rw [flow_hypercubicOpenPlaquette]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1,
      Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3]
    norm_num
  · have h1 : e ∈ ({p.1.link₁, p.1.link₂, p.1.link₃, p.1.link₄} : Finset _) := by
      rw [← links_hypercubicOpenPlaquette]
      exact by_contra fun h ↦ (mem_filter.1 he).2 (Lattice.Path.flow_eq_zero_of_notMem_links _ h)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (linkEdge p.1.link₁).2.2.symm
    · exact Or.inr (linkEdge p.1.link₄).2.2.symm
    · exact Or.inl rfl

/-- **The links at a vertex.** -/
def starLinks (v : Fin 2 → Fin L) : Finset (HypercubicOpenLink L 2) :=
  univ.filter fun e ↦ (hypercubicOpen L 2).src e = v ∨ (hypercubicOpen L 2).dst e = v

theorem isAround_starLinks (hL : 2 ≤ L) (v : Fin 2 → Fin L) : IsAround (starLinks v) := by
  refine ⟨?_, vertexEquiv L v, fun e he ↦ ?_⟩
  · by_cases h : (v 0 : ℕ) + 1 < L
    · exact ⟨⟨(v, 0), h⟩, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
    · have h1 := (v 0).2
      have h2 : (v 0 : ℕ) - 1 < L := by omega
      refine ⟨⟨(Function.update v 0 ⟨v 0 - 1, h2⟩, 0), ?_⟩, mem_filter.2 ⟨mem_univ _, Or.inr ?_⟩⟩
      · simp only [Function.update_self]
        omega
      · funext i
        change hypercubicOpenStep _ _ _ i = v i
        by_cases hi : i = 0
        · subst hi
          refine Fin.ext ((hypercubicOpenStep_self _ _ _).trans ?_)
          simp only [Function.update_self]
          omega
        · exact (hypercubicOpenStep_of_ne _ _ hi).trans (Function.update_of_ne hi _ _)
  · rcases (mem_filter.1 he).2 with h | h
    · exact Or.inl (congrArg _ h)
    · exact Or.inr (h ▸ (linkEdge e).2.2)

/-- A link belongs to the regions of at most two vertices. -/
theorem card_filter_starLinks_le (e : HypercubicOpenLink L 2) :
    (univ.filter fun v ↦ e ∈ starLinks v).card ≤ 2 := by
  refine (card_le_card (t := {(hypercubicOpen L 2).src e, (hypercubicOpen L 2).dst e})
    fun v hv ↦ ?_).trans card_le_two
  rcases (mem_filter.1 (mem_filter.1 hv).2).2 with h | h
  · exact mem_insert.2 (Or.inl h.symm)
  · exact mem_insert_of_mem (mem_singleton.2 h.symm)

/-- The divergence at `v` is a function of the fluxes of the links at `v`. -/
theorem divergence_congr_starLinks {G : Type*} [AddCommGroup G] {v : Fin 2 → Fin L}
    {l l' : HypercubicOpenLink L 2 → G} (h : ∀ e ∈ starLinks v, l e = l' e) :
    (hypercubicOpen L 2).divergence l v = (hypercubicOpen L 2).divergence l' v := by
  rw [Lattice.divergence, Lattice.divergence]
  refine congrArg₂ _ (sum_congr rfl fun e _ ↦ ?_) (sum_congr rfl fun e _ ↦ ?_)
  · by_cases he : (hypercubicOpen L 2).src e = v
    · rw [h e (mem_filter.2 ⟨mem_univ e, Or.inl he⟩)]
    · rw [ite_eq_right he, ite_eq_right he]
  · by_cases he : (hypercubicOpen L 2).dst e = v
    · rw [h e (mem_filter.2 ⟨mem_univ e, Or.inr he⟩)]
    · rw [ite_eq_right he, ite_eq_right he]

/-! ### A penalty for the violation of Gauss' law -/

section Penalty

variable {B G K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [AddCommGroup G] [DecidableEq G]
  {S : K → Finset (HypercubicOpenLink L 2)}

/-- The energy `Δ` of a violation of Gauss' law at the vertex `v`. -/
def gaussPenalty (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ) (v : Fin 2 → Fin L)
    (l : HypercubicOpenLink L 2 → B) : ℝ :=
  if (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v then 0 else Δ

omit [Fintype B] [DecidableEq B] in
theorem gaussPenalty_congr (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ) (v : Fin 2 → Fin L)
    (l l' : HypercubicOpenLink L 2 → B) (h : ∀ e ∈ starLinks v, l e = l' e) :
    gaussPenalty val s Δ v l = gaussPenalty val s Δ v l' :=
  congrArg (fun a ↦ if a = s v then 0 else Δ)
    (divergence_congr_starLinks fun e he ↦ congrArg val (h e he))

/-- **A Hamiltonian of the links with a penalty** `Δ` for the violation of Gauss' law at every
vertex. -/
def penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S) (val : B → G)
    (s : (Fin 2 → Fin L) → G) (Δ : ℝ) :
    Interaction (fun _ : HypercubicOpenLink L 2 ↦ B)
      (Sum.elim S starLinks : K ⊕ (Fin 2 → Fin L) → Finset (HypercubicOpenLink L 2)) :=
  interactionUnion Φ (potentialInteraction (gaussPenalty val s Δ) (gaussPenalty_congr val s Δ))

theorem hamiltonian_penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S)
    (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ) :
    (penalizedInteraction Φ val s Δ).hamiltonian = Φ.hamiltonian +
      diagonal fun l ↦ ((∑ v, gaussPenalty val s Δ v l : ℝ) : ℂ) := by
  rw [penalizedInteraction, hamiltonian_interactionUnion]
  exact congrArg _ (hamiltonian_potentialInteraction _ _)

/-- **A gap among the physical states becomes a gap among all states.** Let the Hamiltonian of the
links connect only configurations with the same divergence, and let its energy be at least `E₀`. Let
`Ω` obey Gauss' law with the static charges `s` and have the energy `E₀`, and let the states with
Gauss' law that are orthogonal to `Ω` have energies of at least `E₀ + Δ`. Then `Ω` is the unique
ground state of the Hamiltonian with the penalty `Δ`, with the gap `Δ` among all states. -/
theorem isGapped_penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S)
    (hh : ∀ j, (Φ.term j).IsHermitian) {val : B → G} {s : (Fin 2 → Fin L) → G}
    (hG : ∀ l l', Φ.hamiltonian l l' ≠ 0 →
      (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) =
        (hypercubicOpen L 2).divergence fun e ↦ val (l' e)) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (hE : ∀ u : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B),
      E₀ * ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin Φ.hamiltonian u⟫_ℂ).re)
    {Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)} (hΩ : ‖Ω‖ = 1)
    (hs : ∀ l, Ω l ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s)
    (h1 : toEuclideanLin Φ.hamiltonian Ω = (E₀ : ℂ) • Ω)
    (h2 : ∀ u : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B),
      (∀ l, u l ≠ 0 → (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s) → ⟪Ω, u⟫_ℂ = 0 →
        (E₀ + Δ) * ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin Φ.hamiltonian u⟫_ℂ).re) :
    IsGapped (penalizedInteraction Φ val s Δ).hamiltonian E₀ Δ ∧
      groundSpace (penalizedInteraction Φ val s Δ).hamiltonian E₀ = Submodule.span ℂ {Ω} := by
  classical
  have hH : Φ.hamiltonian.IsHermitian := isSelfAdjoint_sum _ fun j _ ↦ hh j
  rw [hamiltonian_penalizedInteraction]
  refine isGapped_add_penalty hH hΔ
    (Q := fun l ↦ (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s)
    (fun l l' h ↦ by rw [hG l l' h])
    (f := fun l ↦ ∑ v, gaussPenalty val s Δ v l)
    (fun l hl ↦ sum_eq_zero fun v _ ↦ ite_eq_left (congrFun hl v)) (fun l hl ↦ by
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hl
      refine le_trans (ite_eq_right hv).ge (single_le_sum (f := fun v ↦
        gaussPenalty val s Δ v l) (fun v _ ↦ ?_) (mem_univ v))
      rw [gaussPenalty]
      split_ifs
      exacts [le_rfl, hΔ.le]) hE hΩ hs h1 h2

omit [Fintype K] in
theorem isHermitian_penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S)
    (hh : ∀ j, (Φ.term j).IsHermitian) (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ)
    (j : K ⊕ (Fin 2 → Fin L)) : ((penalizedInteraction Φ val s Δ).term j).IsHermitian := by
  rcases j with j | v
  · exact hh j
  · exact isHermitian_potentialInteraction _ (gaussPenalty_congr val s Δ) v

omit [Fintype K] in
theorem norm_penalizedInteraction_le (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S)
    {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ j, ‖Φ.term j‖ ≤ J) (val : B → G) (s : (Fin 2 → Fin L) → G)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (j : K ⊕ (Fin 2 → Fin L)) :
    ‖(penalizedInteraction Φ val s Δ).term j‖ ≤ J + Δ := by
  rcases j with j | v
  · exact (hJ j).trans (le_add_of_nonneg_right hΔ)
  · refine norm_potentialInteraction_le (gaussPenalty_congr val s Δ) (add_nonneg hJ0 hΔ)
      (fun v l ↦ ?_) v
    rw [gaussPenalty]
    split_ifs
    · rw [abs_zero]
      exact add_nonneg hJ0 hΔ
    · rw [abs_of_nonneg hΔ]
      exact le_add_of_nonneg_left hJ0

end Penalty

end GroundStatePEPS

end LGT
