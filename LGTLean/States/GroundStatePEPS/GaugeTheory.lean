/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Gauge.Lattices.HypercubicOpenPathDistance
import LGTLean.Reduction.PenalizedGap
import LGTLean.States.GroundStatePEPS.GaussLaw

/-!
# Hamiltonians of the links of a square as Hamiltonians of the vertices

A Hamiltonian of a lattice gauge theory in 2+1 dimensions is a sum of terms on single links, on the
links of the plaquettes and possibly on the links at the vertices. With the links stored at the
vertices where they start, each of these regions meets one vertex and its nearest neighbours only
(`LGT.GroundStatePEPS.IsAround`), and is of range two on the grid.

* If the Hamiltonian has a unique ground state and a gap among all states, the ground state on the
  grid is the unique ground state of a gapped Hamiltonian of range two
  (`LGT.GroundStatePEPS.isRangeSquareGroundState_of_isAround`).
* It is enough that the gap exists among the physical states, those that obey Gauss' law with given
  static charges, if no state has a lower energy than the physical ground state
  (`LGT.GroundStatePEPS.isRangeSquareGroundState_of_physical_gap`): a penalty `Δ` for the violation
  of Gauss' law at every vertex (`LGT.GroundStatePEPS.penalizedInteraction`) gives a Hamiltonian
  with the same ground state and a gap among all states. The penalty is a device of the proof and
  not a part of the model.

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
theorem IsAround.isAdmissibleSupport {S : Finset (HypercubicOpenLink L 2)} (h : IsAround S) :
    IsAdmissibleSupport (rectangularDomain L L) 2
      ((S.image fun e ↦ (linkPos L e).1).map (rectangleSiteEquiv L L).toEmbedding) := by
  obtain ⟨hne, v, hv⟩ := h
  refine ⟨(hne.image _).map, fun x hx y hy ↦ ?_⟩
  obtain ⟨_, ha, rfl⟩ := mem_map.1 hx
  obtain ⟨_, hb, rfl⟩ := mem_map.1 hy
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  have key (e) (he : e ∈ S) : ∃ p : (squareLatticeGraph L L).Walk (linkPos L e).1 v,
      p.length ≤ 1 := by
    rcases hv e he with h1 | h1
    · subst h1
      exact ⟨SimpleGraph.Walk.nil, zero_le_one⟩
    · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil, le_rfl⟩
  obtain ⟨p, hp⟩ := key a ha'
  obtain ⟨p', hp'⟩ := key b hb'
  refine ⟨((p.append p'.reverse).map (rectangleGraphIso L L).toHom), ?_⟩
  refine ((SimpleGraph.Walk.length_map _ _).trans ((SimpleGraph.Walk.length_append _ _).trans
    (congrArg _ (SimpleGraph.Walk.length_reverse _)))).trans_le ?_
  exact Nat.add_le_add hp hp'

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

/-! ### The ground state on the grid -/

section GroundState

variable {q : ℕ} {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K]
  {S : K → Finset (HypercubicOpenLink L 2)}

/-- **The ground state of a gapped Hamiltonian of the links** with terms around the vertices, on the
grid, is the unique ground state of a gapped Hamiltonian of range two. -/
theorem isRangeSquareGroundState_of_isAround (σ : Fin q ≃ (Fin 2 → B)) (b₀ : B)
    (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S) (hS : ∀ j, IsAround (S j)) {n : ℕ}
    (hn : ∀ e, (univ.filter fun j ↦ e ∈ S j).card ≤ n) (hh : ∀ j, (Φ.term j).IsHermitian) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ j, ‖Φ.term j‖ ≤ J) {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped Φ.hamiltonian E₀ Δ)
    (hspan : groundSpace Φ.hamiltonian E₀ = Submodule.span ℂ {Ω}) :
    IsRangeSquareGroundState q 2 (((2 * n + 2 : ℕ) : ℝ) * (J + Δ)) Δ L
      (gridState (linkPos L) σ b₀ Ω) := by
  classical
  refine isRangeSquareGroundState_gridState (linkPos L) σ Φ hh hJ0 hJ (fun v ↦ ?_)
    (fun j ↦ (hS j).isAdmissibleSupport) hΔ hΩ hgap hspan b₀
  have h1 : (univ.filter fun j ↦ v ∈ (S j).image fun e ↦ (linkPos L e).1) ⊆
      univ.biUnion fun a : Fin 2 ↦ univ.filter fun j ↦ ∃ e ∈ S j, linkPos L e = (v, a) :=
    fun j hj ↦ by
      obtain ⟨e, he, h2⟩ := mem_image.1 (mem_filter.1 hj).2
      exact mem_biUnion.2 ⟨(linkPos L e).2, mem_univ _, mem_filter.2 ⟨mem_univ _, e, he,
        Prod.ext h2 rfl⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ n fun a _ ↦
    ?_).trans_eq (by simp)))
  by_cases h2 : ∃ e, linkPos L e = (v, a)
  · obtain ⟨e, he⟩ := h2
    refine (card_le_card fun j hj ↦ ?_).trans (hn e)
    obtain ⟨e', he', h3⟩ := (mem_filter.1 hj).2
    rw [(linkPos L).injective (h3.trans he.symm)] at he'
    exact mem_filter.2 ⟨mem_univ _, he'⟩
  · rw [filter_eq_empty_iff.2 fun j _ ⟨e, _, he⟩ ↦ h2 ⟨e, he⟩]
    exact Nat.zero_le _

/-! ### A penalty for the violation of Gauss' law -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The projection to the violation of Gauss' law at the vertex `v`, times `Δ`. -/
def gaussPenalty (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ) (v : Fin 2 → Fin L) :
    Matrix (HypercubicOpenLink L 2 → B) (HypercubicOpenLink L 2 → B) ℂ :=
  diagonal fun l ↦
    ((if (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v then 0 else Δ : ℝ) : ℂ)

/-- **A Hamiltonian of the links with a penalty** `Δ` for the violation of Gauss' law at every
vertex. -/
def penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S) (val : B → G)
    (s : (Fin 2 → Fin L) → G) (Δ : ℝ) :
    Interaction (fun _ : HypercubicOpenLink L 2 ↦ B)
      (Sum.elim S starLinks : K ⊕ (Fin 2 → Fin L) → Finset (HypercubicOpenLink L 2)) where
  term := Sum.elim Φ.term (gaussPenalty val s Δ)
  mem := by
    rintro (j | v)
    · exact Φ.mem j
    · refine diagonal_mem_supportedOperators fun l l' h ↦ ?_
      have h1 : (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v =
          (hypercubicOpen L 2).divergence (fun e ↦ val (l' e)) v := by
        rw [Lattice.divergence, Lattice.divergence]
        refine congrArg₂ _ (sum_congr rfl fun e _ ↦ ?_) (sum_congr rfl fun e _ ↦ ?_)
        · by_cases he : (hypercubicOpen L 2).src e = v
          · rw [h e (mem_filter.2 ⟨mem_univ e, Or.inl he⟩)]
          · rw [ite_eq_right he, ite_eq_right he]
        · by_cases he : (hypercubicOpen L 2).dst e = v
          · rw [h e (mem_filter.2 ⟨mem_univ e, Or.inr he⟩)]
          · rw [ite_eq_right he, ite_eq_right he]
      rw [h1]

theorem hamiltonian_penalizedInteraction (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S)
    (val : B → G) (s : (Fin 2 → Fin L) → G) (Δ : ℝ) :
    (penalizedInteraction Φ val s Δ).hamiltonian = Φ.hamiltonian + diagonal fun l ↦
      ((∑ v, if (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v then 0 else Δ : ℝ) :
        ℂ) := by
  rw [Interaction.hamiltonian, Fintype.sum_sum_type]
  congr 1
  ext l l'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    exact sum_congr rfl fun v _ ↦ diagonal_apply_eq _ _
  · rw [ite_eq_right h]
    exact sum_eq_zero fun v _ ↦ diagonal_apply_ne _ h

/-- A link belongs to the regions of at most two vertices. -/
theorem card_filter_starLinks_le (e : HypercubicOpenLink L 2) :
    (univ.filter fun v ↦ e ∈ starLinks v).card ≤ 2 := by
  refine (card_le_card (t := {(hypercubicOpen L 2).src e, (hypercubicOpen L 2).dst e})
    fun v hv ↦ ?_).trans card_le_two
  rcases (mem_filter.1 (mem_filter.1 hv).2).2 with h | h
  · exact mem_insert.2 (Or.inl h.symm)
  · exact mem_insert_of_mem (mem_singleton.2 h.symm)

/-- **The ground state of a gauge theory with a gap among the physical states**, on the grid, is the
unique ground state of a gapped Hamiltonian of range two. Let the Hamiltonian of the links, a sum of
terms around the vertices, connect only configurations with the same divergence, and let its energy
be at least `E₀`. Let `Ω` obey Gauss' law with the static charges `s` and have the energy `E₀`, and
let the states with Gauss' law that are orthogonal to `Ω` have energies of at least `E₀ + Δ`. -/
theorem isRangeSquareGroundState_of_physical_gap (hL : 2 ≤ L) (σ : Fin q ≃ (Fin 2 → B)) (b₀ : B)
    (Φ : Interaction (fun _ : HypercubicOpenLink L 2 ↦ B) S) (hS : ∀ j, IsAround (S j)) {n : ℕ}
    (hn : ∀ e, (univ.filter fun j ↦ e ∈ S j).card ≤ n) (hh : ∀ j, (Φ.term j).IsHermitian) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ j, ‖Φ.term j‖ ≤ J) {val : B → G} {s : (Fin 2 → Fin L) → G}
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
    IsRangeSquareGroundState q 2 (((2 * (n + 2) + 2 : ℕ) : ℝ) * (J + Δ + Δ)) Δ L
      (gridState (linkPos L) σ b₀ Ω) := by
  classical
  have hH : Φ.hamiltonian.IsHermitian := isSelfAdjoint_sum _ fun j _ ↦ hh j
  obtain ⟨h3, h4⟩ := isGapped_add_penalty hH hΔ
    (Q := fun l ↦ (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) = s)
    (fun l l' h ↦ by rw [hG l l' h])
    (f := fun l ↦ ∑ v, if (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v
      then 0 else Δ)
    (fun l hl ↦ sum_eq_zero fun v _ ↦ ite_eq_left (congrFun hl v)) (fun l hl ↦ by
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hl
      refine le_trans (ite_eq_right hv).ge (single_le_sum (f := fun v ↦
        if (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v then 0 else Δ)
          (fun v _ ↦ ?_) (mem_univ v))
      split_ifs
      exacts [le_rfl, hΔ.le]) hE hΩ hs h1 h2
  rw [← hamiltonian_penalizedInteraction] at h3 h4
  refine isRangeSquareGroundState_of_isAround σ b₀ (penalizedInteraction Φ val s Δ) ?_ (fun e ↦ ?_)
    ?_ (add_nonneg hJ0 hΔ.le) ?_ hΔ hΩ h3 h4
  · rintro (j | v)
    · exact hS j
    · exact isAround_starLinks hL v
  · rw [card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    exact Nat.add_le_add (hn e) (card_filter_starLinks_le e)
  · rintro (j | v)
    · exact hh j
    · exact isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _
  · rintro (j | v)
    · exact (hJ j).trans (le_add_of_nonneg_right hΔ.le)
    · change ‖diagonal _‖ ≤ _
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (add_nonneg hJ0 hΔ.le)]
      intro l
      rw [Complex.norm_real]
      split_ifs
      · rw [norm_zero]
        exact add_nonneg hJ0 hΔ.le
      · rw [Real.norm_of_nonneg hΔ.le]
        exact le_add_of_nonneg_left hJ0

end GroundState

end GroundStatePEPS

end LGT
