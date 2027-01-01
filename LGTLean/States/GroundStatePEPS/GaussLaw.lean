/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.States.GroundStatePEPS.GridConstraint

/-!
# Gauss' law on projected entangled pair states

The links of the square `{0, …, L - 1}²` are its edges (`LGT.GroundStatePEPS.linkEdgeEquiv`). Every
vertex carries the variables of the link to its right and of the link above it
(`LGT.GroundStatePEPS.linkPos`), and a state of the links is a projected entangled pair state if it
is one for this distribution of the links, with the edges of the square as bonds
(`LGT.GroundStatePEPS.IsLinkPEPS`).

Let the variables of the links have values in a finite set `B` of electric fluxes. The flux on a
link is known at the vertex where the link starts; if the bond hands it over to the other end,
Gauss' law becomes a condition at every vertex on the variables of the vertex and on the labels of
its bonds: a local constraint with `|B|` labels (`LGT.GroundStatePEPS.isLocalConstraint_gauss`; with
charged matter at the vertices, `LGT.GroundStatePEPS.isLocalConstraint_of_divergence`). Hence the
projection of a projected entangled pair state to Gauss' law, with any static charges, is a
projected entangled pair state with `|B|` times the bond dimension
(`LGTLean/States/GroundStatePEPS/GridConstraint.lean`).
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation

noncomputable section

namespace LGT

namespace GroundStatePEPS

/-! ### The links of the square at the vertices of the grid -/

section Links

variable {L : ℕ}

/-- A vertex of the hypercubic lattice in two dimensions as a vertex of the square. -/
def vertexEquiv (L : ℕ) : (Fin 2 → Fin L) ≃ SquareLatticeVertex L L := finTwoArrowEquiv (Fin L)

theorem vertexEquiv_apply (x : Fin 2 → Fin L) : vertexEquiv L x = (x 0, x 1) := rfl

/-- **A link sits at the vertex where it starts**: every vertex has the link to its right and the
link above it. -/
def linkPos (L : ℕ) : HypercubicOpenLink L 2 ↪ SquareLatticeVertex L L × Fin 2 where
  toFun e := (vertexEquiv L e.1.1, e.1.2)
  inj' _ _ h := Subtype.ext (Prod.ext ((vertexEquiv L).injective (Prod.ext_iff.1 h).1)
    (Prod.ext_iff.1 h).2)

theorem vertexEquiv_step_zero (x : Fin 2 → Fin L) (h : (x 0 : ℕ) + 1 < L) :
    vertexEquiv L (hypercubicOpenStep x 0 h) = (⟨x 0 + 1, h⟩, x 1) := by
  exact Prod.ext (Fin.ext (hypercubicOpenStep_self x 0 h))
    (hypercubicOpenStep_of_ne x h (show (1 : Fin 2) ≠ 0 by decide))

theorem vertexEquiv_step_one (x : Fin 2 → Fin L) (h : (x 1 : ℕ) + 1 < L) :
    vertexEquiv L (hypercubicOpenStep x 1 h) = (x 0, ⟨x 1 + 1, h⟩) := by
  exact Prod.ext (hypercubicOpenStep_of_ne x h (show (0 : Fin 2) ≠ 1 by decide))
    (Fin.ext (hypercubicOpenStep_self x 1 h))

/-- The link as an edge of the square. -/
def linkEdge (e : HypercubicOpenLink L 2) : Edge (squareLatticeGraph L L) :=
  ⟨(vertexEquiv L e.1.1, vertexEquiv L (hypercubicOpenStep e.1.1 e.1.2 e.2)), by
    obtain ⟨⟨x, μ⟩, h⟩ := e
    dsimp only at h ⊢
    fin_cases μ
    · have h1 := vertexEquiv_step_zero x h
      refine ⟨Prod.Lex.toLex_lt_toLex.2 (Or.inl (Fin.lt_def.2 ?_)), Or.inl ⟨?_, Or.inl ?_⟩⟩
      · exact (Nat.lt_succ_self _).trans_eq (congrArg (fun p ↦ (p.1 : ℕ)) h1).symm
      · exact (congrArg Prod.snd h1).symm
      · exact (congrArg (fun p ↦ (p.1 : ℕ)) h1).symm
    · have h1 := vertexEquiv_step_one x h
      refine ⟨Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, Fin.lt_def.2 ?_⟩), Or.inr ⟨?_, Or.inl ?_⟩⟩
      · exact (congrArg Prod.fst h1).symm
      · exact (Nat.lt_succ_self _).trans_eq (congrArg (fun p ↦ (p.2 : ℕ)) h1).symm
      · exact (congrArg Prod.fst h1).symm
      · exact (congrArg (fun p ↦ (p.2 : ℕ)) h1).symm⟩

theorem linkEdge_bijective : Function.Bijective (linkEdge (L := L)) := by
  constructor
  · intro e e' h
    have h1 := congrArg Subtype.val h
    have h2 := (vertexEquiv L).injective (congrArg Prod.fst h1)
    have h3 := (vertexEquiv L).injective (congrArg Prod.snd h1)
    refine eq_of_hypercubicOpen_pair_eq (e := e) (e' := e') ?_
    exact congrArg₂ (fun a b ↦ ({a, b} : Set (Fin 2 → Fin L))) h2 h3
  · rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, hlt, hadj⟩
    have hlt' := Prod.Lex.toLex_lt_toLex.1 hlt
    simp only [Fin.lt_def] at hlt'
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      subst h1
      have h3 : (a : ℕ) + 1 = a' := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      refine ⟨⟨(![a, b], 0), by change (a : ℕ) + 1 < L; have := a'.2; omega⟩, Subtype.ext ?_⟩
      refine Prod.ext rfl ?_
      change vertexEquiv L (hypercubicOpenStep ![a, b] 0 _) = _
      rw [vertexEquiv_step_zero]
      exact Prod.ext (Fin.ext h3) rfl
    · dsimp only at h1 h2
      subst h1
      have h3 : (b : ℕ) + 1 = b' := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      refine ⟨⟨(![a, b], 1), by change (b : ℕ) + 1 < L; have := b'.2; omega⟩, Subtype.ext ?_⟩
      refine Prod.ext rfl ?_
      change vertexEquiv L (hypercubicOpenStep ![a, b] 1 _) = _
      rw [vertexEquiv_step_one]
      exact Prod.ext rfl (Fin.ext h3)

/-- **The links are the edges of the square.** -/
def linkEdgeEquiv (L : ℕ) : HypercubicOpenLink L 2 ≃ Edge (squareLatticeGraph L L) :=
  Equiv.ofBijective linkEdge linkEdge_bijective

end Links

/-! ### Gauss' law as a local constraint -/

section Gauss

variable {L k : ℕ} {I B G : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [AddCommGroup G]

omit [Fintype B] [DecidableEq B] in
/-- **The divergence from the variables at a vertex and the labels of its edges.** Let the variable
of the link `e` sit at the vertex where the link starts, at the place `a μ`, `μ` the direction of
the link, and let every edge carry this variable as a label. Then the divergence of the fluxes at
`v` is the flux of the links that start at `v`, read at `v`, minus the flux of the links that end at
`v`, read from the labels. -/
theorem sum_sub_sum_eq_divergence {val : B → G} {a : Fin 2 → Fin k}
    (x : SquareLatticeVertex L L → Fin k → B)
    (hx : ∀ v μ, (¬∃ e : HypercubicOpenLink L 2, linkPos L e = (v, μ)) → val (x v (a μ)) = 0)
    (v : Fin 2 → Fin L) :
    ∑ μ, val (x (vertexEquiv L v) (a μ)) -
      (∑ ie : IncidentEdge (squareLatticeGraph L L) (vertexEquiv L v),
        if ie.1.1.2 = vertexEquiv L v then
          val (x ie.1.1.1 (a ((linkEdgeEquiv L).symm ie.1).1.2)) else 0) =
      (hypercubicOpen L 2).divergence (fun e ↦ val (x (linkPos L e).1 (a (linkPos L e).2))) v := by
  rw [Lattice.divergence]
  congr 1
  · -- the links that start at `v`
    rw [← sum_filter]
    refine (sum_of_injOn (fun e : HypercubicOpenLink L 2 ↦ e.1.2) (fun e he e' he' h ↦ ?_)
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun μ _ hμ ↦ ?_) fun e he ↦ ?_).symm
    · exact Subtype.ext (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) h)
    · exact hx _ μ fun ⟨e, he⟩ ↦ hμ ⟨e, mem_coe.2 (mem_filter.2 ⟨mem_univ e,
        (vertexEquiv L).injective (congrArg Prod.fst he)⟩), congrArg Prod.snd he⟩
    · have h4 : e.1.1 = v := (mem_filter.1 he).2
      rw [← h4]
      rfl
  · -- the links that end at `v`
    have h5 : ∀ e, (if (hypercubicOpen L 2).dst e = v then
        val (x (linkPos L e).1 (a (linkPos L e).2)) else 0) =
        if (linkEdgeEquiv L e).1.2 = vertexEquiv L v then
          val (x (linkEdgeEquiv L e).1.1 (a ((linkEdgeEquiv L).symm (linkEdgeEquiv L e)).1.2))
        else 0 := fun e ↦ by
      rw [Equiv.symm_apply_apply]
      exact if_congr (vertexEquiv L).injective.eq_iff.symm rfl rfl
    rw [sum_congr rfl fun e _ ↦ h5 e, (linkEdgeEquiv L).sum_comp fun e ↦
      if e.1.2 = vertexEquiv L v then
        val (x e.1.1 (a ((linkEdgeEquiv L).symm e).1.2)) else 0]
    refine sum_of_injOn (fun ie ↦ ie.1) Subtype.val_injective.injOn
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun e _ he ↦ ite_eq_right fun h6 ↦ he ⟨⟨e, Or.inr h6⟩,
      mem_coe.2 (mem_univ _), rfl⟩) fun _ _ ↦ rfl

omit [Fintype I] [DecidableEq I] in
/-- **Gauss' law is a local constraint.** Let the variable of the link `e` sit at the vertex where
the link starts, at a place that depends on its direction only, and let a property `Q` of the
configurations be a condition at every vertex on the variables that sit there and on the divergence
of the fluxes. Then `Q` can be checked with the fluxes as the labels of the edges. -/
theorem isLocalConstraint_of_divergence {pos : I ↪ SquareLatticeVertex L L × Fin k} {b₀ : B}
    {val : B → G} (hb : val b₀ = 0) {a : Fin 2 → Fin k} {ι : HypercubicOpenLink L 2 → I}
    (hι : ∀ e, pos (ι e) = ((linkPos L e).1, a (linkPos L e).2))
    (hι' : ∀ i v μ, pos i = (v, a μ) → ∃ e, linkPos L e = (v, μ)) {Q : (I → B) → Prop}
    (C : (Fin 2 → Fin L) → (Fin k → B) → G → Prop)
    (hQ : ∀ x : SquareLatticeVertex L L → Fin k → B, (Q fun i ↦ x (pos i).1 (pos i).2) ↔
      ∀ v, C v (x (vertexEquiv L v)) ((hypercubicOpen L 2).divergence
        (fun e ↦ val (x (pos (ι e)).1 (pos (ι e)).2)) v)) :
    IsLocalConstraint pos b₀ (Fintype.card B) Q := by
  refine ⟨fun e y ↦ Fintype.equivFin B (y (a ((linkEdgeEquiv L).symm e).1.2)), fun v μ y ↦
    C ((vertexEquiv L).symm v) y (∑ μ, val (y (a μ)) -
      ∑ ie, if ie.1.1.2 = v then val ((Fintype.equivFin B).symm (μ ie)) else 0), fun x hx ↦ ?_⟩
  rw [hQ, ← (vertexEquiv L).forall_congr_right]
  refine forall_congr' fun v ↦ ?_
  simp only [Equiv.symm_apply_apply]
  rw [sum_sub_sum_eq_divergence x fun v μ h ↦ ?_]
  · simp only [hι]
  · rw [hx ⟨(v, a μ), fun ⟨i, hi⟩ ↦ h (hι' i v μ hi)⟩, hb]

/-- **A state of the links that is a projected entangled pair state** of bond dimension at most
`D`: the vertices of the square carry the link to the right and the link above. -/
abbrev IsLinkPEPS (b₀ : B) (D : ℝ) (Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)) : Prop :=
  IsGridPEPS (linkPos L) b₀ D Ψ

/-- **Gauss' law of a pure gauge theory** is a local constraint of the links. -/
theorem isLocalConstraint_gauss {b₀ : B} {val : B → G} (hb : val b₀ = 0)
    (s : (Fin 2 → Fin L) → G) : IsLocalConstraint (linkPos L) b₀ (Fintype.card B)
      fun l ↦ ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v :=
  isLocalConstraint_of_divergence hb (a := id) (ι := id) (fun _ ↦ rfl) (fun i _ _ h ↦ ⟨i, h⟩)
    (fun v _ g ↦ g = s v) fun _ ↦ Iff.rfl

end Gauss

end GroundStatePEPS

end LGT
