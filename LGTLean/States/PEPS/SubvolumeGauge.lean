/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.OnsiteEnergy
import LGTLean.Net.ProductTerms.ShiftTerms
import LGTLean.States.PEPS.StrongCouplingPEPS

/-!
# A sub-volume law for abelian gauge theories in the plane, uniform in the cutoff

An abelian gauge theory on the `L × L` square lattice in the flux basis, with the fluxes cut off at
a finite set `A`, has the Hamiltonian `∑_e f(l_e) + c ∑_p (U_p + U_p†)`: an on-site energy, which
grows with the flux, and plaquette terms, which are products of shifts of single links. With the two
outgoing links of a vertex as one spin it satisfies the hypotheses of
`LGT.SubvolumeLaw.exists_regionEntropy_le_rpow_of_onsite`. Hence, at every coupling, if the ground
state is unique with a gap `Δ` on the full link space, then the entropy of the links of a square of
side `r` is at most `C r^(1 + e₀)`, `e₀ < 1`, **with constants that depend neither on the cutoff `A`
nor on `L`** (`LGT.PlanarLinks.exists_regionEntropy_le_rpow_abelian`).

The area law `LGT.PlanarLinks.exists_areaLaw_of_gapped` has the better power of `r` and a constant
that depends on the cutoff.

The Hamiltonian may contain a term `λ (1 - Re ∏_e φ_e(l_e))` for every vertex, with phases `φ_e` on
the links that begin or end there. With `φ_e(l) = exp(± 2π i l / K)` it penalizes static charges
that are not multiples of `K`; `LGTLean/Examples/CompactQEDSquarePenalty.lean` uses it to pass to
the states that obey the Gauss law.

**Scope.** The gap, uniform in the size of the lattice, is a hypothesis on all states of the links.
The regions are squares and rectangles of vertices with their outgoing links.

## Main definitions

* `LGT.PlanarLinks.boxLinks` — the outgoing links of the vertices in a rectangle.

## Main results

* `LGT.PlanarLinks.exists_regionEntropy_le_rpow_abelian` — **the sub-volume law**.
-/

open ManyBody Matrix LGT.ProductTerms LGT.SubvolumeLaw LGT.AbelianFlux LGT.StrongCoupling
open TNLean.PEPS.Approximation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace PlanarLinks

variable {L : ℕ}

variable (L) in
/-- The vertices of the `L × L` lattice in a rectangle of the plane. -/
def boxVertices (Q : IntRect) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun v ↦ rectangleEmbedding v ∈ Q.toFinset

variable (L) in
/-- The outgoing links of the vertices of the `L × L` lattice in a rectangle of the plane. -/
def boxLinks (Q : IntRect) : Finset (Link L) := boxVertices L Q ×ˢ Finset.univ

theorem map_boxVertices (Q : IntRect) :
    (boxVertices L Q).map (rectangleSiteEquiv L L).toEmbedding = rectRegion Finset.univ Q := by
  ext u
  obtain ⟨v, rfl⟩ := (rectangleSiteEquiv L L).surjective u
  simp [boxVertices, mem_rectRegion]

section Abelian

variable {F : Type} [AddCommGroup F] [DecidableEq F] {A : Finset F}

/-- The links that begin or end at a vertex. -/
def vertexStar (x : Fin (L + 1) × Fin (L + 1)) : Finset (Link L) :=
  Finset.univ.filter fun e ↦ (squareLinks L).src e = x ∨ (squareLinks L).dst e = x

theorem mem_vertices_star {x : Fin (L + 1) × Fin (L + 1)} {u : SquareLatticeVertex L L} :
    rectangleSiteEquiv L L u ∈ vertices (vertexStar x) ↔
      ((u.1 : ℕ) = x.1 ∧ (u.2 : ℕ) = x.2) ∨ ((u.1 : ℕ) + 1 = x.1 ∧ (u.2 : ℕ) = x.2) ∨
        ((u.1 : ℕ) = x.1 ∧ (u.2 : ℕ) + 1 = x.2) := by
  have h0 := squareLinks_dst_zero u
  have h1 := squareLinks_dst_one u
  simp only [vertices, Finset.mem_image, vertexStar, Finset.mem_filter, Finset.mem_univ, true_and,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨⟨v, b⟩, he, rfl⟩
    rcases he with he | he
    · exact Or.inl ⟨congrArg (fun y ↦ (y.1 : ℕ)) he, congrArg (fun y ↦ (y.2 : ℕ)) he⟩
    · fin_cases b
      · refine Or.inr (Or.inl ?_)
        rw [← he]
        change _ = (((squareLinks L).dst (v, 0)).1 : ℕ) ∧ _ = (((squareLinks L).dst (v, 0)).2 : ℕ)
        rw [h0]
        simp
      · refine Or.inr (Or.inr ?_)
        rw [← he]
        change _ = (((squareLinks L).dst (v, 1)).1 : ℕ) ∧ _ = (((squareLinks L).dst (v, 1)).2 : ℕ)
        rw [h1]
        simp
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩)
    · exact ⟨(u, 0), Or.inl (Prod.ext (Fin.ext h2) (Fin.ext h3)), rfl⟩
    · refine ⟨(u, 0), Or.inr ?_, rfl⟩
      rw [h0]
      exact Prod.ext (Fin.ext (by simpa using h2)) (Fin.ext (by simpa using h3))
    · refine ⟨(u, 1), Or.inr ?_, rfl⟩
      rw [h1]
      exact Prod.ext (Fin.ext (by simpa using h2)) (Fin.ext (by simpa using h3))

/-- The vertices of the links at a vertex are within distance two of each other. -/
theorem isAdmissibleSupport_star {x : Fin (L + 1) × Fin (L + 1)}
    (hx : (vertices (vertexStar x)).Nonempty) :
    IsAdmissibleSupport (rectangularDomain L L) 2 (vertices (vertexStar x)) := by
  -- a vertex that is equal or adjacent to all of them
  obtain ⟨c, hc⟩ : ∃ c : SquareLatticeVertex L L, ∀ y ∈ vertices (vertexStar x),
      ∃ w : (planeDomainGraph (rectangularDomain L L)).Walk y (rectangleSiteEquiv L L c),
        w.length ≤ 1 := by
    obtain ⟨y₀, hy₀⟩ := hx
    obtain ⟨u₀, rfl⟩ := (rectangleSiteEquiv L L).surjective y₀
    by_cases hin : (x.1 : ℕ) < L ∧ (x.2 : ℕ) < L
    · refine ⟨(⟨x.1, hin.1⟩, ⟨x.2, hin.2⟩), fun y hy ↦ ?_⟩
      obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective y
      rcases mem_vertices_star.1 hy with ⟨h1, h2⟩ | h1 | h1
      · have : u = (⟨x.1, hin.1⟩, ⟨x.2, hin.2⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        subst this
        exact ⟨.nil, Nat.zero_le 1⟩
      all_goals
        have h : (planeDomainGraph (rectangularDomain L L)).Adj (rectangleSiteEquiv L L u)
            (rectangleSiteEquiv L L (⟨x.1, hin.1⟩, ⟨x.2, hin.2⟩)) := by
          simp only [planeDomainGraph, rectangleSiteEquiv_val, rectangleEmbedding]
          norm_cast
          omega
        exact ⟨h.toWalk, by simp⟩
    · refine ⟨u₀, fun y hy ↦ ?_⟩
      obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective y
      have h1 := mem_vertices_star.1 hy
      have h2 := mem_vertices_star.1 hy₀
      have h3 := u.1.isLt
      have h4 := u.2.isLt
      have h5 := u₀.1.isLt
      have h6 := u₀.2.isLt
      have : u = u₀ := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst this
      exact ⟨.nil, Nat.zero_le 1⟩
  refine ⟨hx, fun y hy z hz ↦ ?_⟩
  obtain ⟨w, hw⟩ := hc y hy
  obtain ⟨w', hw'⟩ := hc z hz
  refine ⟨w.append w'.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-- A set of at least two vertices belongs to the links of at most one vertex. -/
theorem eq_of_vertices_star_eq {x x' : Fin (L + 1) × Fin (L + 1)}
    (h : vertices (vertexStar x) = vertices (vertexStar x')) {y z : ↥(rectangularDomain L L)}
    (hy : y ∈ vertices (vertexStar x)) (hz : z ∈ vertices (vertexStar x)) (hyz : y ≠ z) :
    x = x' := by
  obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective y
  obtain ⟨v, rfl⟩ := (rectangleSiteEquiv L L).surjective z
  have huv : ¬((u.1 : ℕ) = v.1 ∧ (u.2 : ℕ) = v.2) := fun h' ↦
    hyz (by rw [show u = v from Prod.ext (Fin.ext h'.1) (Fin.ext h'.2)])
  have hu := u.1.isLt
  have hu' := u.2.isLt
  have hv := v.1.isLt
  have hv' := v.2.isLt
  have h1 := mem_vertices_star.1 hy
  have h2 := mem_vertices_star.1 hz
  have h3 := mem_vertices_star.1 (h ▸ hy)
  have h4 := mem_vertices_star.1 (h ▸ hz)
  -- the vertices themselves belong to the sets
  have h5 : ∀ {a b : Fin (L + 1) × Fin (L + 1)}, vertices (vertexStar a) = vertices (vertexStar b) →
      (a.1 : ℕ) < L → (a.2 : ℕ) < L → (a.1 : ℕ) ≤ b.1 ∧ (a.2 : ℕ) ≤ b.2 := by
    intro a b hab ha ha'
    have h6 := (mem_vertices_star (x := a) (u := (⟨a.1, ha⟩, ⟨a.2, ha'⟩))).2 (Or.inl ⟨rfl, rfl⟩)
    have h7 := mem_vertices_star.1 (hab ▸ h6)
    simp only at h7
    omega
  have h8 := h5 h (by omega) (by omega)
  have h9 := h5 h.symm (by omega) (by omega)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The relation between the states of the two outgoing links of a vertex `u` in a shift of the
fluxes by `w`. -/
def shiftRel (A : Finset F) (w : Link L → F) (u : ↥(rectangularDomain L L))
    (s t : Fin (Fintype.card A ^ 2)) : Prop :=
  ∀ b, (((pairEquiv A).symm s b : A) : F) =
    ((pairEquiv A).symm t b : A) + w ((rectangleSiteEquiv L L).symm u, b)

omit [DecidableEq F] in
theorem isPartialPerm_shiftRel (w : Link L → F) (u : ↥(rectangularDomain L L)) :
    IsPartialPerm (shiftRel A w u) where
  right_unique s t t' h h' := (pairEquiv A).symm.injective (funext fun b ↦ Subtype.ext
    (add_right_cancel ((h b).symm.trans (h' b))))
  left_unique s s' t h h' := (pairEquiv A).symm.injective (funext fun b ↦ Subtype.ext
    ((h b).trans (h' b).symm))

/-- The energy of the two outgoing links of a vertex. -/
def pairEnergy (A : Finset F) (f : F → ℝ) (s : Fin (Fintype.card A ^ 2)) : ℝ :=
  ∑ b, f ((pairEquiv A).symm s b : A)

/-- The vertices of a plaquette do not reduce to one vertex. -/
theorem vertices_plaquette_ne_singleton (p : Corner L) (x : ↥(rectangularDomain L L)) :
    vertices (plaquette p).links ≠ {x} := by
  intro h
  have h1 := (mem_vertices_plaquette (p := p) (u := p.val)).2 (Or.inl rfl)
  have h2 := (mem_vertices_plaquette (p := p) (u := p.right)).2 (Or.inr (Or.inl rfl))
  rw [h, Finset.mem_singleton] at h1 h2
  have h3 := (rectangleSiteEquiv L L).injective (h1.trans h2.symm)
  simp [Corner.right, Prod.ext_iff, Fin.ext_iff] at h3

/-- The product of the phases of the two outgoing links of a vertex. -/
def pairPhase (A : Finset F) (φ : Link L → F → ℂ) (u : ↥(rectangularDomain L L))
    (s : Fin (Fintype.card A ^ 2)) : ℂ :=
  ∏ b, φ ((rectangleSiteEquiv L L).symm u, b) ((pairEquiv A).symm s b : A)

/-- The data of the terms at the vertices: `φ x e` is a phase, trivial if `e` neither begins nor
ends at `x`, and trivial for the flux zero. -/
structure IsVertexPhase (φ : Fin (L + 1) × Fin (L + 1) → Link L → F → ℂ) : Prop where
  norm_le : ∀ x e a, ‖φ x e a‖ ≤ 1
  eq_one : ∀ x, ∀ e ∉ vertexStar x, ∀ a, φ x e a = 1
  zero : ∀ x e, φ x e 0 = 1

omit [DecidableEq F] in
theorem norm_pairPhase_le {φ : Link L → F → ℂ} (hφ : ∀ e a, ‖φ e a‖ ≤ 1)
    (u : ↥(rectangularDomain L L)) (s : Fin (Fintype.card A ^ 2)) : ‖pairPhase A φ u s‖ ≤ 1 := by
  rw [pairPhase, Fin.prod_univ_two, norm_mul]
  exact mul_le_one₀ (hφ _ _) (norm_nonneg _) (hφ _ _)

omit [DecidableEq F] in
theorem pairPhase_eq_one {φ : Fin (L + 1) × Fin (L + 1) → Link L → F → ℂ} (hφ : IsVertexPhase φ)
    {x : Fin (L + 1) × Fin (L + 1)} {u : ↥(rectangularDomain L L)}
    (hu : u ∉ vertices (vertexStar x))
    (s : Fin (Fintype.card A ^ 2)) : pairPhase A (φ x) u s = 1 :=
  Finset.prod_eq_one fun b _ ↦ hφ.eq_one x _ (fun he ↦ hu (by
    have := Finset.mem_image_of_mem (fun e : Link L ↦ rectangleSiteEquiv L L e.1) he
    simpa [vertices] using this)) _

open Classical in
/-- **A truncated abelian gauge theory as an interaction in the plane.** -/
def abelianInteraction (A : Finset F) (f : F → ℝ) (c : ℝ) (w : Corner L → Link L → F)
    (hw : ∀ p, ∀ e ∉ (plaquette p).links, w p e = 0) (lam : ℝ)
    (φ : Fin (L + 1) × Fin (L + 1) → Link L → F → ℂ) (hφ : IsVertexPhase φ) :
    PlaneInteraction (rectangularDomain L L) (Fintype.card A ^ 2) 2 where
  term T := ∑ x with {x} = T.1, diagonal (fun σ ↦ (pairEnergy A f (σ x) : ℂ)) +
    ∑ p with vertices (plaquette p).links = T.1,
      (c : ℂ) • (relMatrix (shiftRel A (w p)) + (relMatrix (shiftRel A (w p)))ᴴ) +
    ∑ x with vertices (vertexStar x) = T.1,
      diagonal fun σ ↦ (phaseEnergy lam (pairPhase A (φ x)) σ : ℂ)
  mem T := by
    refine add_mem (add_mem (sum_mem fun x hx ↦ ?_) (sum_mem fun p hp ↦ ?_)) (sum_mem fun x hx ↦ ?_)
    · rw [← (Finset.mem_filter.1 hx).2]
      exact diagonal_mem_supportedOperators fun σ τ h ↦ by
        rw [h x (Finset.mem_singleton_self x)]
    · rw [← (Finset.mem_filter.1 hp).2]
      have h1 : relMatrix (shiftRel A (w p)) ∈
          supportedOperators _ (vertices (plaquette p).links) := by
        refine relMatrix_mem fun u hu s t ↦ ?_
        have h2 : ∀ b, w p ((rectangleSiteEquiv L L).symm u, b) = 0 := fun b ↦
          hw p _ fun he ↦ hu (by
            have := Finset.mem_image_of_mem (fun e : Link L ↦ rectangleSiteEquiv L L e.1) he
            simpa [vertices] using this)
        rw [shiftRel]
        simp only [h2, add_zero]
        exact ⟨fun h ↦ (pairEquiv A).symm.injective (funext fun b ↦ Subtype.ext (h b)),
          fun h b ↦ by rw [h]⟩
      have h3 : (relMatrix (shiftRel A (w p)))ᴴ ∈
          supportedOperators _ (vertices (plaquette p).links) :=
        ProductTerms.conjTranspose_mem h1
      exact Subalgebra.smul_mem _ (add_mem h1 h3) _
    · rw [← (Finset.mem_filter.1 hx).2]
      refine diagonal_mem_supportedOperators fun σ τ h ↦ ?_
      rw [phaseEnergy, phaseEnergy]
      congr 4
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ vertices (vertexStar x)
      · rw [h u hu]
      · rw [pairPhase_eq_one hφ hu, pairPhase_eq_one hφ hu]

variable {f : F → ℝ} {c : ℝ} {w : Corner L → Link L → F}
  (hw : ∀ p, ∀ e ∉ (plaquette p).links, w p e = 0) {lam : ℝ}
  {φ : Fin (L + 1) × Fin (L + 1) → Link L → F → ℂ} (hφ : IsVertexPhase φ)

open Classical in
variable (A f lam φ) in
/-- The on-site energy of a vertex: the energies of its two links, and the terms of the vertices all
links of which begin there. -/
def siteEnergy (x : ↥(rectangularDomain L L)) (s : Fin (Fintype.card A ^ 2)) : ℝ :=
  pairEnergy A f s +
    ∑ y with vertices (vertexStar y) = {x}, phaseEnergy lam (pairPhase A (φ y)) fun _ ↦ s

theorem abelianInteraction_site (x : ↥(rectangularDomain L L)) :
    (abelianInteraction A f c w hw lam φ hφ).term (site 2 x) =
      diagonal fun σ ↦ (siteEnergy A f lam φ x (σ x) : ℂ) := by
  classical
  have h1 : (Finset.univ.filter fun y : ↥(rectangularDomain L L) ↦ {y} = (site 2 x).1) = {x} := by
    ext y
    simp [site]
  have h2 : (Finset.univ.filter fun p : Corner L ↦
      vertices (plaquette p).links = (site 2 x).1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun p _ ↦ vertices_plaquette_ne_singleton p x
  simp only [abelianInteraction]
  rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have h3 : ∀ y ∈ Finset.univ.filter (fun y : Fin (L + 1) × Fin (L + 1) ↦
      vertices (vertexStar y) = (site 2 x).1),
      (diagonal fun σ : ↥(rectangularDomain L L) → Fin (Fintype.card A ^ 2) ↦
        (phaseEnergy lam (pairPhase A (φ y)) σ : ℂ)) =
        diagonal fun σ ↦ (phaseEnergy lam (pairPhase A (φ y)) (fun _ ↦ σ x) : ℂ) := fun y hy ↦ by
    congr 1
    funext σ
    rw [phaseEnergy, phaseEnergy]
    congr 4
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ vertices (vertexStar y)
    · rw [(Finset.mem_filter.1 hy).2] at hu
      rw [Finset.mem_singleton.1 hu]
    · rw [pairPhase_eq_one hφ hu, pairPhase_eq_one hφ hu]
  rw [Finset.sum_congr rfl h3]
  ext σ τ
  rw [Matrix.add_apply, Matrix.sum_apply]
  by_cases hστ : σ = τ
  · subst hστ
    simp only [diagonal_apply_eq, siteEnergy, site]
    push_cast
    rfl
  · simp [diagonal_apply_ne _ hστ]

/-- The plaquette terms and the terms of the vertices across a cut are sums of few products,
whatever the cutoff. -/
theorem hasProductTerms_abelianInteraction (hlam : 0 ≤ lam) :
    HasProductTerms (n := fun _ : ↥(rectangularDomain L L) ↦ Fintype.card A ^ 2)
      (abelianInteraction A f c w hw lam φ hφ).term (fun X ↦ X.1) (2 * |c| + 2 * lam + 1) 3 := by
  classical
  have hcross : ∀ B, ∀ T ∈ crossingTerms (fun X : AdmissibleSupport (rectangularDomain L L) 2 ↦
      X.1) B, ∃ X Y, (abelianInteraction A f c w hw lam φ hφ).term T = X + Y ∧
        (X = 0 ∨ ∃ p, X =
          (c : ℂ) • (relMatrix (shiftRel A (w p)) + (relMatrix (shiftRel A (w p)))ᴴ)) ∧
        (Y = 0 ∨ ∃ x, Y = diagonal fun σ ↦ (phaseEnergy lam (pairPhase A (φ x)) σ : ℂ)) := by
    intro B T hT
    obtain ⟨⟨y, hy, hyB⟩, ⟨z, hz, hzB⟩⟩ := mem_crossingTerms.1 hT
    have hyz : y ≠ z := fun h ↦ hzB (h ▸ hyB)
    have h1 : (Finset.univ.filter fun x : ↥(rectangularDomain L L) ↦ {x} = T.1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x _ h ↦ by
        rw [← h, Finset.mem_singleton] at hy hz
        exact hyz (hy.trans hz.symm)
    refine ⟨∑ p with vertices (plaquette p).links = T.1,
        (c : ℂ) • (relMatrix (shiftRel A (w p)) + (relMatrix (shiftRel A (w p)))ᴴ),
      ∑ x with vertices (vertexStar x) = T.1,
        diagonal fun σ ↦ (phaseEnergy lam (pairPhase A (φ x)) σ : ℂ),
      by simp only [abelianInteraction]; rw [h1, Finset.sum_empty, zero_add], ?_, ?_⟩
    · rcases (Finset.univ.filter fun p : Corner L ↦
        vertices (plaquette p).links = T.1).eq_empty_or_nonempty with h2 | ⟨p, hp⟩
      · exact Or.inl (by rw [h2, Finset.sum_empty])
      · refine Or.inr ⟨p, ?_⟩
        rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun p' hp' ↦ vertices_plaquette_injective
          ((Finset.mem_filter.1 hp').2.trans (Finset.mem_filter.1 hp).2.symm)⟩,
          Finset.sum_singleton]
    · rcases (Finset.univ.filter fun x : Fin (L + 1) × Fin (L + 1) ↦
        vertices (vertexStar x) = T.1).eq_empty_or_nonempty with h2 | ⟨x, hx⟩
      · exact Or.inl (by rw [h2, Finset.sum_empty])
      · refine Or.inr ⟨x, ?_⟩
        have hx' := (Finset.mem_filter.1 hx).2
        rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun x' hx'' ↦ eq_of_vertices_star_eq
          ((Finset.mem_filter.1 hx'').2.trans hx'.symm)
          (by rw [(Finset.mem_filter.1 hx'').2]; exact hy)
          (by rw [(Finset.mem_filter.1 hx'').2]; exact hz) hyz⟩, Finset.sum_singleton]
  have hc := abs_nonneg c
  have hphase : ∀ x u (s : Fin (Fintype.card A ^ 2)), ‖pairPhase A (φ x) u s‖ ≤ 1 := fun x u s ↦
    norm_pairPhase_le (hφ.norm_le x) u s
  have hzero : ∀ B : Finset ↥(rectangularDomain L L), Matrix.HasProductDecomposition
      (cutOperator B (0 : Matrix (↥(rectangularDomain L L) → Fin (Fintype.card A ^ 2)) _ ℂ)) 0 0 :=
    fun B ↦ ⟨0, Fin.elim0, Fin.elim0, le_rfl, by simp [cutOperator], fun a ↦ a.elim0⟩
  refine ⟨(abelianInteraction A f c w hw lam φ hφ).mem, fun T ↦ ?_, by positivity, by norm_num,
    fun B T hT ↦ ?_, fun B T hT ↦ ?_⟩
  · simp only [abelianInteraction]
    refine IsHermitian.add (IsHermitian.add ?_ ?_) ?_
    · rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun x _ ↦ isHermitian_diagonal_of_self_adjoint _
        (funext fun σ ↦ Complex.conj_ofReal _)
    · rw [IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
      simp
    · rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun x _ ↦ isHermitian_diagonal_of_self_adjoint _
        (funext fun σ ↦ Complex.conj_ofReal _)
  · obtain ⟨X, Y, h, hX, hY⟩ := hcross B T hT
    have h1 : ‖X‖ ≤ 2 * |c| := by
      rcases hX with rfl | ⟨p, rfl⟩
      · rw [norm_zero]
        positivity
      · exact norm_smul_add_le (fun u ↦ isPartialPerm_shiftRel (w p) u) c
    have h2 : ‖Y‖ ≤ 2 * lam := by
      rcases hY with rfl | ⟨x, rfl⟩
      · rw [norm_zero]
        positivity
      · exact norm_phaseEnergy_le hlam (hphase x)
    rw [h]
    exact (norm_add_le _ _).trans (by linarith)
  · obtain ⟨X, Y, h, hX, hY⟩ := hcross B T hT
    have h1 : Matrix.HasProductDecomposition (cutOperator B X) (2 * |c| + 2 * lam + 1) 4 := by
      rcases hX with rfl | ⟨p, rfl⟩
      · obtain ⟨M, a, b, h1, h2, h3⟩ := hzero B
        exact ⟨M, a, b, h1.trans (by norm_num), h2, fun i ↦ (h3 i).trans (by positivity)⟩
      · obtain ⟨M, a, b, h1, h2, h3⟩ :=
          hasProductDecomposition_smul_add (fun u ↦ isPartialPerm_shiftRel (w p) u) c B
        exact ⟨M, a, b, h1, h2, fun i ↦ (h3 i).trans (by linarith)⟩
    have h2 : Matrix.HasProductDecomposition (cutOperator B Y) (2 * |c| + 2 * lam + 1) 3 := by
      rcases hY with rfl | ⟨x, rfl⟩
      · obtain ⟨M, a, b, h1, h2, h3⟩ := hzero B
        exact ⟨M, a, b, h1.trans (by norm_num), h2, fun i ↦ (h3 i).trans (by positivity)⟩
      · obtain ⟨M, a, b, h1, h2, h3⟩ := hasProductDecomposition_phaseEnergy hlam (hphase x) B
        exact ⟨M, a, b, h1, h2, fun i ↦ (h3 i).trans (by linarith)⟩
    rw [h, show cutOperator B (X + Y) = cutOperator B X + cutOperator B Y from rfl]
    exact h1.add h2 le_rfl le_rfl (by norm_num)

/-- The interaction in the plane is the truncated Hamiltonian. -/
theorem hamiltonian_abelianInteraction {T : Module.End ℂ ((Link L → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, (c : ℂ) • (raise (w p) + lower (w p)) +
        diagEnd fun l ↦ ((∑ x, lam * (1 - (∏ e, φ x e (l e)).re) : ℝ) : ℂ)) :
    (abelianInteraction A f c w hw lam φ hφ).hamiltonian =
      reindex (planeEquiv L A) (planeEquiv L A) (configMatrix A T) := by
  classical
  have h1 : (abelianInteraction A f c w hw lam φ hφ).hamiltonian =
      ∑ x, diagonal (fun σ ↦ (pairEnergy A f (σ x) : ℂ)) +
        ∑ p, (c : ℂ) • (relMatrix (shiftRel A (w p)) + (relMatrix (shiftRel A (w p)))ᴴ) +
        ∑ x, diagonal fun σ ↦ (phaseEnergy lam (pairPhase A (φ x)) σ : ℂ) := by
    rw [LocalInteraction.hamiltonian]
    simp only [abelianInteraction]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · rw [← Finset.sum_fiberwise Finset.univ (fun x : ↥(rectangularDomain L L) ↦ site 2 x)]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [site, Subtype.ext_iff]
    · rw [← Finset.sum_fiberwise Finset.univ (fun p : Corner L ↦
        (⟨_, isAdmissibleSupport_plaquette p⟩ : AdmissibleSupport (rectangularDomain L L) 2))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [Subtype.ext_iff]
    · simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : (vertices (vertexStar x)).Nonempty
      · rw [Finset.sum_eq_single ⟨_, isAdmissibleSupport_star hx⟩]
        · rw [ite_eq_left rfl]
        · exact fun T _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h.symm)
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun h ↦
          hx (by rw [h]; exact T.2.1)]
        symm
        rw [← diagonal_zero]
        congr 1
        funext σ
        rw [phaseEnergy, Finset.prod_eq_one fun u _ ↦ pairPhase_eq_one hφ (fun hu ↦ hx ⟨u, hu⟩) _]
        simp
  rw [h1, hT]
  ext σ τ
  have hrel : ∀ (p : Corner L) (σ τ : ↥(rectangularDomain L L) → Fin (Fintype.card A ^ 2)),
      (∀ u, shiftRel A (w p) u (σ u) (τ u)) ↔
        (fun e ↦ (((planeEquiv L A).symm τ e : A) : F)) + w p =
          fun e ↦ (((planeEquiv L A).symm σ e : A) : F) := fun p σ τ ↦ by
    constructor
    · intro h
      funext e
      have := h (rectangleSiteEquiv L L e.1) e.2
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    · intro h u b
      have := congrFun h ((rectangleSiteEquiv L L).symm u, b)
      simp only [Pi.add_apply, planeEquiv_symm_apply, Equiv.apply_symm_apply] at this
      exact this.symm
  rw [reindex_apply, submatrix_apply, configMatrix, of_apply, LinearMap.add_apply,
    LinearMap.add_apply, Finsupp.add_apply, Finsupp.add_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, LinearMap.sum_apply,
    Finsupp.finsetSum_apply]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [diagEnd_apply]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [diagonal_apply_eq, Finsupp.single_eq_same, mul_one]
      rw [← Complex.ofReal_sum]
      congr 1
      rw [← (rectangleSiteEquiv L L).sum_comp]
      exact (Fintype.sum_prod_type fun e : Link L ↦
        f (((planeEquiv L A).symm σ e : A) : F)).symm
    · have h2 : ¬ (fun e ↦ (((planeEquiv L A).symm τ e : A) : F)) =
          fun e ↦ (((planeEquiv L A).symm σ e : A) : F) := fun h ↦
        hστ ((planeEquiv L A).symm.injective (funext fun e ↦ Subtype.ext (congrFun h e).symm))
      rw [Finsupp.single_eq_of_ne (Ne.symm h2), mul_zero]
      exact Finset.sum_eq_zero fun x _ ↦ diagonal_apply_ne _ hστ
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, relMatrix_apply, relMatrix_apply,
      LinearMap.smul_apply, LinearMap.add_apply, raise_single, lower_single, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    congr 2
    · exact if_congr ((hrel p σ τ).trans eq_comm) rfl rfl
    · rw [apply_ite star, star_one, star_zero]
      refine if_congr ((hrel p τ σ).trans ?_) rfl rfl
      rw [eq_sub_iff_add_eq]
  · rw [diagEnd_apply]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [diagonal_apply_eq, Finsupp.single_eq_same, mul_one]
      rw [← Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h2 : ∏ u, pairPhase A (φ x) u (σ u) =
          ∏ e, φ x e (((planeEquiv L A).symm σ e : A) : F) := by
        rw [← (rectangleSiteEquiv L L).prod_comp]
        refine Eq.trans (Finset.prod_congr rfl fun v _ ↦ ?_) (Fintype.prod_prod_type
          fun e : Link L ↦ φ x e (((planeEquiv L A).symm σ e : A) : F)).symm
        rw [pairPhase, Equiv.symm_apply_apply]
        rfl
      rw [phaseEnergy, h2]
    · have h2 : ¬ (fun e ↦ (((planeEquiv L A).symm τ e : A) : F)) =
          fun e ↦ (((planeEquiv L A).symm σ e : A) : F) := fun h ↦
        hστ ((planeEquiv L A).symm.injective (funext fun e ↦ Subtype.ext (congrFun h e).symm))
      rw [Finsupp.single_eq_of_ne (Ne.symm h2), mul_zero]
      exact Finset.sum_eq_zero fun x _ ↦ diagonal_apply_ne _ hστ

/-- **A sub-volume law for abelian gauge theories in the plane, uniform in the cutoff.** Let `f` be
an energy of the fluxes with `f 0 = 0` and `∑ a, exp (-β f a) ≤ Z` for every finite set of fluxes,
`c` a coupling, `λ ≥ 0` and `Δ > 0`. There are `C ≥ 0` and `e₀ ∈ (0, 1)` such that for every `L`,
every finite set `A` of fluxes that contains `0`, and every ground state `χ` of the theory

`∑_e f(l_e) + c ∑_p (|l + w_p⟩⟨l| + |l - w_p⟩⟨l|) + λ ∑_x (1 - Re ∏_e φ_{x,e}(l_e))`

with the fluxes in `A`, on the links of the `L × L` square lattice: if `χ` is unique with a gap `Δ`,
then for every rectangle `Q` the entropy of `χ` on the outgoing links of the vertices in `Q` is at
most `C size(Q)^(1 + e₀)`. Here `φ_{x,e}` are phases of the links that begin or end at `x`; for
`λ = 0` the last term is absent.

The constants depend on `f` through `β` and `Z` only; they do not depend on `A` or `L`. -/
theorem exists_regionEntropy_le_rpow_abelian {f : F → ℝ} (hf0 : f 0 = 0) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {Δ : ℝ} (hΔ : 0 < Δ) {β Z : ℝ} (hβ : 0 ≤ β)
    (hZ : ∀ A : Finset F, ∑ a ∈ A, Real.exp (-(β * f a)) ≤ Z) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (L : ℕ) (A : Finset F), 0 ∈ A → ∀ (w : Corner L → Link L → F)
        (φ : Fin (L + 1) × Fin (L + 1) → Link L → F → ℂ) (T : Module.End ℂ ((Link L → F) →₀ ℂ)),
        (∀ p, ∀ e ∉ (plaquette p).links, w p e = 0) → IsVertexPhase φ →
        T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
          ∑ p, (c : ℂ) • (raise (w p) + lower (w p)) +
            diagEnd (fun l ↦ ((∑ x, lam * (1 - (∏ e, φ x e (l e)).re) : ℝ) : ℂ)) →
        ∀ (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ A)), ‖χ‖ = 1 →
          IsGapped (configMatrix A T) E₀ Δ →
          groundSpace (configMatrix A T) E₀ = Submodule.span ℂ {χ} → ∀ Q : IntRect,
            regionEntropy χ (boxLinks L Q) ≤ C * (Q.size : ℝ) ^ (1 + e₀) := by
  classical
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_regionEntropy_le_rpow_of_onsite 2 3
    (J := 2 * |c| + 2 * lam + 1) (by positivity) hΔ hβ (Z ^ 2)
  refine ⟨C, e₀, hC, h0, h1, fun L A hA w φ T hw hφ hT E₀ χ hχ hgap hspan Q ↦ ?_⟩
  have hH := hamiltonian_abelianInteraction (A := A) hw hφ hT
  rw [boxLinks, ← regionEntropy_vertices, map_boxVertices]
  refine H _ _ (abelianInteraction A f c w hw lam φ hφ)
    (hasProductTerms_abelianInteraction hw hφ hlam)
    (fun _ ↦ pairEquiv A fun _ ↦ ⟨0, hA⟩) (siteEnergy A f lam φ) (fun x ↦ ?_)
    (abelianInteraction_site hw hφ) (fun x ↦ ?_) E₀ _ ?_ ?_ ?_ Q
  · rw [siteEnergy, pairEnergy, Finset.sum_eq_zero fun b _ ↦ by simp [hf0], zero_add]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [phaseEnergy, Finset.prod_eq_one fun u _ ↦ ?_]
    · simp
    · exact Finset.prod_eq_one fun b _ ↦ by
        rw [Equiv.symm_apply_apply]
        exact hφ.zero y _
  · have h2 : ∑ s, Real.exp (-(β * pairEnergy A f s)) =
        (∑ a : A, Real.exp (-(β * f a))) ^ 2 := by
      rw [Fintype.sum_pow, ← (pairEquiv A).sum_comp]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [pairEnergy, Equiv.symm_apply_apply, ← Real.exp_sum, Finset.mul_sum,
        Finset.sum_neg_distrib]
    calc ∑ s, Real.exp (-(β * siteEnergy A f lam φ x s))
        ≤ ∑ s, Real.exp (-(β * pairEnergy A f s)) := by
          refine Finset.sum_le_sum fun s _ ↦ Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_left ?_ hβ))
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ ↦ phaseEnergy_nonneg hlam
            (fun u s ↦ norm_pairPhase_le (hφ.norm_le y) u s) _)
      _ ≤ Z ^ 2 := by
          rw [h2, Finset.sum_coe_sort A fun a ↦ Real.exp (-(β * f a))]
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hZ A) 2
  · rw [LinearIsometryEquiv.norm_map, hχ]
  · rw [hH, isGapped_reindex_iff]
    exact hgap
  · rw [hH]
    exact groundSpace_reindex_eq_span _ hspan

end Abelian

end PlanarLinks

end LGT

end
