/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDConstraints
import LGTLean.Examples.CompactQEDCutoffEntropy
import LGTLean.Net.CrossingTermTails

/-!
# States of compact QED on the vertices of the lattice, and their cuts

The statements on the area law (`LGTLean/States/`) are about a unit vector on sites that are points
of the plane. For compact QED with the fluxes `|l_e| ≤ M_e` the site is a vertex with its two
outgoing links. Here is the change from the links to the vertices for the entropies, and the
concentration of the spectrum at a cut for the ground state of the truncated Hamiltonian.

**The tail at a cut** (`LGT.CompactQED.surprisalTail_vertexVector_le`). The logarithm of the
spectrum of the reduced state on a set `B` of vertices deviates from the entropy by more than `w`
with probability at most `2 e^{e/2} exp(-w / (32 √((1 + J/δ) 𝓑)))`, with the budget
`𝓑 ≤ 1 + 216 |∂B| (1 + 4 λ)²`. Here `λ` bounds the logarithm of the number of states of the vertices
of the terms that cross the cut. The electric energy, which is not bounded uniformly in the cutoff,
does not enter, because its terms act on one vertex. The gap `δ` is a hypothesis.

## Main definitions

* `LGT.CompactQED.vertexVector` — a state of the links as a state of the vertices.
* `LGT.CompactQED.linksOf` — the outgoing links of a set of vertices.

## Main results

* `LGT.CompactQED.regionEntropy_vertexVector`, `LGT.CompactQED.regionMutualInformation_vertexVector`
  — entropies on vertices are those on their outgoing links.
* `LGT.CompactQED.card_crossingTerms_termSupport_le` — the number of the terms that cross a cut.
* `LGT.CompactQED.surprisalTail_vertexVector_le` — **the tail at a cut**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.1, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean.
-/

open ManyBody Matrix Entropy LGT.FluxTail LGT.AbelianFlux LGT.PlanarLinks LGT.ProductTerms
open LGT.StrongCoupling LGT.PureFlux TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} {M : Link L → ℕ}

/-! ### From the links to the vertices -/

variable (M) in
/-- A state of the links, as a state of the vertices with their two outgoing links. -/
def vertexVector (χ : EuclideanSpace ℂ (Config (Window M))) : EuclideanSpace ℂ (VertexConfig M) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv M) χ

theorem norm_vertexVector (χ : EuclideanSpace ℂ (Config (Window M))) :
    ‖vertexVector M χ‖ = ‖χ‖ := LinearIsometryEquiv.norm_map _ _

/-- The outgoing links of a set of vertices. -/
def linksOf (B : Finset ↥(rectangularDomain L L)) : Finset (Link L) :=
  Finset.univ.filter fun e ↦ rectangleSiteEquiv L L e.1 ∈ B

@[simp] theorem mem_linksOf {B : Finset ↥(rectangularDomain L L)} {e : Link L} :
    e ∈ linksOf B ↔ rectangleSiteEquiv L L e.1 ∈ B := by simp [linksOf]

theorem linksOf_union (B B' : Finset ↥(rectangularDomain L L)) :
    linksOf (B ∪ B') = linksOf B ∪ linksOf B' := by ext e; simp

theorem linksOf_disjoint {B B' : Finset ↥(rectangularDomain L L)} (h : Disjoint B B') :
    Disjoint (linksOf B) (linksOf B') :=
  Finset.disjoint_left.2 fun _ he he' ↦
    Finset.disjoint_left.1 h (mem_linksOf.1 he) (mem_linksOf.1 he')

section Fibers

variable {P : Link L → Prop} {P' : ↥(rectangularDomain L L) → Prop}
  (h : ∀ e : Link L, P e ↔ P' (rectangleSiteEquiv L L e.1))

/-- The fluxes of the outgoing links of some of the vertices. -/
private def fibers (c : ∀ u : {u // P' u}, Fin (vertexDim M u.val)) :
    ∀ e : {e // P e}, Window M e.val := fun e ↦
  ⟨vertexFlux M (rectangleSiteEquiv L L e.val.1) (c ⟨_, (h _).1 e.property⟩) e.val.2, by
    have h1 := abs_vertexFlux_le (M := M) (rectangleSiteEquiv L L e.val.1)
      (c ⟨_, (h _).1 e.property⟩) e.val.2
    rw [Equiv.symm_apply_apply] at h1
    exact Finset.mem_Icc.2 (abs_le.1 h1)⟩

private theorem fibers_bijective : Function.Bijective (fibers (M := M) h) := by
  constructor
  · intro c c' hc
    funext ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := (rectangleSiteEquiv L L).surjective u
    exact vertexFlux_injective _ (funext fun b ↦
      congrArg Subtype.val (congrFun hc ⟨(v, b), (h (v, b)).2 hu⟩))
  · intro a
    refine ⟨fun u ↦ vertexState u.val fun b ↦
      a ⟨((rectangleSiteEquiv L L).symm u.val, b), (h _).2 (by simpa using u.property)⟩, ?_⟩
    funext ⟨⟨v, b⟩, he⟩
    refine Subtype.ext ((vertexFlux_vertexState _ _ _).trans ?_)
    have h1 : ∀ e e' : {e // P e}, e = e' → (a e : ℤ) = a e' := by rintro _ _ rfl; rfl
    exact h1 _ _ (Subtype.ext (by simp))

end Fibers

/-- **The entropy of a set of vertices** is the entropy of their outgoing links. -/
theorem regionEntropy_vertexVector (χ : EuclideanSpace ℂ (Config (Window M)))
    (B : Finset ↥(rectangularDomain L L)) :
    regionEntropy (vertexVector M χ) B = regionEntropy χ (linksOf B) := by
  classical
  have hB : ∀ e : Link L, e ∈ linksOf B ↔ rectangleSiteEquiv L L e.1 ∈ B := fun e ↦ mem_linksOf
  let eA := (Equiv.ofBijective _ (fibers_bijective (M := M) hB)).symm
  let eC := (Equiv.ofBijective _ (fibers_bijective (M := M) (P := fun e ↦ e ∉ linksOf B)
    (P' := fun u ↦ u ∉ B) fun e ↦ not_congr (hB e))).symm
  have hM : ProductVacuum.cutMatrix B (WithLp.toLp 1 (WithLp.ofLp (vertexVector M χ))) =
      (ProductVacuum.cutMatrix (linksOf B) (WithLp.toLp 1 (WithLp.ofLp χ))).submatrix
        eA.symm eC.symm := by
    ext a c
    rw [submatrix_apply, ProductVacuum.cutMatrix, ProductVacuum.cutMatrix, of_apply, of_apply]
    refine congrArg (WithLp.ofLp χ) (funext fun e ↦ Subtype.ext ?_)
    change fluxOf (M := M) _ e = _
    rw [fluxOf]
    by_cases he : e ∈ linksOf B
    · have he' := (hB e).1 he
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, he', ↓reduceDIte]
      rfl
    · have he' : rectangleSiteEquiv L L e.1 ∉ B := fun h ↦ he ((hB e).2 h)
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, he', ↓reduceDIte]
      rfl
  have hρ : regionState (vertexVector M χ) B =
      (regionState χ (linksOf B)).submatrix eA.symm eA.symm := by
    rw [ProductVacuum.regionState_eq_cutMatrix, ProductVacuum.regionState_eq_cutMatrix, hM,
      conjTranspose_submatrix, submatrix_mul_equiv]
  rw [regionEntropy, regionEntropy]
  simp only [hρ]
  exact vonNeumannEntropy_submatrix_equiv eA.symm _ (regionState_isHermitian _ _)

theorem regionMutualInformation_vertexVector (χ : EuclideanSpace ℂ (Config (Window M)))
    (B B' : Finset ↥(rectangularDomain L L)) :
    regionMutualInformation (vertexVector M χ) B B' =
      regionMutualInformation χ (linksOf B) (linksOf B') := by
  simp only [regionMutualInformation, regionEntropy_vertexVector, linksOf_union]

/-! ### The terms that cross a cut -/

/-- **At most `216 |∂B|` terms cross the cut `B`.** -/
theorem card_crossingTerms_termSupport_le (B : Finset ↥(rectangularDomain L L)) :
    (crossingTerms (termSupport (L := L)) B).card ≤
      216 * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) B).card := by
  classical
  set G := planeDomainGraph (rectangularDomain L L)
  -- the terms near a vertex
  let N (u : ↥(rectangularDomain L L)) : Finset (TermLabel L) :=
    (graphBall G u 2).biUnion fun y ↦ Finset.univ.filter fun j ↦ y ∈ termSupport j
  have hN (u) : (N u).card ≤ 108 := by
    have h1 : (graphBall G u 2).card ≤ 18 := by
      have := card_graphBall_planeDomainGraph_le (Λ := rectangularDomain L L) u 2
      norm_num at this
      exact_mod_cast this
    calc _ ≤ ∑ y ∈ graphBall G u 2, (Finset.univ.filter fun j ↦ y ∈ termSupport j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ graphBall G u 2, 6 := Finset.sum_le_sum fun y _ ↦ by
          convert card_filter_mem_termSupport_le y
      _ ≤ 108 := by rw [Finset.sum_const, smul_eq_mul]; omega
  have hsub : crossingTerms (termSupport (L := L)) B ⊆
      (edgeBoundary G B).biUnion fun e ↦ e.toFinset.biUnion N := fun j hj ↦ by
    obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.1 hj
    obtain ⟨u, v, -, -, he, hu⟩ :=
      exists_edgeBoundary_near hxB hyB (edist_le_of_mem_termSupport j x hx y hy)
    refine Finset.mem_biUnion.2 ⟨_, he, Finset.mem_biUnion.2 ⟨u, by simp, ?_⟩⟩
    exact Finset.mem_biUnion.2 ⟨x, mem_graphBall.2 (by rwa [SimpleGraph.edist_comm] at hu),
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hx⟩⟩
  calc _ ≤ ∑ e ∈ edgeBoundary G B, (e.toFinset.biUnion N).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ edgeBoundary G B, 216 := Finset.sum_le_sum fun e _ ↦ by
        have h1 : e.toFinset.card ≤ 2 := by
          induction e with
          | _ a b =>
            rw [Sym2.toFinset_mk_eq]
            exact Finset.card_le_two
        calc _ ≤ ∑ u ∈ e.toFinset, (N u).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ e.toFinset, 108 := Finset.sum_le_sum fun u _ ↦ hN u
          _ ≤ 216 := by rw [Finset.sum_const, smul_eq_mul]; omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The tail of the surprisal at a cut** for the ground state `Φ` of the truncated Hamiltonian
with a gap `δ`, on a set `B` of vertices. `λ` bounds the logarithm of the number of states of the
vertices of the terms that cross the cut. -/
theorem surprisalTail_vertexVector_le (M : Link L → ℕ) (g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    {δ J : ℝ} (hδ : 0 < δ) (hJ0 : 0 < J) (hJ : (g ^ 2)⁻¹ + 2 * lam ≤ J) {E : ℝ}
    {Φ : EuclideanSpace ℂ (Config (Window M))} (hΦ : ‖Φ‖ = 1)
    (hgap : IsGapped (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E δ)
    (hspan : groundSpace (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E = Submodule.span ℂ {Φ})
    (B : Finset ↥(rectangularDomain L L)) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ j ∈ crossingTerms (termSupport (L := L)) B, ∀ u ∈ termSupport j,
      Real.log (vertexDim M u) ≤ d) {w : ℝ} (hw : 0 ≤ w) :
    Entropy.surprisalTail (regionState_isHermitian B (vertexVector M Φ)).eigenvalues
        (regionEntropy (vertexVector M Φ) B) w ≤
      2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / (32 * √((1 + J / δ) *
        (1 + 216 * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) B).card *
          (1 + 4 * d) ^ 2))))) := by
  classical
  obtain ⟨hΨ, heig, hpsd⟩ := gap_terms_of_isGapped M g lam k hΦ hgap hspan
    (Ψ := vertexVector M Φ) rfl
  let D : ↥(rectangularDomain L L) ⊕ TermLabel L → Finset ↥(rectangularDomain L L) :=
    Sum.elim (fun u ↦ {u}) termSupport
  let t : ↥(rectangularDomain L L) ⊕ TermLabel L → Matrix (VertexConfig M) (VertexConfig M) ℂ :=
    Sum.elim (electricTerm M g) (vertexInteraction M g lam k).term
  have hsum : ∑ i, t i = ∑ u, electricTerm M g u + ∑ j, (vertexInteraction M g lam k).term j :=
    Fintype.sum_sum_type _
  have hcross : ∀ i ∈ crossingTerms D B, ∃ j ∈ crossingTerms (termSupport (L := L)) B,
      i = Sum.inr j := by
    rintro (u | j) hi
    · obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := mem_crossingTerms.1 hi
      obtain rfl := Finset.mem_singleton.1 hx
      obtain rfl := Finset.mem_singleton.1 hy
      exact absurd hxB hyB
    · have h := mem_crossingTerms.1 hi
      exact ⟨j, mem_crossingTerms.2 h, rfl⟩
  have h1 := CrossingTerms.surprisalTail_cut_le (h := t) (D := D) (B := B) (c₀ := J) (g₀ := δ)
    (E₀ := E) (Ψ := vertexVector M Φ)
    (by
      rintro (u | j)
      · exact electricTerm_mem g u
      · exact (vertexInteraction M g lam k).mem j)
    (by
      rintro (u | j)
      · exact isHermitian_electricTerm g u
      · exact isHermitian_vertexInteraction g lam k j) hJ0
    (fun i hi ↦ by
      obtain ⟨j, -, rfl⟩ := hcross i hi
      exact (norm_vertexInteraction_le g hlam k j).trans hJ) hΨ hδ
    (by
      apply WithLp.ofLp_injective 2
      rw [hsum]
      exact heig)
    (by rw [hsum]; exact hpsd)
    (regionState_eq_partialTraceRight_cutVector B _).symm (regionState_isHermitian B _) w
  refine (h1.trans (min_le_right _ _)).trans ?_
  -- the budget
  have hbud : cutLogBudget D (vertexDim M) B ≤
      1 + 216 * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) B).card *
        (1 + 4 * d) ^ 2 := by
    have hterm : ∀ i ∈ crossingTerms D B,
        Real.log (Real.exp 1 * (supportDim (vertexDim M) (D i) : ℕ)) ^ 2 ≤ (1 + 4 * d) ^ 2 := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := hcross i hi
      have hpos : ∀ u, (0 : ℝ) < vertexDim M u := fun u ↦ by
        have : 0 < vertexDim M u := Nat.pos_of_ne_zero fun h ↦ by
          have h2 := vertexState (M := M) u fun b ↦ ⟨0, by simp⟩
          rw [h] at h2
          exact h2.elim0
        exact_mod_cast this
      have h2 : Real.log (supportDim (vertexDim M) (termSupport j) : ℕ) ≤ 4 * d := by
        rw [supportDim, Nat.cast_prod, Real.log_prod fun u _ ↦ (hpos u).ne']
        refine (Finset.sum_le_card_nsmul _ _ d fun u hu ↦ hd j hj u hu).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hd0
        exact_mod_cast card_termSupport_le j
      have h3 : 0 ≤ Real.log (supportDim (vertexDim M) (termSupport j) : ℕ) :=
        Real.log_natCast_nonneg _
      have h4 : (0 : ℝ) < (supportDim (vertexDim M) (termSupport j) : ℕ) := by
        rw [supportDim, Nat.cast_prod]
        exact Finset.prod_pos fun u _ ↦ hpos u
      change Real.log (Real.exp 1 * (supportDim (vertexDim M) (termSupport j) : ℕ)) ^ 2 ≤ _
      rw [Real.log_mul (Real.exp_pos 1).ne' h4.ne', Real.log_exp]
      gcongr
    have hcard : ((crossingTerms D B).card : ℝ) ≤
        216 * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) B).card := by
      have h2 : (crossingTerms D B).card ≤ (crossingTerms (termSupport (L := L)) B).card :=
        Finset.card_le_card_of_surjOn Sum.inr fun i hi ↦ by
          obtain ⟨j, hj, rfl⟩ := hcross i hi
          exact ⟨j, hj, rfl⟩
      exact_mod_cast h2.trans (card_crossingTerms_termSupport_le B)
    change 1 + ∑ i ∈ crossingTerms D B, _ ≤ _
    refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hJδ : 0 ≤ 1 + J / δ := by positivity
  have h0 : 0 < cutLogBudget D (vertexDim M) B :=
    zero_lt_one.trans_le (Entropy.one_le_cutLogBudget _ _)
  gcongr

end CompactQED

end LGT
