/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDLocalCutoff
import LGTLean.Net.ProductTerms.PositiveConstraints
import LGTLean.Net.ProductTerms.TruncatedConstraints
import QICLean.ManyBody.Hamiltonian.PlaneLocality

/-!
# Positive constraints for the ground state of compact QED

The ground state of compact QED on the `L × L` square lattice, with a gap, is approximated near a
region of size `n` by that of the Hamiltonian with the fluxes cut off at the heights
`⌈log (n + d(e, c₀))⌉` (`LGT.CompactQED.exists_isGapped_boxMatrix_logHeight`). Here this ground
state is characterized by positive constraints that are localized near vertices, with constants that
depend on neither the size of the lattice nor the scale `n` (`LGT.CompactQED.exists_constraints`),
and the constraints are truncated to balls near the region
(`LGT.CompactQED.exists_truncated_constraints`). A vertex at distance `d` from the region has at
most `B (1 + log n)² (d + 1)²` constraints.

Every vertex carries the fluxes of its two outgoing links. The number of states depends on the
vertex, because the heights do (`LGT.CompactQED.vertexDim`). The truncated Hamiltonian with the
penalty for static charges is the sum of the electric energies of the vertices, whose norms grow
with the heights, and of the plaquette and penalty terms, whose norms do not
(`LGT.CompactQED.sum_terms_eq_boxMatrix`). So the constants are those of
`LGT.ProductTerms.exists_positiveConstraints_onsite`.

**The gap is a hypothesis, and no area law is proved here.** These are the constraints that the
later steps of the proof start from, see `docs/conjectures/area_law_bootstrap.md`.

## Main definitions

* `LGT.CompactQED.vertexDim`, `LGT.CompactQED.VertexConfig` — the states of the vertices.
* `LGT.CompactQED.windowEquiv` — the configurations of the links as those of the vertices.
* `LGT.CompactQED.electricTerm`, `LGT.CompactQED.vertexInteraction` — the terms.

## Main results

* `LGT.CompactQED.sum_terms_eq_boxMatrix` — the truncated Hamiltonian as a sum of these terms.
* `LGT.CompactQED.exists_constraints` — **the constraints**.
* `LGT.CompactQED.exists_truncated_constraints` — **the constraints truncated near a region**.
-/

open LGT.FluxTail LGT.PureFlux LGT.StrongCoupling LGT.PlanarLinks LGT.ProductTerms Matrix ManyBody
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} (M : Link L → ℕ)

/-- The fluxes `|l_e| ≤ M_e` of a link. -/
abbrev Window (e : Link L) : Type := (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)

/-- The number of states of the two outgoing links of a vertex. -/
def vertexDim (u : ↥(rectangularDomain L L)) : ℕ :=
  Fintype.card ((b : Fin 2) → Window M ((rectangleSiteEquiv L L).symm u, b))

/-- The flux of an outgoing link of a vertex. -/
def vertexFlux (u : ↥(rectangularDomain L L)) (s : Fin (vertexDim M u)) (b : Fin 2) : ℤ :=
  ((Fintype.equivFin ((b : Fin 2) → Window M ((rectangleSiteEquiv L L).symm u, b))).symm s b : ℤ)

variable {M}

theorem vertexFlux_injective (u : ↥(rectangularDomain L L)) :
    Function.Injective (vertexFlux M u) := fun _ _ h ↦
  (Fintype.equivFin _).symm.injective (funext fun b ↦ Subtype.ext (congrFun h b))

theorem abs_vertexFlux_le (u : ↥(rectangularDomain L L)) (s : Fin (vertexDim M u)) (b : Fin 2) :
    |vertexFlux M u s b| ≤ M ((rectangleSiteEquiv L L).symm u, b) :=
  abs_le.2 (Finset.mem_Icc.1 (((Fintype.equivFin _).symm s b).property))

/-- The state of a vertex with given fluxes of the outgoing links. -/
def vertexState (u : ↥(rectangularDomain L L))
    (g : (b : Fin 2) → Window M ((rectangleSiteEquiv L L).symm u, b)) : Fin (vertexDim M u) :=
  Fintype.equivFin _ g

theorem vertexFlux_vertexState (u : ↥(rectangularDomain L L))
    (g : (b : Fin 2) → Window M ((rectangleSiteEquiv L L).symm u, b)) (b : Fin 2) :
    vertexFlux M u (vertexState u g) b = g b := by
  change ((Fintype.equivFin _).symm (Fintype.equivFin _ g) b : ℤ) = g b
  rw [Equiv.symm_apply_apply]

attribute [irreducible] vertexDim vertexFlux vertexState

/-- The configurations of the vertices with the spaces of their two outgoing links. -/
abbrev VertexConfig (M : Link L → ℕ) : Type :=
  Config fun u : ↥(rectangularDomain L L) ↦ Fin (vertexDim M u)

/-- The fluxes of a configuration of the vertices. -/
def fluxOf (σ : VertexConfig M) (e : Link L) : ℤ :=
  vertexFlux M (rectangleSiteEquiv L L e.1) (σ (rectangleSiteEquiv L L e.1)) e.2

theorem fluxOf_symm (σ : VertexConfig M) (u : ↥(rectangularDomain L L)) (b : Fin 2) :
    fluxOf σ ((rectangleSiteEquiv L L).symm u, b) = vertexFlux M u (σ u) b := by
  have h : ∀ v, v = u → vertexFlux M v (σ v) b = vertexFlux M u (σ u) b := by rintro _ rfl; rfl
  exact h _ (Equiv.apply_symm_apply _ u)

theorem abs_fluxOf_le (σ : VertexConfig M) (e : Link L) : |fluxOf σ e| ≤ M e := by
  have h := abs_vertexFlux_le (M := M) (rectangleSiteEquiv L L e.1)
    (σ (rectangleSiteEquiv L L e.1)) e.2
  rwa [Equiv.symm_apply_apply] at h

theorem fluxOf_injective : Function.Injective (fluxOf (M := M)) := fun σ τ h ↦
  funext fun u ↦ vertexFlux_injective u (funext fun b ↦ by
    rw [← fluxOf_symm, ← fluxOf_symm, h])

/-- The fluxes of a configuration of the vertices, as a configuration of the links. -/
def windowOf (σ : VertexConfig M) : Config (Window M) :=
  fun e ↦ ⟨fluxOf σ e, Finset.mem_Icc.2 (abs_le.1 (abs_fluxOf_le σ e))⟩

theorem windowOf_bijective : Function.Bijective (windowOf (M := M)) := by
  refine ⟨fun σ τ h ↦ fluxOf_injective (funext fun e ↦ congrArg Subtype.val (congrFun h e)),
    fun l ↦ ⟨fun u ↦ vertexState u fun b ↦ l ((rectangleSiteEquiv L L).symm u, b), ?_⟩⟩
  funext e
  refine Subtype.ext ?_
  obtain ⟨v, b⟩ := e
  obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).symm.surjective v
  change fluxOf (M := M) (fun u ↦ vertexState u fun b ↦ l ((rectangleSiteEquiv L L).symm u, b))
    ((rectangleSiteEquiv L L).symm u, b) = _
  rw [fluxOf_symm, vertexFlux_vertexState]

variable (M) in
/-- **The configurations of the vertices are those of the links.** -/
def windowEquiv : Config (Window M) ≃ VertexConfig M :=
  (Equiv.ofBijective windowOf windowOf_bijective).symm

theorem heightEmb_windowEquiv_symm (σ : VertexConfig M) :
    heightEmb M ((windowEquiv M).symm σ) = fluxOf σ := rfl

/-! ### The terms -/

/-- The electric energy of the two outgoing links of a vertex. -/
def electricTerm (M : Link L → ℕ) (g : ℝ) (u : ↥(rectangularDomain L L)) :
    Matrix (VertexConfig M) (VertexConfig M) ℂ :=
  diagonal fun σ ↦ ((∑ b, g ^ 2 / 2 * (vertexFlux M u (σ u) b : ℝ) ^ 2 : ℝ) : ℂ)

/-- The relation between the states of the outgoing links of a vertex in the shift of the fluxes by
a plaquette. -/
def plaquetteRel (M : Link L → ℕ) (p : Corner L) (u : ↥(rectangularDomain L L))
    (s t : Fin (vertexDim M u)) : Prop :=
  ∀ b, vertexFlux M u t b = vertexFlux M u s b +
    (plaquette p).flow ((rectangleSiteEquiv L L).symm u, b)

theorem isPartialPerm_plaquetteRel (p : Corner L) (u : ↥(rectangularDomain L L)) :
    IsPartialPerm (plaquetteRel M p u) where
  right_unique _ _ _ h h' := vertexFlux_injective u (funext fun b ↦ (h b).trans (h' b).symm)
  left_unique _ _ _ h h' := vertexFlux_injective u (funext fun b ↦
    add_right_cancel ((h b).symm.trans (h' b)))

/-- The product of the phases of the penalty at the vertex `x` over the outgoing links of `u`. -/
def vertexPhase (M : Link L → ℕ) (k : ℕ) (x : Fin (L + 1) × Fin (L + 1))
    (u : ↥(rectangularDomain L L)) (s : Fin (vertexDim M u)) : ℂ :=
  ∏ b, penaltyPhase L k x ((rectangleSiteEquiv L L).symm u, b) (vertexFlux M u s b)

theorem norm_vertexPhase_le (k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) (u : ↥(rectangularDomain L L))
    (s : Fin (vertexDim M u)) : ‖vertexPhase M k x u s‖ ≤ 1 := by
  rw [vertexPhase, Fin.prod_univ_two, norm_mul]
  have h := (isVertexPhase_penaltyPhase L k).norm_le
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (h _ _ _) (h _ _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mem_vertices_of_mem {s : Finset (Link L)} {u : ↥(rectangularDomain L L)} {b : Fin 2}
    (h : ((rectangleSiteEquiv L L).symm u, b) ∈ s) : u ∈ vertices s := by
  have := Finset.mem_image_of_mem (fun e : Link L ↦ rectangleSiteEquiv L L e.1) h
  simpa [vertices] using this

theorem vertexPhase_eq_one {k : ℕ} {x : Fin (L + 1) × Fin (L + 1)} {u : ↥(rectangularDomain L L)}
    (hu : u ∉ vertices (vertexStar x)) (s : Fin (vertexDim M u)) : vertexPhase M k x u s = 1 :=
  Finset.prod_eq_one fun b _ ↦ (isVertexPhase_penaltyPhase L k).eq_one x _
    (fun he ↦ hu (mem_vertices_of_mem he)) _

variable (L) in
/-- The labels of the terms that act on more than one vertex: the plaquettes, and the vertices with
links that begin or end there. -/
abbrev TermLabel : Type :=
  Corner L ⊕ {x : Fin (L + 1) × Fin (L + 1) // (vertices (vertexStar x)).Nonempty}

/-- The vertices on which a term acts. -/
def termSupport : TermLabel L → Finset ↥(rectangularDomain L L) :=
  Sum.elim (fun p ↦ vertices (plaquette p).links) fun x ↦ vertices (vertexStar x.val)

/-- The term of a plaquette, `-(1/(2g²)) (U_p + U_p†)`. -/
def plaquetteTerm (M : Link L → ℕ) (g : ℝ) (p : Corner L) :
    Matrix (VertexConfig M) (VertexConfig M) ℂ :=
  ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (relMatrix (plaquetteRel M p) + (relMatrix (plaquetteRel M p))ᴴ)

theorem plaquetteTerm_mem (g : ℝ) (p : Corner L) :
    plaquetteTerm M g p ∈ supportedOperators _ (vertices (plaquette p).links) := by
  have h1 : relMatrix (plaquetteRel M p) ∈ supportedOperators _ (vertices (plaquette p).links) := by
    refine relMatrix_mem fun u hu s t ↦ ?_
    have h2 : ∀ b', (plaquette p).flow ((rectangleSiteEquiv L L).symm u, b') = 0 := fun _ ↦
      (plaquette p).flow_eq_zero_of_notMem_links fun he ↦ hu (mem_vertices_of_mem he)
    simp only [plaquetteRel, h2, add_zero]
    exact ⟨fun h ↦ vertexFlux_injective u (funext fun b ↦ (h b).symm), fun h b ↦ by rw [h]⟩
  exact Subalgebra.smul_mem _ (add_mem h1 (ProductTerms.conjTranspose_mem h1)) _

/-- The penalty for a static charge at `x`. -/
def penaltyTerm (M : Link L → ℕ) (lam : ℝ) (k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) :
    Matrix (VertexConfig M) (VertexConfig M) ℂ :=
  diagonal fun σ ↦ (phaseEnergy lam (vertexPhase M k x) σ : ℂ)

theorem penaltyTerm_mem (lam : ℝ) (k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) :
    penaltyTerm M lam k x ∈ supportedOperators _ (vertices (vertexStar x)) := by
  refine diagonal_mem_supportedOperators fun σ τ h ↦ ?_
  have h1 : ∏ u, vertexPhase M k x u (σ u) = ∏ u, vertexPhase M k x u (τ u) :=
    Finset.prod_congr rfl fun u _ ↦ by
      by_cases hu : u ∈ vertices (vertexStar x)
      · rw [h u hu]
      · rw [vertexPhase_eq_one hu, vertexPhase_eq_one hu]
  simp only [phaseEnergy, h1]

/-- **The plaquette terms and the penalty for static charges**, as terms on the vertices. -/
def vertexInteraction (M : Link L → ℕ) (g lam : ℝ) (k : ℕ) :
    Interaction (fun u : ↥(rectangularDomain L L) ↦ Fin (vertexDim M u))
      (termSupport (L := L)) where
  term := Sum.elim (plaquetteTerm M g) fun x ↦ penaltyTerm M lam k x.val
  mem := by
    rintro (p | x)
    · exact plaquetteTerm_mem g p
    · exact penaltyTerm_mem lam k x.val

theorem prod_vertexPhase (k : ℕ) (x : Fin (L + 1) × Fin (L + 1)) (σ : VertexConfig M) :
    ∏ u, vertexPhase M k x u (σ u) = ∏ e, penaltyPhase L k x e (fluxOf σ e) := by
  rw [Fintype.prod_prod_type, ← (rectangleSiteEquiv L L).symm.prod_comp]
  exact Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun b _ ↦ by rw [fluxOf_symm]

/-- **The truncated Hamiltonian with the penalty is the sum of the terms at the vertices.** -/
theorem sum_terms_eq_boxMatrix (M : Link L → ℕ) (g lam : ℝ) (k : ℕ) :
    ∑ u, electricTerm M g u + ∑ j, (vertexInteraction M g lam k).term j =
      reindex (windowEquiv M) (windowEquiv M) (boxMatrix (heightEmb M)
        (penalized (squareLinks L) (plaquettes L) g lam k).diag
        (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) := by
  classical
  ext σ τ
  rw [reindex_apply, submatrix_apply, boxMatrix_hoppingPart_apply, Fintype.sum_sum_type,
    ← add_assoc, add_right_comm, Matrix.add_apply]
  congr 1
  · -- the diagonal terms
    have hsum : ∑ u, electricTerm M g u +
        ∑ x : {x : Fin (L + 1) × Fin (L + 1) // (vertices (vertexStar x)).Nonempty},
          (vertexInteraction M g lam k).term (Sum.inr x) =
        diagonal fun σ ↦
          ((penalized (squareLinks L) (plaquettes L) g lam k).diag (fluxOf σ) : ℂ) := by
      have h1 : ∀ x : Fin (L + 1) × Fin (L + 1), ¬(vertices (vertexStar x)).Nonempty →
          ∀ σ : VertexConfig M, phaseEnergy lam (vertexPhase M k x) σ = 0 := fun x hx σ ↦ by
        rw [phaseEnergy, Finset.prod_eq_one fun u _ ↦
          vertexPhase_eq_one (fun hu ↦ hx ⟨u, hu⟩) _]
        simp
      have h2 : ∀ σ : VertexConfig M, (penalized (squareLinks L) (plaquettes L) g lam k).diag
          (fluxOf σ) = ∑ u, ∑ b, g ^ 2 / 2 * (vertexFlux M u (σ u) b : ℝ) ^ 2 +
            ∑ x : {x : Fin (L + 1) × Fin (L + 1) // (vertices (vertexStar x)).Nonempty},
              phaseEnergy lam (vertexPhase M k x.val) σ := fun σ ↦ by
        have h3 : ∑ x : {x : Fin (L + 1) × Fin (L + 1) // (vertices (vertexStar x)).Nonempty},
            phaseEnergy lam (vertexPhase M k x.val) σ =
            ∑ x, phaseEnergy lam (vertexPhase M k x) σ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            fun x : Fin (L + 1) × Fin (L + 1) ↦ (vertices (vertexStar x)).Nonempty,
            Finset.sum_eq_zero fun x hx ↦ h1 x (Finset.mem_filter.1 hx).2 σ, add_zero]
          exact (Finset.sum_subtype _ (fun x ↦ by simp)
            fun x ↦ phaseEnergy lam (vertexPhase M k x) σ).symm
        rw [h3]
        simp only [penalized, hopData]
        congr 1
        · rw [Finset.mul_sum, Fintype.sum_prod_type, ← (rectangleSiteEquiv L L).symm.sum_comp]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [fluxOf_symm]
        · rw [chargePenalty, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [phaseEnergy, prod_vertexPhase, re_prod_penaltyPhase]
      ext σ τ
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [electricTerm, vertexInteraction, penaltyTerm, Sum.elim_inr, diagonal_apply_eq]
        rw [h2]
        push_cast
        rfl
      · simp only [electricTerm, vertexInteraction, penaltyTerm, Sum.elim_inr,
          diagonal_apply_ne _ hστ]
        simp
    refine (congrFun (congrFun hsum σ) τ).trans ?_
    rw [diagonal_apply]
    refine if_congr ?_ rfl rfl
    exact ((windowEquiv M).symm.injective.eq_iff).symm
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hrel : ∀ σ τ : VertexConfig M, (∀ u, plaquetteRel M p u (σ u) (τ u)) ↔
        fluxOf σ + (plaquette p).flow = fluxOf τ := fun σ τ ↦ by
      constructor
      · intro h
        funext ⟨v, b⟩
        obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).symm.surjective v
        rw [Pi.add_apply, fluxOf_symm, fluxOf_symm, h u b]
      · intro h u b
        rw [← fluxOf_symm, ← fluxOf_symm, ← h, Pi.add_apply]
    simp only [vertexInteraction, plaquetteTerm, Sum.elim_inl]
    rw [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, relMatrix_apply, relMatrix_apply,
      smul_eq_mul, mul_add]
    simp only [penalized, hopData, Equiv.coe_addRight, heightEmb_windowEquiv_symm, plaquettes]
    congr 1
    · rw [mul_ite, mul_one, mul_zero]
      exact if_congr (hrel σ τ) rfl rfl
    · rw [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Complex.conj_ofReal]
      exact if_congr (hrel τ σ) rfl rfl

/-! ### Norms, supports and numbers of the terms -/

theorem electricTerm_mem (g : ℝ) (u : ↥(rectangularDomain L L)) :
    electricTerm M g u ∈ supportedOperators _ {u} :=
  diagonal_mem_supportedOperators fun σ τ h ↦ by rw [h u (Finset.mem_singleton_self u)]

theorem isHermitian_electricTerm (g : ℝ) (u : ↥(rectangularDomain L L)) :
    (electricTerm M g u).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- The electric energy of a vertex is at most `g² h²` if its fluxes are at most `h`. -/
theorem norm_electricTerm_le (g : ℝ) (u : ↥(rectangularDomain L L)) {h : ℕ}
    (hM : ∀ b, M ((rectangleSiteEquiv L L).symm u, b) ≤ h) :
    ‖electricTerm M g u‖ ≤ g ^ 2 * (h : ℝ) ^ 2 := by
  rw [electricTerm, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ ?_
  have h1 : ∀ b, (vertexFlux M u (σ u) b : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 := fun b ↦ by
    refine sq_le_sq' ?_ ?_
    all_goals
      have h2 := abs_le.1 (show |vertexFlux M u (σ u) b| ≤ (h : ℤ) from
        (abs_vertexFlux_le u (σ u) b).trans (by exact_mod_cast hM b))
    · exact_mod_cast h2.1
    · exact_mod_cast h2.2
  have h0 : 0 ≤ ∑ b, g ^ 2 / 2 * (vertexFlux M u (σ u) b : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg h0, Fin.sum_univ_two]
  have hg : 0 ≤ g ^ 2 / 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left (h1 0) hg
  have h3 := mul_le_mul_of_nonneg_left (h1 1) hg
  linarith

theorem isHermitian_vertexInteraction (g lam : ℝ) (k : ℕ) (j : TermLabel L) :
    ((vertexInteraction M g lam k).term j).IsHermitian := by
  rcases j with p | x
  · change (plaquetteTerm M g p).IsHermitian
    rw [plaquetteTerm, IsHermitian, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm, Complex.star_def, Complex.conj_ofReal]
  · exact isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- The norms of the plaquette and penalty terms are at most `1/g² + 2 λ`. -/
theorem norm_vertexInteraction_le (g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (j : TermLabel L) :
    ‖(vertexInteraction M g lam k).term j‖ ≤ (g ^ 2)⁻¹ + 2 * lam := by
  have hg : 0 ≤ (g ^ 2)⁻¹ := by positivity
  rcases j with p | x
  · have h := norm_smul_add_le (fun u ↦ isPartialPerm_plaquetteRel (M := M) p u) (-((g ^ 2)⁻¹ / 2))
    rw [abs_neg, abs_of_nonneg (by positivity)] at h
    refine h.trans ?_
    linarith
  · refine (norm_phaseEnergy_le hlam (fun u s ↦ norm_vertexPhase_le (M := M) k x.val u s)).trans ?_
    linarith

/-- The vertices of a term are within distance two of each other. -/
theorem edist_le_of_mem_termSupport (j : TermLabel L) :
    ∀ y ∈ termSupport j, ∀ z ∈ termSupport j,
      (planeDomainGraph (rectangularDomain L L)).edist y z ≤ (2 : ℕ) := fun y hy z hz ↦ by
  have h : IsAdmissibleSupport (rectangularDomain L L) 2 (termSupport j) := by
    rcases j with p | x
    exacts [isAdmissibleSupport_plaquette p, isAdmissibleSupport_star x.property]
  obtain ⟨w, hw⟩ := h.2 y hy z hz
  exact w.edist_le.trans (by exact_mod_cast hw)

theorem termSupport_nonempty (j : TermLabel L) : (termSupport j).Nonempty := by
  rcases j with p | x
  · exact ⟨_, mem_vertices_plaquette.2 (Or.inl rfl)⟩
  · exact x.property

/-- A term acts on at most four vertices. -/
theorem card_termSupport_le (j : TermLabel L) : (termSupport j).card ≤ 4 := by
  rcases j with p | x
  · exact Finset.card_image_le.trans (card_links_plaquette_le p)
  · refine Finset.card_image_le.trans (le_trans ?_ (card_star_le x.val))
    rw [vertexStar, Finset.filter_or]
    exact Finset.card_union_le _ _

/-- At most six terms act on a vertex. -/
theorem card_filter_mem_termSupport_le (u : ↥(rectangularDomain L L)) :
    (Finset.univ.filter fun j : TermLabel L ↦ u ∈ termSupport j).card ≤ 6 := by
  classical
  obtain ⟨v, rfl⟩ := (rectangleSiteEquiv L L).surjective u
  -- the corners of the plaquettes, and the vertices
  set P : Finset (Corner L) := Finset.univ.filter fun p ↦
    rectangleSiteEquiv L L v ∈ vertices (plaquette p).links
  set Q : Finset {x : Fin (L + 1) × Fin (L + 1) // (vertices (vertexStar x)).Nonempty} :=
    Finset.univ.filter fun x ↦ rectangleSiteEquiv L L v ∈ vertices (vertexStar x.val)
  have hP : P.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (t := {((v.1 : ℕ), (v.2 : ℕ)), ((v.1 : ℕ) - 1, (v.2 : ℕ)),
      ((v.1 : ℕ), (v.2 : ℕ) - 1)}) (fun p : Corner L ↦ ((p.val.1 : ℕ), (p.val.2 : ℕ)))
      (fun p hp ↦ ?_) fun p _ p' _ h ↦ ?_).trans Finset.card_le_three
    · have h1 := mem_vertices_plaquette.1 (Finset.mem_filter.1 hp).2
      simp only [Prod.ext_iff, Fin.ext_iff, Corner.right, Corner.up] at h1
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.ext_iff]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Corner.ext_val h.1 h.2
  have hQ : Q.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (t := {((v.1 : ℕ), (v.2 : ℕ)), ((v.1 : ℕ) + 1, (v.2 : ℕ)),
      ((v.1 : ℕ), (v.2 : ℕ) + 1)}) (fun x ↦ ((x.val.1 : ℕ), (x.val.2 : ℕ)))
      (fun x hx ↦ ?_) fun x _ x' _ h ↦ ?_).trans Finset.card_le_three
    · have h1 := mem_vertices_star.1 (Finset.mem_filter.1 hx).2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.ext_iff]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  refine (Finset.card_le_card (t := P.disjSum Q) fun j hj ↦ ?_).trans (by
    rw [Finset.card_disjSum]; omega)
  have h := (Finset.mem_filter.1 hj).2
  rcases j with p | x
  · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, h⟩)
  · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)

/-! ### The constraints -/

/-- The height of the outgoing links of a vertex. -/
theorem logHeight_symm (n : ℕ) (c₀ : ℤ × ℤ) (u : ↥(rectangularDomain L L)) (b : Fin 2) :
    logHeight n c₀ ((rectangleSiteEquiv L L).symm u, b) =
      ⌈Real.log (n + (supDist u.val c₀ : ℝ))⌉₊ := by
  obtain ⟨v, rfl⟩ := (rectangleSiteEquiv L L).surjective u
  rw [Equiv.symm_apply_apply, cast_supDist, rectangleSiteEquiv_val]
  simp [logHeight, rectangleEmbedding]

/-- The number of constraints at a vertex: the copies of its electric energy, and the terms with
this anchor. -/
theorem card_filter_anchor_le (m : ↥(rectangularDomain L L) → ℕ)
    {a : TermLabel L → ↥(rectangularDomain L L)} (ha : ∀ j, a j ∈ termSupport j)
    (x : ↥(rectangularDomain L L)) :
    (Finset.univ.filter fun i : (Σ x, Fin (m x)) ⊕ TermLabel L ↦
      Sum.elim (fun y ↦ y.1) a i = x).card ≤ m x + 6 := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.image (Sigma.mk x)).disjSum
    (Finset.univ.filter fun j : TermLabel L ↦ x ∈ termSupport j)) fun i hi ↦ ?_).trans ?_
  · have h3 := (Finset.mem_filter.1 hi).2
    rcases i with ⟨y, m'⟩ | j
    · obtain rfl : y = x := h3
      exact Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem _ (Finset.mem_univ m'))
    · refine Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩)
      have h4 : a j = x := h3
      exact h4 ▸ ha j
  · rw [Finset.card_disjSum]
    refine add_le_add (Finset.card_image_le.trans (by simp)) ?_
    convert card_filter_mem_termSupport_le x

/-- The ground state of the truncated Hamiltonian, on the configurations of the vertices. -/
theorem gap_terms_of_isGapped (M : Link L → ℕ) (g lam : ℝ) (k : ℕ) {δ E : ℝ}
    {Φ : EuclideanSpace ℂ (Config (Window M))} (hΦ : ‖Φ‖ = 1)
    (hgap : IsGapped (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E δ)
    (hspan : groundSpace (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E = Submodule.span ℂ {Φ})
    {Ψ : EuclideanSpace ℂ (VertexConfig M)}
    (hΨ : Ψ = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv M) Φ) :
    ‖Ψ‖ = 1 ∧ (∑ u, electricTerm M g u + ∑ j, (vertexInteraction M g lam k).term j) *ᵥ
        WithLp.ofLp Ψ = (E : ℂ) • WithLp.ofLp Ψ ∧
      ((∑ u, electricTerm M g u + ∑ j, (vertexInteraction M g lam k).term j) - (E : ℂ) • 1 -
        (δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef := by
  classical
  have h1 : ‖Ψ‖ = 1 := by rw [hΨ, LinearIsometryEquiv.norm_map, hΦ]
  rw [sum_terms_eq_boxMatrix M g lam k]
  have h2 := groundSpace_reindex_eq_span (windowEquiv M) hspan
  rw [← hΨ] at h2
  refine ⟨h1, mulVec_eq_of_groundSpace_eq_span h2,
    ((isGapped_reindex_iff _).2 hgap).posSemidef_sub_smul_one ?_ h1 h2⟩
  rw [reindex_apply]
  exact (isHermitian_boxMatrix (isSelfAdjoint_hoppingPart _)).submatrix _

/-- The norms of the terms at a vertex add up to at most `6 J`. -/
theorem sum_norm_vertexInteraction_le {g lam J : ℝ} {k : ℕ} (hJ0 : 0 ≤ J)
    (hWJ : ∀ j, ‖(vertexInteraction M g lam k).term j‖ ≤ J) (x : ↥(rectangularDomain L L)) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ x ∈ termSupport j), ‖(vertexInteraction M g lam k).term j‖ ≤
      6 * J := by
  refine (Finset.sum_le_card_nsmul _ _ J fun j _ ↦ hWJ j).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hJ0
  have h1 := card_filter_mem_termSupport_le x
  exact_mod_cast (by convert h1 : (Finset.univ.filter fun j ↦ x ∈ termSupport j).card ≤ 6)

/-- **The constraints for a truncated Hamiltonian** with heights `M` that are `⌈log (n + d(u, c₀))⌉`
at the outgoing links of the vertex `u`. Let `Φ` be its unique ground state, with a gap `δ`, with
the penalty `λ`, `k`. Then there are constraints as in
`LGT.ProductTerms.exists_positiveConstraints_onsite`, with constants that depend on `g`, `λ`, `δ`,
`p` and `b` only. -/
theorem exists_constraints_of_isGapped (M : Link L → ℕ) (g : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ)
    {δ J : ℝ} (hδ : 0 < δ) (hJ0 : 0 < J) (hJ : (g ^ 2)⁻¹ + 2 * lam ≤ J) {p : ℕ} (hp : 1 ≤ p)
    {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn1 : 1 ≤ n) (c₀ : ℤ × ℤ)
    (hM : ∀ u b, M ((rectangleSiteEquiv L L).symm u, b) = ⌈Real.log (n + (supDist u.val c₀ : ℝ))⌉₊)
    {E : ℝ} {Φ : EuclideanSpace ℂ (Config (Window M))} (hΦ : ‖Φ‖ = 1)
    (hgap : IsGapped (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E δ)
    (hspan : groundSpace (boxMatrix (heightEmb M)
      (penalized (squareLinks L) (plaquettes L) g lam k).diag
      (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E = Submodule.span ℂ {Φ}) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ↥(rectangularDomain L L))
      (K : κ → Matrix (VertexConfig M) (VertexConfig M) ℂ),
      let Ψ : EuclideanSpace ℂ (VertexConfig M) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv M) Φ
      (∀ i, 0 ≤ K i ∧ K i ≤ 1 ∧ K i *ᵥ WithLp.ofLp Ψ = 0) ∧
      ((δ / SpectralFilter.positiveNormalization p (δ / 2) J : ℝ) : ℂ) •
        (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤ ∑ i, K i ∧
      (∀ i (l : ℕ), ‖K i - regionExpectation
          (graphBall (planeDomainGraph (rectangularDomain L L)) (a i) l) (K i)‖ ≤
        SpectralFilter.positiveConstraintLocalityConst p δ J (localizationPrefactor 2 2 2) (1 / 2) *
          Real.exp (-(SpectralFilter.positiveConstraintLocalityRate p δ
            (localizationVelocity 2 4 (6 * J)) (1 / 2) *
              (l : ℝ) ^ SpectralFilter.kernelExponent p))) ∧
      ∀ (x : ↥(rectangularDomain L L)) (d : ℝ), 0 ≤ d → (supDist x.val c₀ : ℝ) ≤ b * n + d →
        ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
          (g ^ 2 * (1 + b) ^ 2 / J + 2 + 6) * (1 + Real.log n) ^ 2 * (d + 1) ^ 2 := by
  classical
  set Ψ : EuclideanSpace ℂ (VertexConfig M) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv M) Φ with hΨdef
  obtain ⟨hΨ, heig, hpsd⟩ := gap_terms_of_isGapped M g lam k hΦ hgap hspan hΨdef
  have hWJ : ∀ j, ‖(vertexInteraction M g lam k).term j‖ ≤ J := fun j ↦
    (norm_vertexInteraction_le g hlam k j).trans hJ
  -- the anchors of the terms
  let a : TermLabel L → ↥(rectangularDomain L L) := fun j ↦ (termSupport_nonempty j).choose
  have ha : ∀ j, a j ∈ termSupport j := fun j ↦ (termSupport_nonempty j).choose_spec
  obtain ⟨K, hK, hKgap, hKtail⟩ := exists_positiveConstraints_onsite hp hJ0 hδ
    (G := planeDomainGraph (rectangularDomain L L)) (vertexInteraction M g lam k)
    (isHermitian_vertexInteraction g lam k) a ha (R := 2) edist_le_of_mem_termSupport (vR := 4)
    card_termSupport_le (b₀ := 6 * J) (sum_norm_vertexInteraction_le hJ0.le hWJ)
    (Kg := 2) (kg := 2) (card_planeDomainGraph_sphere_le _) hWJ (electricTerm_mem g)
    (isHermitian_electricTerm g) hΨ heig hpsd
  refine ⟨(Σ x, Fin (copies (electricTerm M g) J x)) ⊕ TermLabel L, inferInstance,
    Sum.elim (fun y ↦ y.1) a, K, ?_, ?_, ?_, fun x d hd hx ↦ ?_⟩
  · exact hK
  · exact hKgap
  · exact hKtail
  -- the number of constraints at a vertex
  have h1 := copies_le (K := electricTerm M g) (x := x) (d := d) hJ0 (sq_nonneg g) hb hd
    (Nat.cast_nonneg _) hx hn1 (norm_electricTerm_le g x fun b' ↦ (hM x b').le)
  have h2 := card_filter_anchor_le (copies (electricTerm M g) J) ha x
  have h3 : (1 : ℝ) ≤ (1 + Real.log n) ^ 2 * (d + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [Real.log_natCast_nonneg n])) (one_le_pow₀ (by linarith))
  calc _ ≤ ((copies (electricTerm M g) J x + 6 : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ (g ^ 2 * (1 + b) ^ 2 / J + 2) * (1 + Real.log n) ^ 2 * (d + 1) ^ 2 +
        6 * ((1 + Real.log n) ^ 2 * (d + 1) ^ 2) := by push_cast; linarith
    _ = _ := by ring

/-- **Positive constraints for compact QED with a cutoff that does not know the size of the
lattice.** For every coupling `g ≠ 0`, every `Δ > 0`, all powers `s` and `p ≥ 1` and every `b ≥ 0`
there are a penalty `λ ≥ 0`, `k` for static charges, a number `n₀` and constants `γ > 0`, `C`,
`c > 0` and `B` with the following property. Let `Ω` be a normalized ground state of the untruncated
Hamiltonian on the `L × L` lattice, for any `L`, among the states without static charges, with a gap
`Δ` among these states. Let `n ≥ n₀`, let `c₀` be a point, and cut the fluxes at
`M_e = ⌈log (n + d(e, c₀))⌉`. Then there is a unit vector `Φ` on these fluxes with
`‖Ω - Φ‖ ≤ n^{-s}`, and there are finitely many operators `k_i` on the configurations of the
vertices, with anchors `a_i`, such that

* `0 ≤ k_i ≤ 1`, `k_i Φ = 0` and `∑_i k_i ≥ γ (1 - |Φ⟩⟨Φ|)`;
* `k_i` is localized in the ball of radius `l` about `a_i` up to `C e^{-c l^(p/(p+1))}`;
* a vertex at distance at most `b n + d` from `c₀` anchors at most `B (1 + log n)² (d + 1)²` of
  them.

`Φ` is the ground state of the truncated Hamiltonian with the penalty. The gap `Δ` is a hypothesis.
-/
theorem exists_constraints {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ (n₀ : ℕ) (γ C c B : ℝ), 0 < γ ∧ 0 ≤ C ∧ 0 < c ∧ 0 ≤ B ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c₀ : ℤ × ℤ, ∃ Φ : EuclideanSpace ℂ (Config (Window (logHeight (L := L) n c₀))),
          ‖Φ‖ = 1 ∧ ‖Ω - boxIncl (heightEmb (logHeight n c₀)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
          ∃ (κ : Type) (_ : Fintype κ) (a : κ → ↥(rectangularDomain L L))
            (k : κ → Matrix (VertexConfig (logHeight (L := L) n c₀))
              (VertexConfig (logHeight n c₀)) ℂ),
            let Ψ : EuclideanSpace ℂ (VertexConfig (logHeight (L := L) n c₀)) :=
              LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv (logHeight n c₀)) Φ
            (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ψ = 0) ∧
            (γ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤ ∑ i, k i ∧
            (∀ i (l : ℕ), ‖k i - regionExpectation
                (graphBall (planeDomainGraph (rectangularDomain L L)) (a i) l) (k i)‖ ≤
              C * Real.exp (-(c * (l : ℝ) ^ SpectralFilter.kernelExponent p))) ∧
            ∀ (x : ↥(rectangularDomain L L)) (d : ℝ), 0 ≤ d → (supDist x.val c₀ : ℝ) ≤ b * n + d →
              ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
                B * (1 + Real.log n) ^ 2 * (d + 1) ^ 2 := by
  obtain ⟨lam, k, hlam, H⟩ := exists_isGapped_boxMatrix_logHeight hg hΔ
  obtain ⟨n₀, H⟩ := H s
  have hg2 : 0 < (g ^ 2)⁻¹ := by positivity
  set J := (g ^ 2)⁻¹ + 2 * lam with hJ
  have hJ0 : 0 < J := by positivity
  have hΔ2 : 0 < Δ / 2 := half_pos hΔ
  refine ⟨max n₀ 1, Δ / 2 / SpectralFilter.positiveNormalization p (Δ / 2 / 2) J,
    SpectralFilter.positiveConstraintLocalityConst p (Δ / 2) J (localizationPrefactor 2 2 2)
      (1 / 2),
    SpectralFilter.positiveConstraintLocalityRate p (Δ / 2) (localizationVelocity 2 4 (6 * J))
      (1 / 2), g ^ 2 * (1 + b) ^ 2 / J + 2 + 6,
    div_pos hΔ2 (SpectralFilter.positiveNormalization_pos _ _ _),
    SpectralFilter.positiveConstraintLocalityConst_nonneg _ _ _ _ _,
    SpectralFilter.positiveConstraintLocalityRate_pos hp hΔ2 (localizationVelocity_pos _ _ _)
      one_half_pos, by positivity, fun n hn L Ω E₀ hsec c₀ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨E, Φ, hΦ, hgap, hspan, hdist⟩ := H n ((le_max_left _ _).trans hn) L Ω E₀ hsec c₀
  exact ⟨Φ, hΦ, hdist, exists_constraints_of_isGapped _ g hlam k hΔ2 hJ0 le_rfl hp hb hn1 c₀
    (logHeight_symm n c₀) hΦ hgap hspan⟩

/-- **The truncated constraints of compact QED near a region of size `n`.** In the situation of
`LGT.CompactQED.exists_constraints` at `p = 1`, let `S₀` be a set of at most `C₀ n²` vertices at
distance at most `b n` from `c₀`. Truncate the constraints near `S₀` to balls of radius
`r₀ = ⌈C₁ (log n²)²⌉` and more, `LGT.ProductTerms.truncConstraint`. Their sum `H'` has a ground
state `Ω₀` of energy at most `ε = min {n^{-2000}, γ/4}` with a gap `γ/2`, and
`‖Ω₀ - e^{iθ} Φ‖ ≤ 2 √(ε/γ)`. The constants `C₁`, `γ` and `n₀` depend on `g`, `Δ`, `s`, `b` and `C₀`
only. -/
theorem exists_truncated_constraints {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) {b C₀ : ℝ}
    (hb : 0 ≤ b) (hC₀ : 0 ≤ C₀) :
    ∃ (n₀ : ℕ) (γ C₁ B : ℝ), 0 < γ ∧ 0 < C₁ ∧ 0 ≤ B ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c₀ : ℤ × ℤ, ∃ Φ : EuclideanSpace ℂ (Config (Window (logHeight (L := L) n c₀))),
          ‖Φ‖ = 1 ∧ ‖Ω - boxIncl (heightEmb (logHeight n c₀)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
          ∃ (κ : Type) (_ : Fintype κ) (a : κ → ↥(rectangularDomain L L))
            (k : κ → Matrix (VertexConfig (logHeight (L := L) n c₀))
              (VertexConfig (logHeight n c₀)) ℂ),
            (∀ (x : ↥(rectangularDomain L L)) (d : ℝ), 0 ≤ d → (supDist x.val c₀ : ℝ) ≤ b * n + d →
              ((Finset.univ.filter fun i ↦ a i = x).card : ℝ) ≤
                B * (1 + Real.log n) ^ 2 * (d + 1) ^ 2) ∧
            ∀ S₀ : Finset ↥(rectangularDomain L L), (S₀.card : ℝ) ≤ C₀ * (n : ℝ) ^ 2 →
              (∀ x ∈ S₀, (supDist x.val c₀ : ℝ) ≤ b * n) →
              let Ψ : EuclideanSpace ℂ (VertexConfig (logHeight (L := L) n c₀)) :=
                LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv (logHeight n c₀)) Φ
              let k' := fun i ↦ truncConstraint (planeDomainGraph (rectangularDomain L L)) S₀
                ⌈C₁ * Real.log ((n : ℝ) ^ 2) ^ 2⌉₊ (a i) (k i)
              let ε := min (((n : ℝ) ^ 2) ^ (-1000 : ℝ)) (γ / 4)
              (∀ i, 0 ≤ k' i ∧ k' i ≤ 1) ∧
              ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (VertexConfig (logHeight (L := L) n c₀))), ‖Ω₀‖ = 1 ∧
                (∑ i, k' i) *ᵥ WithLp.ofLp Ω₀ = (e : ℂ) • WithLp.ofLp Ω₀ ∧ 0 ≤ e ∧ e ≤ ε ∧
                ((∑ i, k' i) - (e : ℂ) • 1 - ((γ / 2 : ℝ) : ℂ) •
                  (1 - vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))).PosSemidef ∧
                ∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ψ‖ ≤ 2 * √(ε / γ) := by
  obtain ⟨n₀, γ, C, c, B, hγ, hC, hc, hB, H⟩ := exists_constraints hg hΔ s le_rfl hb
  obtain ⟨C₁, hC₁, HT⟩ := exists_truncation hC hc hγ (Kb := 2) zero_le_two (mul_nonneg hB hC₀)
  refine ⟨max n₀ 2, γ, C₁, B, hγ, hC₁, hB, fun n hn L Ω E₀ hsec c₀ ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  obtain ⟨Φ, hΦ, hdist, κ, hκ, a, k, hk, hgap, htail, hcount⟩ :=
    H n ((le_max_left _ _).trans hn) L Ω E₀ hsec c₀
  refine ⟨Φ, hΦ, hdist, κ, hκ, a, k, hcount, fun S₀ hcard hS₀ ↦ ?_⟩
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hLn : 1 + Real.log n ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  obtain ⟨h1, -, e, Ω₀, h2, h3, h4, h5, h6, h7, -⟩ := HT
    (planeDomainGraph (rectangularDomain L L)) a k
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (windowEquiv (logHeight n c₀)) Φ)
    (by rw [LinearIsometryEquiv.norm_map, hΦ]) hk hgap
    (fun i l ↦ by simpa only [kernelExponent_one] using htail i l)
    (fun x d ↦ card_graphBall_planeDomainGraph_le x d) S₀ (B * (1 + Real.log n) ^ 2) (by positivity)
    (fun x hx ↦ by
      refine hcount x _ (Nat.cast_nonneg _) ?_
      -- the distance of `x` from `c₀`
      obtain ⟨y, hy, hxy⟩ := exists_mem_edist_eq_setEdist hx
      obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (hxy ▸ hx)
      have h8 := supDist_le_of_walk w le_rfl
      have h9 : w.length = (setEdist (planeDomainGraph (rectangularDomain L L)) S₀ x).toNat := by
        rw [← hxy, ← hw, ENat.toNat_natCast]
      have h10 : supDist x.val c₀ ≤ supDist x.val y.val + supDist y.val c₀ := by
        simp only [supDist]; omega
      have h11 : (supDist x.val c₀ : ℝ) ≤ supDist x.val y.val + supDist y.val c₀ := by
        exact_mod_cast h10
      have h12 : (supDist x.val y.val : ℝ) ≤
          (setEdist (planeDomainGraph (rectangularDomain L L)) S₀ x).toNat := by
        rw [← h9]; exact_mod_cast h8
      linarith [hS₀ y hy])
    ((n : ℝ) ^ 2) (by nlinarith) (by
      calc B * (1 + Real.log n) ^ 2 * S₀.card ≤ B * (n : ℝ) ^ 2 * (C₀ * (n : ℝ) ^ 2) := by gcongr
        _ = _ := by ring)
  exact ⟨h1, e, Ω₀, h2, h3, h4, h5, h6, h7⟩

end CompactQED

end LGT
