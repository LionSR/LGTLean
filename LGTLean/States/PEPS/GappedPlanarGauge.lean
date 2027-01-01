/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutNorm
import TNLean.PEPS.Approximation.RangePolynomialPEPSClosedConstant
import TNLean.PEPS.AreaLaw.AreaLawTheorem

/-!
# Gapped gauge theories on the square lattice: area law and approximation by PEPS

A Hamiltonian theory with finite-dimensional link spaces on the square lattice, whatever its terms,
is a system of spins on the vertices when every vertex carries its two outgoing links: with `q`
states for a link a vertex has `q²` states, and plaquette terms, electric terms and Gauss law terms
have a bounded range. The two theorems of TNLean on gapped ground states in the plane then apply.
They give, for a unique ground state with a gap `Δ` on the full tensor product of the link spaces,

* an area law with a constant that depends on `q`, the range, the bound of the terms and the gap,
  and not on the size of the lattice (`LGT.PlanarLinks.exists_areaLaw_of_gapped`);
* an approximation within `1/L` by a projected entangled pair state of bond dimension at most
  `C L^c` on the `L × L` lattice (`LGT.PlanarLinks.exists_peps_of_gapped`).

These statements are conditional: **the gap, uniform in the size of the lattice, is a hypothesis.**
They hold at any coupling at which it does. The constants depend on `q`, hence on a cutoff of the
link spaces. At strong coupling the gap is proved, and the area law has a constant independent of
the cutoff, without the theorem in the plane (`LGTLean/Reduction/ProductVacuum/EntropyBound.lean`).

**Scope.** The boundary of the lattice is open. Every vertex of the `L × L` lattice carries a right
and an upper link, also when the link leaves the square. The regions are sets of vertices with their
outgoing links. The approximating state is not shown to be gauge invariant.

## Main definitions

* `LGT.PlanarLinks.Link` — the links, as pairs of a vertex and a direction.
* `LGT.PlanarLinks.blockEquiv`, `LGT.PlanarLinks.blockVector` — the configurations and the states of
  the links as those of spins on the vertices.
* `LGT.PlanarLinks.vertices` — the vertices of a set of links.

## Main results

* `LGT.PlanarLinks.exists_planeInteraction` — an interaction of the links as an interaction of
  finite range in the plane.
* `LGT.PlanarLinks.exists_areaLaw_of_gapped`, `LGT.PlanarLinks.exists_peps_of_gapped`.
-/

open ManyBody Matrix
open TNLean.PEPS.Approximation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace PlanarLinks

/-- The links of the `L × L` square lattice: every vertex carries its outgoing link in the direction
`0`, to the right, and in the direction `1`, upwards. -/
abbrev Link (L : ℕ) : Type := SquareLatticeVertex L L × Fin 2

variable {L : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-! ### Two links as one spin -/

variable (K) in
/-- The states of two links as those of a spin with `|K|²` states. -/
def pairEquiv : (Fin 2 → K) ≃ Fin (Fintype.card K ^ 2) :=
  Fintype.equivFinOfCardEq (by simp)

variable (L K) in
/-- **The configurations of the links as those of spins on the vertices.** -/
def blockEquiv : Config (fun _ : Link L ↦ K) ≃
    Config (Qudits (SquareLatticeVertex L L) (Fintype.card K ^ 2)) :=
  (Equiv.curry (SquareLatticeVertex L L) (Fin 2) K).trans
    (Equiv.arrowCongr (Equiv.refl _) (pairEquiv K))

/-- **A state of the links as a state of spins on the vertices.** -/
def blockVector (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)) :
    EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) (Fintype.card K ^ 2))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (blockEquiv L K) χ

variable (L K) in
/-- The configurations of the links as those of spins on a square in the plane. -/
def planeEquiv : Config (fun _ : Link L ↦ K) ≃
    (↥(rectangularDomain L L) → Fin (Fintype.card K ^ 2)) :=
  (blockEquiv L K).trans (rectangleConfigurationEquiv L L (Fintype.card K ^ 2))

omit [DecidableEq K] in
theorem planeEquiv_symm_apply (σ : ↥(rectangularDomain L L) → Fin (Fintype.card K ^ 2))
    (e : Link L) : (planeEquiv L K).symm σ e =
      (pairEquiv K).symm (σ (rectangleSiteEquiv L L e.1)) e.2 := rfl

omit [DecidableEq K] in
theorem rectangleAreaLawState_blockVector (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)) :
    rectangleAreaLawState (blockVector χ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (planeEquiv L K) χ := rfl

/-- The vertices of a set of links, as sites of the square in the plane. -/
def vertices (s : Finset (Link L)) : Finset ↥(rectangularDomain L L) :=
  s.image fun e ↦ rectangleSiteEquiv L L e.1

/-- An operator on a set of links acts on their vertices. -/
theorem reindex_mem_supportedOperators {s : Finset (Link L)}
    {M : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ}
    (hM : M ∈ supportedOperators (fun _ : Link L ↦ K) s) :
    reindex (planeEquiv L K) (planeEquiv L K) M ∈
      supportedOperators (fun _ : ↥(rectangularDomain L L) ↦ Fin (Fintype.card K ^ 2))
        (vertices s) := by
  -- All links of the vertices of `s`.
  set t : Finset (Link L) := Finset.univ.filter fun e ↦ rectangleSiteEquiv L L e.1 ∈ vertices s
  have ht : ∀ e, e ∈ t ↔ rectangleSiteEquiv L L e.1 ∈ vertices s := fun e ↦ by simp [t]
  have hst : s ⊆ t := fun e he ↦ (ht e).2 (Finset.mem_image_of_mem _ he)
  obtain ⟨h0, h1⟩ := mem_supportedOperators_iff.mp (supportedOperators_mono hst hM)
  refine mem_supportedOperators_iff.mpr ⟨fun x y ⟨u, hu, hne⟩ ↦ ?_,
    fun x y x' y' h2 h3 h4 h5 ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (rectangleSiteEquiv L L).surjective u
    have h2 : (pairEquiv K).symm (x (rectangleSiteEquiv L L w)) ≠
        (pairEquiv K).symm (y (rectangleSiteEquiv L L w)) := fun h ↦
      hne ((pairEquiv K).symm.injective h)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 h2
    exact h0 _ _ ⟨(w, b), fun h ↦ hu ((ht _).1 h), hb⟩
  · refine h1 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) fun e he ↦ ?_
    · rw [planeEquiv_symm_apply, planeEquiv_symm_apply, h2 _ ((ht e).1 he)]
    · rw [planeEquiv_symm_apply, planeEquiv_symm_apply, h3 _ ((ht e).1 he)]
    · rw [planeEquiv_symm_apply, planeEquiv_symm_apply, h4 _ fun h ↦ he ((ht e).2 h)]
    · rw [planeEquiv_symm_apply, planeEquiv_symm_apply, h5 _ fun h ↦ he ((ht e).2 h)]

/-- **An interaction of the links as an interaction of finite range in the plane.** Let the terms
be Hermitian of norm at most `J`, let the vertices of the support of every term be within the
distance `R` of each other, and let at most `m` terms have the same set of vertices. Then the
Hamiltonian is that of an interaction of range `R` in the plane with terms of norm at most `m J`. -/
theorem exists_planeInteraction {ι : Type*} [Fintype ι] {S : ι → Finset (Link L)}
    (Φ : Interaction (fun _ : Link L ↦ K) S) {R m : ℕ} {J : ℝ}
    (hS : ∀ i, IsAdmissibleSupport (rectangularDomain L L) R (vertices (S i)))
    (hm : ∀ T, (Finset.univ.filter fun i ↦ vertices (S i) = T).card ≤ m)
    (hherm : ∀ i, (Φ.term i).IsHermitian) (hJ0 : 0 ≤ J) (hJ : ∀ i, ‖Φ.term i‖ ≤ J) :
    ∃ H : PlaneInteraction (rectangularDomain L L) (Fintype.card K ^ 2) R,
      (∀ T, (H.term T).IsHermitian) ∧ (∀ T, ‖H.term T‖ ≤ m * J) ∧
      H.hamiltonian = reindex (planeEquiv L K) (planeEquiv L K) Φ.hamiltonian := by
  classical
  refine ⟨{ term := fun T ↦ ∑ i with vertices (S i) = T.val,
              reindex (planeEquiv L K) (planeEquiv L K) (Φ.term i)
            mem := fun T ↦ sum_mem fun i hi ↦ by
              rw [← (Finset.mem_filter.1 hi).2]
              exact reindex_mem_supportedOperators (Φ.mem i) }, fun T ↦ ?_, fun T ↦ ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hherm i).reindex _
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i with vertices (S i) = T.val, J := Finset.sum_le_sum fun i _ ↦ by
          rw [Matrix.l2_opNorm_reindex]
          exact hJ i
      _ ≤ m * J := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm T.val) hJ0
  · rw [LocalInteraction.hamiltonian, LocalInteraction.hamiltonian]
    have h1 : reindex (planeEquiv L K) (planeEquiv L K) (∑ i, Φ.term i) =
        ∑ i, reindex (planeEquiv L K) (planeEquiv L K) (Φ.term i) := by
      ext x y
      simp [Matrix.sum_apply]
    rw [h1, ← Finset.sum_fiberwise Finset.univ
      (fun i ↦ (⟨vertices (S i), hS i⟩ : AdmissibleSupport (rectangularDomain L L) R))]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [Subtype.ext_iff]

/-! ### The entropy of a set of vertices -/

/-- **The entropy of the outgoing links of a set of vertices** is the entropy of the spins on these
vertices. -/
theorem regionEntropy_vertices (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K))
    (B : Finset (SquareLatticeVertex L L)) :
    regionEntropy (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (planeEquiv L K) χ)
      (B.map (rectangleSiteEquiv L L).toEmbedding) = regionEntropy χ (B ×ˢ Finset.univ) := by
  set σ := rectangleSiteEquiv L L with hσ
  -- The configurations of the links at the vertices with a property `P`.
  let F : ∀ (P : Link L → Prop) (P' : ↥(rectangularDomain L L) → Prop)
      (_ : ∀ e : Link L, P e ↔ P' (σ e.1)), ({e // P e} → K) ≃
        ({u // P' u} → Fin (Fintype.card K ^ 2)) := fun P P' h ↦
    { toFun a u := pairEquiv K fun b ↦ a ⟨(σ.symm u.val, b), (h _).2 (by simpa using u.property)⟩
      invFun c e := (pairEquiv K).symm (c ⟨σ e.val.1, (h _).1 e.property⟩) e.val.2
      left_inv a := by
        funext ⟨⟨v, b⟩, he⟩
        simp
      right_inv c := by
        funext ⟨u, hu⟩
        obtain ⟨w, rfl⟩ := σ.surjective u
        simp only [Equiv.symm_apply_apply]
        exact (pairEquiv K).apply_symm_apply (c ⟨σ w, hu⟩) }
  have hB : ∀ e : Link L, e ∈ B ×ˢ (Finset.univ : Finset (Fin 2)) ↔
      σ e.1 ∈ B.map σ.toEmbedding := fun e ↦ by simp
  let eA := F _ _ hB
  let eC := F (fun e ↦ e ∉ B ×ˢ (Finset.univ : Finset (Fin 2))) (fun u ↦ u ∉ B.map σ.toEmbedding)
    fun e ↦ not_congr (hB e)
  have hM : ProductVacuum.cutMatrix (B.map σ.toEmbedding) (WithLp.toLp 1 (WithLp.ofLp
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (planeEquiv L K) χ))) =
      (ProductVacuum.cutMatrix (B ×ˢ Finset.univ) (WithLp.toLp 1 (WithLp.ofLp χ))).submatrix
        eA.symm eC.symm := by
    ext a c
    rw [submatrix_apply, ProductVacuum.cutMatrix, ProductVacuum.cutMatrix, of_apply, of_apply]
    refine congrArg (WithLp.ofLp χ) (funext fun e ↦ ?_)
    change (planeEquiv L K).symm _ e = _
    rw [planeEquiv_symm_apply]
    by_cases he : e ∈ B ×ˢ (Finset.univ : Finset (Fin 2))
    · have he' := (hB e).1 he
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, ← hσ, he', ↓reduceDIte]
      rfl
    · have he' : σ e.1 ∉ B.map σ.toEmbedding := fun h ↦ he ((hB e).2 h)
      simp only [Equiv.piEquivPiSubtypeProd_symm_apply, he, ← hσ, he', ↓reduceDIte]
      rfl
  have hρ : regionState (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (planeEquiv L K) χ)
      (B.map σ.toEmbedding) = (regionState χ (B ×ˢ Finset.univ)).submatrix eA.symm eA.symm := by
    rw [ProductVacuum.regionState_eq_cutMatrix, ProductVacuum.regionState_eq_cutMatrix, hM,
      conjTranspose_submatrix, submatrix_mul_equiv]
  rw [regionEntropy, regionEntropy]
  simp only [hρ]
  exact vonNeumannEntropy_submatrix_equiv eA.symm _ (regionState_isHermitian _ _)

/-! ### Gapped ground states -/

/-- **A gapped theory on the links of the square lattice**: the Hamiltonian `H` is a sum of
Hermitian terms of norm at most `J`, every term on links whose vertices are within the distance `R`
of each other, with at most `m` terms for the same set of vertices, and `χ` spans the ground space
of `H`, with a gap at least `Δ` on the full tensor product of the link spaces. -/
structure IsGappedGroundState (R m : ℕ) (J Δ : ℝ)
    (H : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ) (E₀ : ℝ)
    (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)) : Prop where
  /-- The Hamiltonian is a sum of terms of bounded norm and range. -/
  exists_interaction : ∃ (ι : Type) (_ : Fintype ι) (S : ι → Finset (Link L))
    (Φ : Interaction (fun _ : Link L ↦ K) S),
    (∀ i, IsAdmissibleSupport (rectangularDomain L L) R (vertices (S i))) ∧
    (∀ T, (Finset.univ.filter fun i ↦ vertices (S i) = T).card ≤ m) ∧
    (∀ i, (Φ.term i).IsHermitian) ∧ (∀ i, ‖Φ.term i‖ ≤ J) ∧ Φ.hamiltonian = H
  /-- The ground state is a unit vector. -/
  norm_eq_one : ‖χ‖ = 1
  /-- The Hamiltonian has a gap. -/
  isGapped : IsGapped H E₀ Δ
  /-- The ground state is unique. -/
  groundSpace_eq : groundSpace H E₀ = Submodule.span ℂ {χ}

/-- **A gap implies an area law**, for a gauge theory with finite-dimensional link spaces on the
square lattice, at any coupling. For every set `K` of states of a link, range `R`, multiplicity `m`,
bound `J` and gap `Δ` there is a constant `C` such that on the `L × L` lattice, for every `L` and
every Hamiltonian with these data and a unique ground state, the entropy of the ground state on the
outgoing links of every set `B` of vertices is at most `C` times the number of edges of the square
lattice between `B` and its complement. The constant depends on `|K|`, hence on a cutoff.

This is TNLean's `uniformAreaLaw`, the area law of OpenAI, *A two-dimensional area law from a global
spectral gap*, Theorem 1.1, for the spins formed by the two outgoing links of every vertex. -/
theorem exists_areaLaw_of_gapped (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (R m : ℕ)
    {J Δ : ℝ} (hJ : 0 < J) (hm : 1 ≤ m) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ)
      (H : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ)
      (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)),
      IsGappedGroundState R m J Δ H E₀ χ → ∀ B : Finset (SquareLatticeVertex L L),
        regionEntropy χ (B ×ˢ Finset.univ) ≤ C * (edgeBoundary
          (planeDomainGraph (rectangularDomain L L))
          (B.map (rectangleSiteEquiv L L).toEmbedding)).card := by
  have hq : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  have hmJ : 0 < m * J := mul_pos (by exact_mod_cast hm) hJ
  obtain ⟨C, hC, h⟩ := TNLean.PEPS.AreaLaw.uniformAreaLaw _ hq R (m * J) Δ hmJ hΔ
  refine ⟨C, hC, fun L H E₀ χ hχ B ↦ ?_⟩
  obtain ⟨ι, _, S, Φ, h1, h2, h3, h4, rfl⟩ := hχ.exists_interaction
  obtain ⟨H', h5, h6, h7⟩ := exists_planeInteraction Φ h1 h2 h3 hJ.le h4
  rw [← regionEntropy_vertices]
  refine h _ H' h5 h6 E₀ _ ?_ ?_ ?_ _
  · rw [LinearIsometryEquiv.norm_map, hχ.norm_eq_one]
  · rw [h7, isGapped_reindex_iff]
    exact hχ.isGapped
  · rw [h7]
    exact groundSpace_reindex_eq_span _ hχ.groundSpace_eq

/-- **A gap implies an approximation by projected entangled pair states**, for a gauge theory with
finite-dimensional link spaces on the square lattice, at any coupling. For every set `K` of at
least two states of a link, range `R`, multiplicity `m`, bound `J` and gap `Δ` there are `C, c > 0`
such that on the `L × L` lattice, for every `L ≥ 2` and every Hamiltonian with these data and a
unique ground state, the ground state is within `1/L`, up to a phase, of the normalized vector of a
projected entangled pair state on the vertices, with the two outgoing links of a vertex as its
physical spin, and with bond dimensions at most `C L^c`. The constants depend on `|K|`, hence on a
cutoff. The state is not shown to be gauge invariant.

This is TNLean's `rangePolynomialPEPSApproximation`, after OpenAI, *Polynomial PEPS approximation of
gapped square-grid ground states*, Theorem 1.1. -/
theorem exists_peps_of_gapped (K : Type) [Fintype K] [DecidableEq K] (hK : 2 ≤ Fintype.card K)
    {R m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℕ), 2 ≤ L →
      ∀ (H : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ)
      (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)),
      IsGappedGroundState R m J Δ H E₀ χ →
        HasPEPSApproximation C c L (Fintype.card K ^ 2) (blockVector χ) := by
  have hq : 2 ≤ Fintype.card K ^ 2 := hK.trans (Nat.le_self_pow two_ne_zero _)
  have hmJ : 0 < m * J := mul_pos (by exact_mod_cast hm) hJ
  obtain ⟨C, c, hC, hc, h⟩ := rangePolynomialPEPSApproximation _ hq R hR (m * J) Δ hmJ hΔ
  refine ⟨C, c, hC, hc, fun L hL H E₀ χ hχ ↦ h L hL _ ?_⟩
  obtain ⟨ι, _, S, Φ, h1, h2, h3, h4, rfl⟩ := hχ.exists_interaction
  obtain ⟨H', h5, h6, h7⟩ := exists_planeInteraction Φ h1 h2 h3 hJ.le h4
  refine ⟨H', h5, h6, E₀, ?_, ?_, ?_⟩
  · rw [rectangleAreaLawState_blockVector, LinearIsometryEquiv.norm_map, hχ.norm_eq_one]
  · rw [h7, isGapped_reindex_iff]
    exact hχ.isGapped
  · rw [h7, rectangleAreaLawState_blockVector]
    exact groundSpace_reindex_eq_span _ hχ.groundSpace_eq

/-- The position of a link: the vertex where it begins. -/
def linkPos {L : ℕ} (e : Link L) : ↥(rectangularDomain L L) := rectangleSiteEquiv L L e.1

end PlanarLinks

end LGT

end
