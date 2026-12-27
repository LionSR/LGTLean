/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicPlaquettePairs
import LGTLean.Models.YangMills.GlueballStates
import LGTLean.Models.YangMills.LatticeSymmetry
import LGTLean.Models.YangMills.PlaquetteVariance
import LGTLean.Models.YangMills.PositiveWaves
import LGTLean.Realization.HaarHolonomy

/-!
# The magnetic energy between the states of one plaquette

For a compact group of unitary matrices, `D : G → U(N)` faithful and without invariant vectors, let
`χ_{p, s}(U)` be the trace of the holonomy of the plaquette `p` of the torus in the orientation `s`.
The matrix elements of the magnetic energy between the states `χ_{p, s}` are integrals of products
of three of these functions. If the three plaquettes are not all equal, then one of them has a link
that the two others do not have, since two different plaquettes have at most one common link, and
the integral vanishes. For three equal plaquettes it is the integral of the characters over the
group (`LGT.YangMills.integral_plaquetteTrace`). So

`⟨χ_{p, s}, (Σ_r β_r tr U_r + h.c.) χ_{q, s'}⟩ = δ_{pq} ∫ conj(χ_s) (β_p χ + β̄_p χ̄) χ_{s'}`

(`LGT.YangMills.IsLinkBasis.inner_magnetic_plaquettes`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp Kronecker

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {L D : ℕ}

variable (D₀) in
/-- The character of `D` or its complex conjugate. -/
def orientedTrace (s : Bool) (g : G) : ℂ := if s then (D₀ g⁻¹).trace else (D₀ g).trace

variable (D₀) in
/-- The trace of the holonomy of a plaquette in one of the two orientations. -/
def plaquetteTrace (p : PlaquetteIndex L D) (s : Bool) (u : (Fin D → ZMod L) × Fin D → G) : ℂ :=
  orientedTrace D₀ s ((hypercubicSquares L D p).2.holonomy u)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem star_orientedTrace (hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ) (s : Bool) (g : G) :
    star (orientedTrace D₀ s g) = orientedTrace D₀ (!s) g := by
  have h1 : ∀ g, star (D₀ g).trace = (D₀ g⁻¹).trace := fun g ↦ by
    rw [← Matrix.trace_conjTranspose]
    congr 1
    have h3 := Matrix.mem_unitaryGroup_iff'.1 (hU g)
    have h4 : D₀ g * D₀ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc (D₀ g)ᴴ = (star (D₀ g)) * (D₀ g * D₀ g⁻¹) := by
          rw [h4, mul_one, star_eq_conjTranspose]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  cases s <;> simp [orientedTrace, h1]

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The path around a plaquette in one of the two orientations. -/
private def orientedPath (p : PlaquetteIndex L D) (s : Bool) :
    (hypercubicTorus L D).Path p.1 p.1 :=
  if s then (hypercubicSquares L D p).2.reverse else (hypercubicSquares L D p).2

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
private theorem plaquetteTrace_eq (p : PlaquetteIndex L D) (s : Bool)
    (u : (Fin D → ZMod L) × Fin D → G) :
    plaquetteTrace D₀ p s u = (D₀ ((orientedPath p s).holonomy u)).trace := by
  cases s
  · rfl
  · change (D₀ _⁻¹).trace = (D₀ ((hypercubicSquares L D p).2.reverse.holonomy u)).trace
    rw [Lattice.Path.holonomy_reverse]

private theorem count_orientedPath [Fact (1 < L)] (p : PlaquetteIndex L D) (s : Bool)
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D p).2.links) :
    (orientedPath p s).linkList.count e = 1 := by
  have h1 : (orientedPath p s).linkList.Nodup := by
    have h2 := nodup_orientedSteps p s
    have h3 : (orientedSteps p s).map Prod.fst = (orientedPath p s).linkList := by
      cases s
      · rfl
      · change (reverseSteps _).map Prod.fst =
          (hypercubicSquares L D p).2.reverse.steps.map Prod.fst
        rw [Lattice.Path.steps_reverse]
        rfl
    rwa [h3] at h2
  refine List.count_eq_one_of_mem h1 ?_
  cases s
  · exact (Lattice.Path.mem_links_iff _).1 he
  · change e ∈ (hypercubicSquares L D p).2.reverse.linkList
    rw [← Lattice.Path.mem_links_iff, Lattice.Path.links_reverse]
    exact he

private theorem notMem_orientedPath (p : PlaquetteIndex L D) (s : Bool)
    {e : (Fin D → ZMod L) × Fin D} (he : e ∉ (hypercubicSquares L D p).2.links) :
    e ∉ (orientedPath p s).linkList := by
  cases s
  · exact fun h ↦ he ((Lattice.Path.mem_links_iff _).2 h)
  · change e ∉ (hypercubicSquares L D p).2.reverse.linkList
    rw [← Lattice.Path.mem_links_iff, Lattice.Path.links_reverse]
    exact he

/-- Three plaquettes that are not all equal: one of them has a link that the others do not have. -/
theorem exists_link_of_not_equal (hL : 3 ≤ L) {p q r : PlaquetteIndex L D}
    (h : ¬(p = q ∧ q = r)) : ∃ e,
      (e ∈ (hypercubicSquares L D p).2.links ∧ e ∉ (hypercubicSquares L D q).2.links ∧
        e ∉ (hypercubicSquares L D r).2.links) ∨
      (e ∈ (hypercubicSquares L D q).2.links ∧ e ∉ (hypercubicSquares L D p).2.links ∧
        e ∉ (hypercubicSquares L D r).2.links) ∨
      (e ∈ (hypercubicSquares L D r).2.links ∧ e ∉ (hypercubicSquares L D p).2.links ∧
        e ∉ (hypercubicSquares L D q).2.links) := by
  have : Fact (1 < L) := ⟨by omega⟩
  -- a plaquette different from two others
  have key : ∀ {p q r : PlaquetteIndex L D}, p ≠ q → p ≠ r →
      ∃ e ∈ (hypercubicSquares L D p).2.links, e ∉ (hypercubicSquares L D q).2.links ∧
        e ∉ (hypercubicSquares L D r).2.links := fun {p q r} hq hr ↦ by
    by_contra! hcon
    have h1 : (hypercubicSquares L D p).2.links ⊆
        ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links) ∪
          ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D r).2.links) := fun e he ↦ by
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
      by_cases h2 : e ∈ (hypercubicSquares L D q).2.links
      · exact .inl ⟨he, h2⟩
      · exact .inr ⟨he, hcon e he h2⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := card_inter_links_hypercubicSquares_le hL hq
    have h4 := card_inter_links_hypercubicSquares_le hL hr
    rw [card_links_hypercubicSquares] at h2
    omega
  by_cases hpq : p = q
  · have hqr : r ≠ q := fun h' ↦ h ⟨hpq, h'.symm⟩
    obtain ⟨e, h1, h2, h3⟩ := key (hpq ▸ hqr : r ≠ p) hqr
    exact ⟨e, .inr (.inr ⟨h1, h2, h3⟩)⟩
  by_cases hpr : p = r
  · obtain ⟨e, h1, h2, h3⟩ := key (Ne.symm hpq) (hpr ▸ Ne.symm hpq : q ≠ r)
    exact ⟨e, .inr (.inl ⟨h1, h2, h3⟩)⟩
  obtain ⟨e, h1, h2, h3⟩ := key hpq hpr
  exact ⟨e, .inl ⟨h1, h2, h3⟩⟩

theorem memLp_plaquetteTrace [NeZero L] (hD : Continuous D₀) (p : PlaquetteIndex L D) (s : Bool) :
    MemLp (plaquetteTrace D₀ p s) ⊤ (Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) := by
  rw [show plaquetteTrace D₀ p s = fun u ↦ (D₀ ((orientedPath p s).holonomy u)).trace from
    funext fun u ↦ plaquetteTrace_eq p s u]
  exact memLp_trace_holonomy μ hD (orientedPath p s)

/-- **The integral of the product of three plaquettes** vanishes, if they are not all equal. -/
theorem integral_plaquetteTrace_eq_zero [NeZero L] (hL : 3 ≤ L) (hD : Continuous D₀)
    (h0 : ∀ v : n → ℂ, (∀ g, D₀ g *ᵥ v = v) → v = 0) {p q r : PlaquetteIndex L D}
    (h : ¬(p = q ∧ q = r)) (s t s' : Bool) :
    ∫ u, plaquetteTrace D₀ p s u * plaquetteTrace D₀ q t u * plaquetteTrace D₀ r s' u
      ∂(Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) = 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have key : ∀ (p q r : PlaquetteIndex L D) (s t s' : Bool) (e : (Fin D → ZMod L) × Fin D),
      e ∈ (hypercubicSquares L D p).2.links → e ∉ (hypercubicSquares L D q).2.links →
      e ∉ (hypercubicSquares L D r).2.links →
      ∫ u, plaquetteTrace D₀ q t u * plaquetteTrace D₀ r s' u * plaquetteTrace D₀ p s u
        ∂(Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) = 0 := fun p q r s t s' e h1 h2 h3 ↦ by
    have h4 := integral_mul_trace_holonomy_eq_zero μ hD h0 (orientedPath p s)
      (count_orientedPath p s h1)
      (K := fun u ↦ plaquetteTrace D₀ q t u * plaquetteTrace D₀ r s' u)
      (memLp_top_mul (memLp_plaquetteTrace μ hD q t) (memLp_plaquetteTrace μ hD r s'))
      (fun g g' hg ↦ by
        rw [plaquetteTrace_eq, plaquetteTrace_eq, plaquetteTrace_eq, plaquetteTrace_eq,
          (orientedPath q t).holonomy_congr fun e' he' ↦ hg e' fun h' ↦
            notMem_orientedPath q t h2 (h' ▸ he'),
          (orientedPath r s').holonomy_congr fun e' he' ↦ hg e' fun h' ↦
            notMem_orientedPath r s' h3 (h' ▸ he')])
    simpa only [← plaquetteTrace_eq] using h4
  obtain ⟨e, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_link_of_not_equal hL h
  · refine Eq.trans (integral_congr_ae (.of_forall fun u ↦ ?_)) (key p q r s t s' e h1 h2 h3)
    ring
  · refine Eq.trans (integral_congr_ae (.of_forall fun u ↦ ?_)) (key q p r t s s' e h1 h2 h3)
    ring
  · exact key r p q s' s t e h1 h2 h3

/-- The representation with the character `orientedTrace s`. -/
private def orientedRep (D₀ : G →* Matrix n n ℂ) (s : Bool) : G →* Matrix n n ℂ :=
  if s then (starRingEnd ℂ).mapMatrix.toMonoidHom.comp D₀ else D₀

/-- **The integral of the product of three functions of one plaquette** is that of the characters
over the group. -/
theorem integral_plaquetteTrace_self [NeZero L] [Fact (1 < L)] (hD : Continuous D₀)
    (hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ) (p : PlaquetteIndex L D) (s t s' : Bool) :
    ∫ u, plaquetteTrace D₀ p s u * plaquetteTrace D₀ p t u * plaquetteTrace D₀ p s' u
      ∂(Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) =
        ∫ g, orientedTrace D₀ s g * orientedTrace D₀ t g * orientedTrace D₀ s' g ∂μ := by
  have hc : ∀ s, Continuous (orientedRep D₀ s) := fun s ↦ by
    cases s
    · exact hD
    · exact continuous_matrix fun i j ↦ (hD.matrix_elem i j).star
  have htr : ∀ s g, (orientedRep D₀ s g).trace = orientedTrace D₀ s g := fun s g ↦ by
    cases s
    · rfl
    · rw [← star_star (orientedTrace D₀ true g), star_orientedTrace hU]
      change ((D₀ g).map (starRingEnd ℂ)).trace = star (D₀ g).trace
      simp [Matrix.trace]
  let R : G →* Matrix ((n × n) × n) ((n × n) × n) ℂ :=
    kroneckerHom (kroneckerHom (orientedRep D₀ s) (orientedRep D₀ t)) (orientedRep D₀ s')
  have hR : ∀ g, (R g).trace =
      orientedTrace D₀ s g * orientedTrace D₀ t g * orientedTrace D₀ s' g := fun g ↦ by
    change ((orientedRep D₀ s g ⊗ₖ orientedRep D₀ t g) ⊗ₖ orientedRep D₀ s' g).trace = _
    rw [trace_kronecker, trace_kronecker, htr, htr, htr]
  have hRc : Continuous R := continuous_matrix fun i j ↦
    (((hc s).matrix_elem _ _).mul ((hc t).matrix_elem _ _)).mul ((hc s').matrix_elem _ _)
  obtain ⟨e, he⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
    rw [← Finset.card_pos, card_links_hypercubicSquares]
    norm_num
  have h := integral_trace_holonomy μ hRc (orientedPath p false) (count_orientedPath p false he)
  simp only [hR] at h
  exact h

section States

variable {μ} {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) [NeZero L]
  {J : ConfigL2 ((Fin D → ZMod L) × Fin D) κ ≃ₗᵢ[ℂ]
    Lp ℂ 2 (Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ)}
  (hJ : ∀ ψ, J (toL2 (configBasis b (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)) ψ) =
    waveLp (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D) μ hD ψ)

include hb

omit [NeZero L] in
/-- The magnetic energy has the value zero in the state without flux. -/
theorem IsLinkBasis.inner_magnetic_bare [NeZero L] [Fact (1 < L)]
    (h0 : ∀ v : n → ℂ, (∀ g, D₀ g *ᵥ v = v) → v = 0) (β : PlaquetteIndex L D → ℂ) :
    ⟪(ketL2 fun _ ↦ o : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
      (∑ r, hb.magneticOperator (β r) (hypercubicSquares L D r).2.steps) (ketL2 fun _ ↦ o)⟫_ℂ =
        0 := by
  have h1 : ∀ (p : PlaquetteIndex L D) s, ⟪(ketL2 fun _ ↦ o : ConfigL2 _ κ),
      hb.loopOperator (orientedSteps p s) (ketL2 fun _ ↦ o)⟫_ℂ = 0 := fun p s ↦ by
    have h2 := nodup_orientedSteps p s
    have h3 : (orientedSteps p s).map Prod.fst ≠ [] := fun h ↦ by
      obtain ⟨e, he⟩ : (hypercubicSquares L D p).2.links.Nonempty := by
        rw [← Finset.card_pos, card_links_hypercubicSquares]
        norm_num
      have h4 := (mem_map_fst_orientedSteps p s e).2 he
      rw [h] at h4
      exact List.not_mem_nil h4
    cases hl : orientedSteps p s with
    | nil => exact absurd (by rw [hl]; rfl) h3
    | cons t l =>
      rw [hl, List.map_cons, List.nodup_cons] at h2
      exact hb.inner_loopOperator_bare h0 h2.1
  rw [_root_.sum_apply, inner_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [IsLinkBasis.magneticOperator, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right]
  have h2 := h1 p false
  have h3 := h1 p true
  simp only [orientedSteps, Bool.false_eq_true, ite_false, ite_true] at h2 h3
  rw [h2, h3, mul_zero, mul_zero, add_zero]

include hJ

omit [μ.IsMulLeftInvariant] in
/-- `tr U_p` multiplies the wave functions by the trace of the holonomy. -/
theorem IsLinkBasis.coeFn_loopOperator_orientedSteps (p : PlaquetteIndex L D) (s : Bool)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    J (hb.loopOperator (orientedSteps p s) ψ) =ᵐ[Measure.pi fun _ ↦ μ]
      fun u ↦ plaquetteTrace D₀ p s u * J ψ u := by
  have h1 : ∀ z : ℂ, J (hb.magneticOperator z (hypercubicSquares L D p).2.steps ψ) =ᵐ[
      Measure.pi fun _ ↦ μ] fun u ↦ (z * plaquetteTrace D₀ p false u +
        star z * plaquetteTrace D₀ p true u) * J ψ u := fun z ↦ by
    have h2 := hb.coeFn_magneticOperator hJ (P := Unit) (fun _ ↦ z)
      (fun _ ↦ hypercubicSquares L D p) ψ
    simp only [Finset.univ_unique, Finset.sum_singleton, magneticValue,
      Lattice.Path.holonomy_reverse] at h2
    exact h2
  have h2 : J (hb.loopOperator (orientedSteps p s) ψ) = (1 / 2 : ℂ) •
      (J (hb.magneticOperator 1 (hypercubicSquares L D p).2.steps ψ) +
        (if s then Complex.I else -Complex.I) •
          J (hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps ψ)) := by
    rw [hb.loopOperator_orientedSteps, _root_.smul_apply, _root_.add_apply, _root_.smul_apply,
      map_smul, map_add, map_smul]
  rw [h2]
  filter_upwards [h1 1, h1 Complex.I, Lp.coeFn_smul (1 / 2 : ℂ)
      (J (hb.magneticOperator 1 (hypercubicSquares L D p).2.steps ψ) +
        (if s then Complex.I else -Complex.I) •
          J (hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps ψ)),
    Lp.coeFn_add (J (hb.magneticOperator 1 (hypercubicSquares L D p).2.steps ψ))
      ((if s then Complex.I else -Complex.I) •
        J (hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps ψ)),
    Lp.coeFn_smul (if s then Complex.I else -Complex.I)
      (J (hb.magneticOperator Complex.I (hypercubicSquares L D p).2.steps ψ))]
    with u k1 k2 k3 k4 k5
  rw [k3, Pi.smul_apply, k4, Pi.add_apply, k5, Pi.smul_apply, k1, k2]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [star_one, hI]
  cases s
  · simp only [Bool.false_eq_true, ite_false, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * plaquetteTrace D₀ p false u * J ψ u +
      (1 / 2 : ℂ) * plaquetteTrace D₀ p true u * J ψ u) * hI2
  · simp only [ite_true, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * plaquetteTrace D₀ p false u * J ψ u -
      (1 / 2 : ℂ) * plaquetteTrace D₀ p true u * J ψ u) * hI2

omit [μ.IsMulLeftInvariant] in
/-- The wave function of the state without flux is a constant phase. -/
theorem IsLinkBasis.exists_vacuum_wave : ∃ ω : ℂ, ‖ω‖ = 1 ∧
    J (ketL2 fun _ ↦ o) =ᵐ[Measure.pi fun _ ↦ μ] fun _ ↦ ω := by
  classical
  obtain ⟨r, hr⟩ := hb.vacuum
  set E := (Fin D → ZMod L) × Fin D with hE
  have h1 : J (ketL2 fun _ ↦ o) =
      waveLp (Fin D → ZMod L) E μ hD (configBasis b (Fin D → ZMod L) E fun _ ↦ o) := by
    rw [← hJ, toL2_basis_eq_ketL2]
  have h2 : ∀ u : E → G, wave (configBasis b (Fin D → ZMod L) E fun _ ↦ o) u = ∏ _e : E, r :=
    fun u ↦ by
    rw [configBasis_eq_productState, wave_productState]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [hr]
    simp [Algebra.algebraMap_eq_smul_one]
  have h3 : J (ketL2 fun _ ↦ o) =ᵐ[Measure.pi fun _ : E ↦ μ] fun _ ↦ ∏ _e : E, r := by
    rw [h1]
    exact (coeFn_waveLp (μ := μ) hD _).trans (.of_forall h2)
  refine ⟨_, ?_, h3⟩
  have h4 : ⟪J (ketL2 fun _ ↦ o), J (ketL2 fun _ ↦ o)⟫_ℂ = 1 := by
    rw [J.inner_map_map, inner_self_eq_norm_sq_to_K, LocalCutoff.norm_ketL2_eq_one]
    norm_num
  rw [L2.inner_def, integral_congr_ae (g := fun _ ↦ ((‖∏ _e : E, r‖ ^ 2 : ℝ) : ℂ)) (by
    filter_upwards [h3] with u hu
    rw [hu, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow])] at h4
  rw [integral_const, probReal_univ, one_smul] at h4
  have h5 : ‖∏ _e : E, r‖ ^ 2 = 1 := by exact_mod_cast h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5

/-- **The magnetic energy between the states of the plaquettes.** It has matrix elements between the
two orientations of one plaquette only, which are integrals of three characters. -/
theorem IsLinkBasis.inner_magnetic_plaquettes (hL : 3 ≤ L)
    (h0 : ∀ v : n → ℂ, (∀ g, D₀ g *ᵥ v = v) → v = 0) (β : PlaquetteIndex L D → ℂ)
    (p q : PlaquetteIndex L D) (s s' : Bool) :
    ⟪hb.loopOperator (orientedSteps p s) (ketL2 fun _ ↦ o),
      (∑ r, hb.magneticOperator (β r) (hypercubicSquares L D r).2.steps)
        (hb.loopOperator (orientedSteps q s') (ketL2 fun _ ↦ o))⟫_ℂ =
      if p = q then
        β p * ∫ g, orientedTrace D₀ (!s) g * orientedTrace D₀ false g * orientedTrace D₀ s' g ∂μ +
          star (β p) *
            ∫ g, orientedTrace D₀ (!s) g * orientedTrace D₀ true g * orientedTrace D₀ s' g ∂μ
      else 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨ω, hω, hω'⟩ := hb.exists_vacuum_wave hJ
  have hωω : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω]
    norm_num
  have hint : ∀ (p q r : PlaquetteIndex L D) (s t s' : Bool), Integrable (fun u ↦
      plaquetteTrace D₀ p s u * plaquetteTrace D₀ q t u * plaquetteTrace D₀ r s' u)
        (Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) :=
    fun p q r s t s' ↦ (memLp_top_mul (memLp_top_mul (memLp_plaquetteTrace μ hD p s)
      (memLp_plaquetteTrace μ hD q t)) (memLp_plaquetteTrace μ hD r s')).integrable le_top
  have hint₂ : ∀ r, Integrable (fun u ↦ β r * (plaquetteTrace D₀ p (!s) u *
      plaquetteTrace D₀ r false u * plaquetteTrace D₀ q s' u) + star (β r) *
        (plaquetteTrace D₀ p (!s) u * plaquetteTrace D₀ r true u * plaquetteTrace D₀ q s' u))
        (Measure.pi fun _ : (Fin D → ZMod L) × Fin D ↦ μ) := fun r ↦
    ((hint _ _ _ _ _ _).const_mul _).add ((hint _ _ _ _ _ _).const_mul _)
  rw [← J.inner_map_map, L2.inner_def, integral_congr_ae (g := fun u ↦ ∑ r,
    (β r * (plaquetteTrace D₀ p (!s) u * plaquetteTrace D₀ r false u * plaquetteTrace D₀ q s' u) +
      star (β r) * (plaquetteTrace D₀ p (!s) u * plaquetteTrace D₀ r true u *
        plaquetteTrace D₀ q s' u))) (by
    filter_upwards [hω', hb.coeFn_loopOperator_orientedSteps hJ p s (ketL2 fun _ ↦ o),
      hb.coeFn_loopOperator_orientedSteps hJ q s' (ketL2 fun _ ↦ o),
      hb.coeFn_magneticOperator hJ β (hypercubicSquares L D)
        (hb.loopOperator (orientedSteps q s') (ketL2 fun _ ↦ o))] with u k1 k2 k3 k4
    have k5 : magneticValue D₀ β (hypercubicSquares L D) u =
        ∑ r, (β r * plaquetteTrace D₀ r false u + star (β r) * plaquetteTrace D₀ r true u) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Lattice.Path.holonomy_reverse]; rfl
    have k6 : star (plaquetteTrace D₀ p s u) = plaquetteTrace D₀ p (!s) u :=
      star_orientedTrace hU _ _
    rw [RCLike.inner_apply, k4, k3, k2, k1, k5, map_mul, ← Complex.star_def, k6,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    linear_combination ((β r * plaquetteTrace D₀ r false u +
      star (β r) * plaquetteTrace D₀ r true u) * plaquetteTrace D₀ q s' u *
        plaquetteTrace D₀ p (!s) u) * hωω)]
  rw [integral_finsetSum _ fun r _ ↦ hint₂ r]
  simp_rw [integral_add ((hint _ _ _ _ _ _).const_mul _) ((hint _ _ _ _ _ _).const_mul _),
    integral_const_mul]
  split_ifs with hpq
  · subst hpq
    rw [Finset.sum_eq_single p (fun r _ hr ↦ by
        rw [integral_plaquetteTrace_eq_zero μ hL hD h0 (fun h ↦ hr h.2),
          integral_plaquetteTrace_eq_zero μ hL hD h0 (fun h ↦ hr h.2), mul_zero, mul_zero,
          add_zero]) fun h ↦ absurd (Finset.mem_univ _) h,
      integral_plaquetteTrace_self μ hD hU, integral_plaquetteTrace_self μ hD hU]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [integral_plaquetteTrace_eq_zero μ hL hD h0 (fun h ↦ hpq (h.1.trans h.2)),
      integral_plaquetteTrace_eq_zero μ hL hD h0 (fun h ↦ hpq (h.1.trans h.2)), mul_zero, mul_zero,
      add_zero]

end States

end YangMills

end LGT

end
