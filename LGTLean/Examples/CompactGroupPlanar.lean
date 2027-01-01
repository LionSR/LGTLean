/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDPlanar
import LGTLean.Models.YangMills.PlaquetteProducts
import LGTLean.Realization.CasimirCounting
import LGTLean.States.PEPS.CompactGroupCutoff

/-!
# The pure gauge theory of a compact group is a planar Hamiltonian

Let `G` be a compact matrix group, `D` its representation by unitary `N × N` matrices, and

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_x R_x`, `a₀ ≤ a_e ≤ a₁`, `|β_p| ≤ B`,

on the links of the `L × L` square lattice, without a cutoff, on `ℓ²(links → κ)` for an orthonormal
eigenbasis of the electric energy of a link. The operators `R_x` stand for a penalty for the
violation of Gauss' law at the vertex `x`. Their properties are hypotheses
(`LGT.YangMills.IsVertexTerm`): `R_x` acts on the links that begin or end at `x`, is self-adjoint
with `‖R_x‖ ≤ ρ`, and does not raise the electric energy of a link. With `R = 0` the hypotheses
hold.

**This Hamiltonian satisfies the hypotheses `LGT.LocalCutoff.IsPlanarHamiltonian` of the general
theory, with bounds that do not depend on `L`** (`LGT.YangMills.isPlanarHamiltonian_vertexTerm`).
The height of a state of a link is `⌈√(E²/C)⌉`. The group may have several components. Every
plaquette is a sum of at most `2 N⁴` products of operators on single links
(`LGT.YangMills.hasSiteProducts_gaugeTerm`).

For every compact matrix group and all bounds of the couplings a basis and such bounds exist
(`LGT.YangMills.exists_isPlanarHamiltonian`): nothing about the states of a link is assumed.

**What is not here.** No gap is assumed or proved, and no area law is proved. The general theory
asks for a gap of `H` on all states; for a gap on the gauge-invariant states only, the penalty has
to be constructed, see `docs/conjectures/area_law_compact_group.md`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks TNLean.PEPS Filter
open scoped Matrix lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

/-! ### Terms at the vertices -/

/-- **A term at every vertex** of the square lattice, on the links that begin or end there,
self-adjoint, of norm at most `ρ`, that does not raise the height `f` of a link. -/
structure IsVertexTerm {κ : Type*} {L : ℕ} (f : κ → ℕ) (ρ : ℝ)
    (R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ) : Prop where
  /-- The term acts on the links at the vertex. -/
  mem : ∀ x, R x ∈ (configNet (Link L) κ).region (vertexStar x)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ x, IsSelfAdjoint (R x)
  /-- The norm of a term. -/
  norm_le : ∀ x, ‖R x‖ ≤ ρ
  /-- The heights are not raised. -/
  not_raises : ∀ x e N ψ,
    cut {k : Link L → κ | N < f (k e)} (R x (cut {k | f (k e) ≤ N} ψ)) = 0

/-- No term at the vertices. -/
theorem isVertexTerm_zero {κ : Type*} {L : ℕ} (f : κ → ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsVertexTerm (L := L) f ρ fun _ ↦ 0 :=
  ⟨fun _ ↦ zero_mem _, fun _ ↦ .zero _, fun _ ↦ by simpa using hρ, fun _ _ _ _ ↦ by simp⟩

/-! ### The Hamiltonian -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {L : ℕ}

/-- **The bounded terms of the Hamiltonian**: the plaquettes and the terms at the vertices. -/
def IsLinkBasis.gaugeTerm (hb : IsLinkBasis μ hD hU T b ev o c) (β : Corner L → ℂ)
    (R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ) :
    Corner L ⊕ Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ :=
  Sum.elim (fun p ↦ hb.magneticOperator (β p) (plaquette p).steps) R

/-- **The bounds of the Hamiltonian.** They depend on the size `N` of the matrices, on the bounds
`a₀`, `a₁`, `B` of the couplings, on `C`, on the bound `ρ` of the terms at the vertices and on a
bound `Z` of the partition function of a link, not on the lattice. -/
def gaugeBounds (N : ℕ) {C a₀ a₁ B : ℝ} (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (ρ Z : ℝ) : PlanarBounds where
  b := 2
  R := 2
  n := 4
  τ := max (2 * N * B) ρ
  growth m := a₀ * C * ((m : ℝ) - 1) ^ 2 - a₀ * C
  c := a₁ * C
  a := 2
  β := 1
  Z := Z
  tendsto_growth := tendsto_mul_sq_casimirHeight hC ha₀
  τ_nonneg := le_max_of_le_left (by positivity)
  c_nonneg := mul_nonneg (ha₀.le.trans ha₁) hC.le
  β_nonneg := zero_le_one

variable (hb : IsLinkBasis μ hD hU T b ev o c)

/-- The bounded terms are a local interaction. -/
theorem isLocalInteraction_gaugeTerm {C a₀ a₁ B ρ Z : ℝ} (hC : 0 < C) (ha₀ : 0 < a₀)
    (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (h : IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D))
    {β : Corner L → ℂ} (hβ : ∀ p, ‖β p‖ ≤ B)
    {R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    (hR : IsVertexTerm (fun k ↦ casimirHeight C (ev k)) ρ R) :
    IsLocalInteraction (hb.gaugeTerm β R) (planarSupport L) (fun k ↦ casimirHeight C (ev k))
      (gaugeBounds (Fintype.card n) hC ha₀ ha₁ hB ρ Z).τ
      (gaugeBounds (Fintype.card n) hC ha₀ ha₁ hB ρ Z).n := by
  classical
  have hT := hb.isLocalInteraction_magneticOperator h hβ (l := fun p : Corner L ↦
    (plaquette p).steps) (fun p ↦ nodup_map_fst_steps_plaquette p) (m := 2) fun e ↦ by
      simp only [toFinset_map_fst_steps_plaquette]
      exact card_filter_mem_links_plaquette_le e
  refine ⟨?_, ?_, ?_, fun e ↦ ?_, ?_⟩
  · rintro (p | x)
    · have h1 := hT.mem p
      rwa [toFinset_map_fst_steps_plaquette] at h1
    · exact hR.mem x
  · rintro (p | x)
    exacts [hT.isSelfAdjoint p, hR.isSelfAdjoint x]
  · rintro (p | x)
    exacts [(hT.norm_le p).trans (le_max_left _ _), (hR.norm_le x).trans (le_max_right _ _)]
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Corner L ↦
      e ∈ (plaquette p).links).disjSum (Finset.univ.filter fun x ↦ e ∈ vertexStar x))
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | x
      · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, h1⟩)
    · rw [Finset.card_disjSum]
      exact add_le_add (card_filter_mem_links_plaquette_le e) (card_filter_mem_vertexStar_le e)
  · rintro (p | x) e N ψ
    · exact hT.raises p e N ψ
    · have h1 : cut {k : Link L → κ | casimirHeight C (ev (k e)) ≤ N}
          (cut {k | casimirHeight C (ev (k e)) < N} ψ) =
            cut {k | casimirHeight C (ev (k e)) < N} ψ := by
        rw [cut_cut]
        congr 2
        exact Set.inter_eq_right.2 fun k hk ↦ le_of_lt (show casimirHeight C (ev (k e)) < N from hk)
      have h2 := hR.not_raises x e N (cut {k | casimirHeight C (ev (k e)) < N} ψ)
      rw [h1] at h2
      exact h2

/-- **The pure gauge theory of a compact group, with terms at the vertices, is a planar
Hamiltonian**, with bounds that do not depend on the size `L` of the lattice. `Z` bounds the
partition function `Σ_k e^{-a₀ ev_k}` of a link. -/
theorem isPlanarHamiltonian_vertexTerm (hev : ∀ k, 0 ≤ ev k) {C a₀ a₁ B ρ Z : ℝ} (hC : 0 < C)
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (h : IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D))
    (hZ : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(a₀ * ev k)) ≤ Z) {a : Link L → ℝ}
    (ha : ∀ e, a₀ ≤ a e) (ha' : ∀ e, a e ≤ a₁) {β : Corner L → ℂ} (hβ : ∀ p, ‖β p‖ ≤ B)
    {R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    (hR : IsVertexTerm (fun k ↦ casimirHeight C (ev k)) ρ R) :
    IsPlanarHamiltonian (gaugeBounds (Fintype.card n) hC ha₀ ha₁ hB ρ Z) (linkPos (L := L))
      (hb.gaugeTerm β R) (planarSupport L) (fun k ↦ casimirHeight C (ev k))
      (fun e k ↦ a e * ev k) o where
  toIsLocalInteraction := isLocalInteraction_gaugeTerm hb hC ha₀ ha₁ hB h hβ hR
  card_pos_le := (isPlanarHamiltonian_planarTerm (L := L) one_ne_zero le_rfl 0).card_pos_le
  edist_le := (isPlanarHamiltonian_planarTerm (L := L) one_ne_zero le_rfl 0).edist_le
  energy_nonneg e k := mul_nonneg (ha₀.le.trans (ha e)) (hev k)
  energy_vacuum e := by rw [hb.ev_vacuum, mul_zero]
  growth_le e k := mul_sq_le_of_casimirHeight hC ha₀.le (ha e) (hev k)
  energy_le e k := by
    have h1 : ev k ≤ C * (casimirHeight C (ev k) : ℝ) ^ 2 := (casimirHeight_le_iff hC).1 le_rfl
    have h2 : (0 : ℝ) ≤ casimirHeight C (ev k) := Nat.cast_nonneg _
    have h3 : 0 ≤ a₁ := ha₀.le.trans ha₁
    calc a e * ev k ≤ a₁ * (C * (casimirHeight C (ev k) : ℝ) ^ 2) :=
          mul_le_mul (ha' e) h1 (hev k) h3
      _ ≤ a₁ * (C * (1 + (casimirHeight C (ev k) : ℝ)) ^ 2) := by
          gcongr
          linarith
      _ = _ := (mul_assoc _ _ _).symm
  sum_exp_le e s := by
    refine (Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.2 (neg_le_neg ?_)).trans (hZ s)
    change a₀ * ev k ≤ 1 * (a e * ev k)
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (ha e) (hev k)

/-- **Every bounded term is a sum of few products over the links**, whose number does not depend on
the lattice, if this holds for the terms at the vertices. -/
theorem hasSiteProducts_gaugeTerm {B J : ℝ} {N : ℕ} {β : Corner L → ℂ} (hβ : ∀ p, ‖β p‖ ≤ B)
    {R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
    (hR : ∀ x, HasSiteProducts (vertexStar x) (R x) J N)
    (p : Corner L ⊕ Fin (L + 1) × Fin (L + 1)) :
    HasSiteProducts (planarSupport L p) (hb.gaugeTerm β R p) (max B J)
      (max (2 * Fintype.card n ^ 4) N) := by
  rcases p with p | x
  · have hlen : (plaquette p).steps.length = 4 := by
      rw [Lattice.Path.length_steps, length_plaquette]
    have h1 := hb.hasSiteProducts_magneticOperator (β p) (l := (plaquette p).steps)
      (fun h ↦ by rw [h] at hlen; simp at hlen) (nodup_map_fst_steps_plaquette p)
    rw [hlen, toFinset_map_fst_steps_plaquette] at h1
    exact h1.mono subset_rfl ((hβ p).trans (le_max_left _ _)) (le_max_left _ _)
  · exact (hR x).mono subset_rfl (le_max_right _ _) (le_max_right _ _)

/-- **The hypotheses on a link are met for every eigenbasis** of the electric energy that contains
the constant function. There is `C > 0` such that for all bounds `0 < a₀ ≤ a₁`, `B`, `ρ` of the
couplings there are bounds `D₀`, with the diameter `2` of a term, and the following property: for
every `L`, all `a₀ ≤ a_e ≤ a₁`, `|β_p| ≤ B` and all terms at the vertices of norm at most `ρ`, the
Hamiltonian is a planar Hamiltonian with the bounds `D₀`. -/
theorem exists_isPlanarHamiltonian_vertexTerm [DecidableEq ι] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hT : IsColourBasis T) :
    ∃ C : ℝ, 0 < C ∧
      IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
      ∀ {a₀ a₁ B : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ρ : ℝ, ∃ D₀ : PlanarBounds, D₀.R = 2 ∧
        ∀ {L : ℕ} {a : Link L → ℝ}, (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) →
        ∀ {β : Corner L → ℂ}, (∀ p, ‖β p‖ ≤ B) →
        ∀ {R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ},
          IsVertexTerm (fun k ↦ casimirHeight C (ev k)) ρ R →
          IsPlanarHamiltonian D₀ (linkPos (L := L)) (hb.gaugeTerm β R) (planarSupport L)
            (fun k ↦ casimirHeight C (ev k)) (fun e k ↦ a e * ev k) o := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hev (k : κ) : 0 ≤ ev k := casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq
    (by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq) k
  obtain ⟨C, hC, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have h := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC hb.casimir_eq hCD
  refine ⟨C, hC, h, fun {a₀ a₁ B} ha₀ ha₁ hB ρ ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  exact ⟨gaugeBounds (Fintype.card n) hC ha₀ ha₁ hB ρ Z, rfl, fun ha ha' _ hβ _ hR ↦
    isPlanarHamiltonian_vertexTerm hb hev hC ha₀ ha₁ hB h (hZ hb.haarInner_eq hb.casimir_eq)
      ha ha' hβ hR⟩

omit [IsProbabilityMeasure μ] hb in
/-- **For every compact matrix group the hypotheses on a link are met.** There are an orthonormal
eigenbasis `b` of the electric energy with the state `b o` of energy zero, and `C > 0`, such that
for all bounds `0 < a₀ ≤ a₁`, `B`, `ρ` of the couplings there are bounds `D₀` with the following
property: for every `L`, all `a₀ ≤ a_e ≤ a₁`, `|β_p| ≤ B` and all terms at the vertices of norm at
most `ρ`, the Hamiltonian is a planar Hamiltonian with the bounds `D₀`. The group may have several
components. -/
theorem exists_isPlanarHamiltonian [DecidableEq ι] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ hD hU T b ev o 0) (C : ℝ), 0 < C ∧
      IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
      ∀ {a₀ a₁ B : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ρ : ℝ, ∃ D₀ : PlanarBounds,
        ∀ {L : ℕ} {a : Link L → ℝ}, (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) →
        ∀ {β : Corner L → ℂ}, (∀ p, ‖β p‖ ≤ B) →
        ∀ {R : Fin (L + 1) × Fin (L + 1) → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ},
          IsVertexTerm (fun k ↦ casimirHeight C (ev k)) ρ R →
          IsPlanarHamiltonian D₀ (linkPos (L := L)) (hb.gaugeTerm β R) (planarSupport L)
            (fun k ↦ casimirHeight C (ev k)) (fun e k ↦ a e * ev k) o := by
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis_zero μ hD hU hT
  obtain ⟨C, hC, h, H⟩ := exists_isPlanarHamiltonian_vertexTerm hb hT
  refine ⟨κ, b, ev, o, hb, C, hC, h, fun ha₀ ha₁ hB ρ ↦ ?_⟩
  obtain ⟨D₀, -, H⟩ := H ha₀ ha₁ hB ρ
  exact ⟨D₀, H⟩

end YangMills

end LGT

end
