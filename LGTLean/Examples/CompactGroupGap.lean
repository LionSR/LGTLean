/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupPlanar
import LGTLean.Models.YangMills.VertexGaugeProducts
import LGTLean.States.PEPS.CompactGroupCutoffGap

/-!
# A gap on the gauge-invariant states in the form of the general theory

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` be the Hamiltonian of the pure theory of a
compact matrix group on the `L × L` square lattice. A gap of `H` on the gauge-invariant states is
one of `H + Σ_x R_x` on **all** states, with the penalties

`R_x = λ Σ_{h ∈ s} (1 - (Θ_x(h) + Θ_x(h)†)/2)`

for the violation of Gauss' law at the vertices `x`
(`LGTLean/Models/YangMills/PenaltyOperator.lean`). This file puts the penalty into the form of
`LGTLean/Examples/CompactGroupPlanar.lean`:

* `Σ_x R_x` is the operator `LGT.YangMills.penaltyOperator`
  (`LGT.YangMills.IsLinkBasis.sum_vertexPenaltyL2`);
* `R_x` is a term at the vertex `x` in the sense of `LGT.YangMills.IsVertexTerm` with the bound
  `2 λ |s|` (`LGT.YangMills.IsLinkBasis.isVertexTerm_vertexPenaltyL2`), and a sum of at most
  `3 |s|` products of operators on single links
  (`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexPenaltyL2_vertexStar`), because `Θ_x(h)` is one
  product over the links that begin or end at `x`
  (`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexGaugeL2`);
* `LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_gaugeTerm`: the gap on all states for the
  family `LGT.YangMills.IsLinkBasis.gaugeTerm` of the plaquettes and the penalties.

**Hypotheses.** The gap on the gauge-invariant states is a hypothesis of the last statement. The
other statements hold for every `IsLinkBasis` without further assumptions. No area law is proved
here.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open scoped Matrix InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The penalty at one vertex** `λ Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h⁻¹))/2)` as a bounded operator on
the square-summable functions of the configurations. -/
def vertexPenaltyL2 (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (s : Finset G) (r : ℝ)
    (v : V) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  ∑ h ∈ s, ((r : ℂ) • 1 +
    ((-(r / 2) : ℝ) : ℂ) • (vertexGaugeL2 b Λ v h + vertexGaugeL2 b Λ v h⁻¹))

/-- **The penalty at a vertex is a sum of at most `3 |s|` products** over the links, if the gauge
transformations at the vertex are one product. -/
theorem hasSiteProducts_vertexPenaltyL2 {b : Module.Basis κ ℂ (Space D)} (Λ : Lattice V E)
    (s : Finset G) {r : ℝ} (hr : 0 ≤ r) {v : V} {S : Finset E}
    (hΘ : ∀ g, HasSiteProducts S (vertexGaugeL2 b Λ v g) 1 1) :
    HasSiteProducts S (vertexPenaltyL2 b Λ s r v) r (3 * s.card) := by
  rw [mul_comm]
  refine .sum s fun g _ ↦ ?_
  have h1 : HasSiteProducts S ((r : ℂ) • (1 : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)) r 1 :=
    (HasSiteProducts.one.smul (r : ℂ)).mono subset_rfl
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr, mul_one]) le_rfl
  have h2 := ((hΘ g).add (hΘ g⁻¹)).smul ((-(r / 2) : ℝ) : ℂ)
  refine h1.add (h2.mono subset_rfl ?_ le_rfl)
  rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), mul_one]
  linarith

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)

include hb

/-- **The sum of the penalties at the vertices is the penalty.** -/
theorem IsLinkBasis.sum_vertexPenaltyL2 (s : Finset G) (r : ℝ) :
    ∑ v, vertexPenaltyL2 b Λ s r v = penaltyOperator b Λ s r := by
  refine ContinuousLinearMap.ext fun ψ ↦ (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun ψ ↦ (∑ v, vertexPenaltyL2 b Λ s r v) ψ = penaltyOperator b Λ s r ψ) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [hb.penaltyOperator_toL2]
  have h1 (v : V) (g : G) : vertexGaugeL2 b Λ v g (toL2 (configBasis b V E) x) =
      toL2 (configBasis b V E) (vertexGauge D Λ v g x) :=
    extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v g) x
  simp only [vertexPenaltyL2, vertexPenalty, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, one_apply_eq_self, h1, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.add_apply, Finset.smul_sum, map_sum,
    map_smul, map_sub, map_add]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  push_cast
  module

/-- The gauge transformations at a vertex are contractions of `ℓ²`. -/
theorem IsLinkBasis.norm_vertexGaugeL2_le (v : V) (g : G) : ‖vertexGaugeL2 b Λ v g‖ ≤ 1 :=
  norm_extendL2_le zero_le_one (hb.isL2Bounded_vertexGauge Λ v g)

theorem IsLinkBasis.norm_vertexPenaltyL2_le (s : Finset G) {r : ℝ} (hr : 0 ≤ r) (v : V) :
    ‖vertexPenaltyL2 b Λ s r v‖ ≤ 2 * r * s.card := by
  refine (norm_sum_le_of_le (f := fun h ↦ (r : ℂ) • (1 : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) +
    ((-(r / 2) : ℝ) : ℂ) • (vertexGaugeL2 b Λ v h + vertexGaugeL2 b Λ v h⁻¹)) (n := fun _ ↦ 2 * r)
      s fun h _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr, norm_neg,
    Real.norm_of_nonneg (div_nonneg hr zero_le_two)]
  have h1 : ‖(1 : ConfigL2 E κ →L[ℂ] ConfigL2 E κ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖vertexGaugeL2 b Λ v h + vertexGaugeL2 b Λ v h⁻¹‖ ≤ 1 + 1 :=
    (norm_add_le _ _).trans
      (add_le_add (hb.norm_vertexGaugeL2_le Λ v h) (hb.norm_vertexGaugeL2_le Λ v h⁻¹))
  nlinarith

theorem IsLinkBasis.isSelfAdjoint_vertexPenaltyL2 (s : Finset G) (r : ℝ) (v : V) :
    IsSelfAdjoint (vertexPenaltyL2 b Λ s r v) := by
  have h1 (g : G) : star (vertexGaugeL2 b Λ v g) = vertexGaugeL2 b Λ v g⁻¹ :=
    adjoint_extendL2 zero_le_one (hb.isL2Bounded_vertexGauge Λ v g)
      ((isAdjoint_configBasis_iff b).2 (isAdjoint_vertexGauge Λ v μ hD hU hb.haarInner_eq g))
  refine isSelfAdjoint_sum _ fun g _ ↦ ?_
  rw [IsSelfAdjoint, star_add, star_smul, star_smul, star_add, h1, h1, inv_inv, star_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    add_comm (vertexGaugeL2 b Λ v g⁻¹)]

/-- The penalty at a vertex commutes with every cutoff of the electric energies of the links. -/
theorem IsLinkBasis.cut_vertexPenaltyL2 [DecidableEq ι]
    (hT : IsColourBasis T) (s : Finset G) (r : ℝ) (v : V) {B : Set (E → κ)}
    (hB : ∀ k k' : E → κ, (∀ e, ev (k e) = ev (k' e)) → (k ∈ B ↔ k' ∈ B)) (ψ : ConfigL2 E κ) :
    cut B (vertexPenaltyL2 b Λ s r v ψ) = vertexPenaltyL2 b Λ s r v (cut B ψ) := by
  have h1 (g : G) : cut B (vertexGaugeL2 b Λ v g ψ) = vertexGaugeL2 b Λ v g (cut B ψ) :=
    cut_extendL2 (hb.isL2Bounded_vertexGauge Λ v g)
      (fun k k' h ↦ hB k k' (hb.ev_eq_of_repr_vertexGauge_ne_zero Λ hT v g h)) ψ
  simp only [vertexPenaltyL2, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    one_apply_eq_self, map_sum, map_add, map_smul, h1]

section Square

variable {L : ℕ}

omit [μ.IsOpenPosMeasure] in
/-- **The penalty at a vertex of the square lattice is a sum of at most `3 |s|` products** over the
links at the vertex. -/
theorem IsLinkBasis.hasSiteProducts_vertexPenaltyL2_vertexStar (s : Finset G) {r : ℝ} (hr : 0 ≤ r)
    (x : Fin (L + 1) × Fin (L + 1)) :
    HasSiteProducts (vertexStar x) (vertexPenaltyL2 b (squareLinks L) s r x) r (3 * s.card) :=
  hasSiteProducts_vertexPenaltyL2 _ s hr fun g ↦
    hb.hasSiteProducts_vertexGaugeL2 _ x g fun _ he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩

omit [μ.IsOpenPosMeasure] in
/-- **Every bounded term of the Hamiltonian with the penalties is a sum of few products** over the
links, whose number depends on the dimension of the representation and on `|s|` only. -/
theorem IsLinkBasis.hasSiteProducts_gaugeTerm_vertexPenaltyL2 (s : Finset G) {r B : ℝ}
    (hr : 0 ≤ r) {β : Corner L → ℂ} (hβ : ∀ p, ‖β p‖ ≤ B)
    (p : Corner L ⊕ Fin (L + 1) × Fin (L + 1)) :
    HasSiteProducts (planarSupport L p)
      (hb.gaugeTerm β (vertexPenaltyL2 b (squareLinks L) s r) p) (max B r)
      (max (2 * Fintype.card n ^ 4) (3 * s.card)) :=
  hasSiteProducts_gaugeTerm hb hβ (hb.hasSiteProducts_vertexPenaltyL2_vertexStar s hr) p

/-- **The penalties are terms at the vertices** in the sense of `LGT.YangMills.IsVertexTerm`. -/
theorem IsLinkBasis.isVertexTerm_vertexPenaltyL2 [DecidableEq ι] (hT : IsColourBasis T) (C : ℝ)
    (s : Finset G) {r : ℝ} (hr : 0 ≤ r) :
    IsVertexTerm (fun k ↦ casimirHeight C (ev k)) (2 * r * s.card)
      (vertexPenaltyL2 b (squareLinks L) s r) where
  mem x := (hb.hasSiteProducts_vertexPenaltyL2_vertexStar s hr x).mem_region
  isSelfAdjoint x := hb.isSelfAdjoint_vertexPenaltyL2 _ s r x
  norm_le x := hb.norm_vertexPenaltyL2_le _ s hr x
  not_raises x e N ψ := by
    rw [hb.cut_vertexPenaltyL2 _ hT s r x
        (fun k k' hk ↦ by simp only [Set.mem_ofPred_eq, hk e]),
      cut_cut, show {k : Link L → κ | N < casimirHeight C (ev (k e))} ∩
        {k | casimirHeight C (ev (k e)) ≤ N} = ∅ from
          Set.eq_empty_of_forall_notMem fun k hk ↦
            absurd (show N < casimirHeight C (ev (k e)) from hk.1)
            (not_lt.2 (show casimirHeight C (ev (k e)) ≤ N from hk.2))]
    have h0 : cut (∅ : Set (Link L → κ)) ψ = 0 :=
      lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) ψ)
    rw [h0, map_zero]

/-- **A gap on the gauge-invariant states is a gap on all states** of the Hamiltonian with the
penalties, in the form of the general theory: for the family of the plaquettes and the penalties at
the vertices. The set `s` depends on the group, on `a₀` and on `Δ` only. -/
theorem IsLinkBasis.exists_isGappedGroundState_gaugeTerm [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {a₀ : ℝ} (ha₀ : 0 < a₀) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ s : Finset G, ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ}
      {E₀ : ℝ}, (∀ e, a₀ ≤ a e) → ‖Ω‖ = 1 →
      (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system (squareLinks L) (noMatter _ D)).physical,
        E₀ * ‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 +
          Δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) →
      FluxTail.IsGappedGroundState (fun k : Link L → κ ↦ ∑ e, a e * ev (k e))
        (∑ p, hb.gaugeTerm β (vertexPenaltyL2 b (squareLinks L) s (32 * Δ)) p) Ω E₀ Δ := by
  obtain ⟨s, hs⟩ := hb.exists_finset_isGappedGroundState hT hTh 4 ha₀ hΔ
  refine ⟨s, fun {L a β Ω E₀} ha hΩ1 hΩg hΩe hgap ↦ ?_⟩
  have h1 := (hs (squareLinks L) ha linkDegree_squareLinks_le β (plaquettes L) le_rfl hΩ1 hΩg hΩe
    hgap).2
  rw [Fintype.sum_sum_type]
  change FluxTail.IsGappedGroundState _ (∑ p, hb.magneticOperator (β p) (plaquette p).steps +
    ∑ x, vertexPenaltyL2 b (squareLinks L) s (32 * Δ) x) Ω E₀ Δ
  rw [hb.sum_vertexPenaltyL2]
  exact h1

end Square

end YangMills

end LGT

end
