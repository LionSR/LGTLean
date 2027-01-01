/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupClustering
import LGTLean.Gauge.Lattices.RectangularTorusLoops
import LGTLean.Gauge.Lattices.TorusFolding
import LGTLean.Models.YangMills.CenterGroundState
import LGTLean.Models.YangMills.PlaquetteVariance

/-!
# Winding Wilson loops on a torus with a gap

Let `H = ∑_e a_e E_e² + ∑_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of a compact matrix
group without matter on the `M × N` torus, without a cutoff, `a_e ≥ a₀ > 0`, `|β_p| ≤ β₀`, and let
the group have a central element `z` that is represented by a number `ω ≠ 1`, such as `e^{2πi/n}`
in `SU(n)`. Let `W(y)` be the trace of the product of the link variables along the row `y`, once
around the torus. If `Ω` is a normalized gauge-invariant ground state with a gap `Δ` on the
gauge-invariant states, then

* `⟨Ω, W(y) Ω⟩ = 0`;
* `|⟨W(y) Ω, W(y') Ω⟩| ≤ C (M + 1) e^{-κ₀ r}`, `r` the distance of the rows on the circle of
  length `N`,

with `C` and `κ₀ > 0` that depend on the group and on `Δ`, `a₀`, `β₀` only
(`LGT.YangMills.IsLinkBasis.exists_windingLoop_correlation_le`).

**The gap is a hypothesis, and it is a strong one on a torus**: it contains the uniqueness of the
ground state among all sectors of the centre symmetry. In a deconfined theory the energies of these
sectors differ by a quantity that is expected to be exponentially small in the size, and there is no
gap that is uniform in `M`. The bound is linear in the length of the loops and exponential in their
distance; it is not an area law `e^{-σ M r}`. It excludes a lower bound `e^{-c M}` that is uniform
in the distance, for `N` larger than a multiple of `M`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.TorusFolding
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

variable {M N : ℕ}

/-! ### The geometry -/

/-- **The closed path along the row `y`**, once around the torus, from the column `0`. -/
def windingLoop (M : ℕ) {N : ℕ} (y : ZMod N) :
    (rectangularTorus M N).Path ((0 : ZMod M), y) ((0 : ZMod M), y) :=
  (rightPath M ((0 : ZMod M), y)).cast rfl (by simp)

theorem steps_windingLoop (y : ZMod N) : (windingLoop M y).steps =
    (List.range M).map fun i : ℕ ↦ ((((i : ZMod M), y), false), false) := by
  rw [windingLoop, Lattice.Path.steps_cast, steps_rightPath]
  simp only [zero_add]

/-- The horizontal links of a row. -/
def rowLinks [NeZero M] (y : ZMod N) : Finset ((ZMod M × ZMod N) × Bool) :=
  Finset.univ.image fun x : ZMod M ↦ ((x, y), false)

theorem card_rowLinks_le [NeZero M] (y : ZMod N) : (rowLinks (M := M) y).card ≤ M :=
  Finset.card_image_le.trans_eq (by rw [Finset.card_univ, ZMod.card])

theorem mem_rowLinks_of_mem_steps [NeZero M] {y : ZMod N}
    {t : ((ZMod M × ZMod N) × Bool) × Bool} (ht : t ∈ (windingLoop M y).steps) :
    t.1 ∈ rowLinks y := by
  rw [steps_windingLoop] at ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The distance of the row of a link from the row `y`, on the circle of length `N`. -/
def rowDist (y : ZMod N) (e : (ZMod M × ZMod N) × Bool) : ℕ := fold N 0 (e.1.2 - y)

/-- The plaquettes have four steps. -/
theorem steps_rectangularPlaquette (v : ZMod M × ZMod N) : (rectangularPlaquette v).steps =
    [((v, false), false), (((v.1 + 1, v.2), true), false), (((v.1, v.2 + 1), false), true),
      ((v, true), true)] := rfl

theorem linkDegree_rectangularTorus_le [NeZero M] [NeZero N] (v : ZMod M × ZMod N) :
    (rectangularTorus M N).linkDegree Finset.univ v ≤ 4 := by
  classical
  have h1 : (Finset.univ.filter fun e : (ZMod M × ZMod N) × Bool ↦ e.1 = v) ⊆
      {(v, false), (v, true)} := fun e he ↦ by
    obtain ⟨w, r⟩ := e
    obtain rfl : w = v := (Finset.mem_filter.1 he).2
    cases r <;> simp
  have h2 : (Finset.univ.filter fun e : (ZMod M × ZMod N) × Bool ↦
      (rectangularTorus M N).dst e = v) ⊆ {rectLeft v, rectDown v} := fun e he ↦ by
    obtain rfl := (Finset.mem_filter.1 he).2
    obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> simp
  have h3 := (Finset.card_le_card h1).trans Finset.card_le_two
  have h4 := (Finset.card_le_card h2).trans Finset.card_le_two
  exact Nat.add_le_add h3 h4

/-- At most two plaquettes contain a link. -/
theorem card_rectangularPlaquette_le [NeZero M] [NeZero N] (e : (ZMod M × ZMod N) × Bool) :
    (Finset.univ.filter fun v : ZMod M × ZMod N ↦
      e ∈ (rectangularPlaquette v).steps.map Prod.fst).card ≤ 2 := by
  classical
  obtain ⟨⟨a, b⟩, r⟩ := e
  refine (Finset.card_le_card (t := {(a, b), if r then (a - 1, b) else (a, b - 1)})
    fun v hv ↦ ?_).trans Finset.card_le_two
  have h1 := (Finset.mem_filter.1 hv).2
  obtain ⟨c, d⟩ := v
  rw [steps_rectangularPlaquette] at h1
  cases r <;> simp [Prod.ext_iff, eq_sub_iff_add_eq] at h1 ⊢ <;> tauto

/-- The distance of the rows changes by at most one between links of one plaquette or at one
vertex. -/
theorem rowDist_le_add_one [NeZero M] [NeZero N] (y : ZMod N)
    (t : ZMod M × ZMod N ⊕ ZMod M × ZMod N)
    {e e' : (ZMod M × ZMod N) × Bool}
    (he : e ∈ YangMills.termLinks (rectangularTorus M N)
      (fun v ↦ ⟨v, rectangularPlaquette v⟩) t)
    (he' : e' ∈ YangMills.termLinks (rectangularTorus M N)
      (fun v ↦ ⟨v, rectangularPlaquette v⟩) t) :
    rowDist y e ≤ rowDist y e' + 1 := by
  -- the rows of the links are two neighbouring rows
  obtain ⟨c, hc⟩ : ∃ c : ZMod N, ∀ e ∈ YangMills.termLinks (rectangularTorus M N)
      (fun v ↦ ⟨v, rectangularPlaquette v⟩) t, e.1.2 = c ∨ e.1.2 = c + 1 := by
    rcases t with v | v
    · refine ⟨v.2, fun e he ↦ ?_⟩
      have h1 : e ∈ (rectangularPlaquette v).steps.map Prod.fst := List.mem_toFinset.1 he
      rw [steps_rectangularPlaquette] at h1
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨v.2 - 1, fun e he ↦ ?_⟩
      have h1 := (rectLinks_iff v e).2 (YangMills.mem_linksAt.1 he)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl <;> simp [rectLeft, rectDown]
  have h1 := fold_add_one_le (r := 0) zero_le_one (c - y)
  have h2 := fold_le_add_one (r := 0) zero_le_one (c - y)
  have h3 : c + 1 - y = c - y + 1 := by ring
  rw [rowDist, rowDist]
  rcases hc e he with h4 | h4 <;> rcases hc e' he' with h5 | h5 <;> rw [h4, h5] <;>
    try rw [h3]
  all_goals omega

namespace YangMills

open RepFunctions

/-- The translations of the links from the column `0` to the column `1`. -/
def columnField {A : Type*} [One A] (z : A) (e : (ZMod M × ZMod N) × Bool) : A :=
  if e.2 = false ∧ e.1.1 = 0 then z else 1

/-- The translations do not change the plaquettes. -/
theorem linePhase_columnField_plaquette (ω : ℂˣ) (v : ZMod M × ZMod N) :
    linePhase (columnField ω) (rectangularPlaquette v).steps = 1 := by
  rw [steps_rectangularPlaquette]
  simp only [linePhase, stepPhase, columnField, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil]
  split_ifs <;> simp_all

/-- A winding loop changes by the inverse of the number that represents the central element. -/
theorem linePhase_columnField_windingLoop [NeZero M] (ω : ℂˣ) (y : ZMod N) :
    linePhase (columnField ω) (windingLoop M y).steps = ω⁻¹ := by
  rw [linePhase, steps_windingLoop, List.map_map]
  change ∏ i ∈ Finset.range M, stepPhase (columnField ω) ((((i : ZMod M), y), false), false) = _
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_range.2 (NeZero.pos M)) fun i hi h0 ↦ ?_]
  · simp [stepPhase, columnField]
  · have h1 : (i : ZMod M) ≠ 0 := fun h ↦ h0 <|
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff i M).1 h) (Finset.mem_range.1 hi)
    simp [stepPhase, columnField, h1]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **Winding Wilson loops decay on a torus with a gap**, for every compact matrix group with a
central element `z` that is represented by a number `ω ≠ 1`, without a cutoff. For all `a₀ > 0`,
`β₀` and `Δ > 0` there are `C` and `κ₀ > 0` such that, for the `M × N` torus of any size,
`a_e ≥ a₀` and `|β_p| ≤ β₀`: let `Ω` be a normalized gauge-invariant vector with `H Ω = E₀ Ω` and
**(hypothesis)** the gap `Δ` on the gauge-invariant states. Then the loops `W(y)` around the torus
along the rows satisfy `⟨Ω, W(y) Ω⟩ = 0`, and `|⟨W(y) Ω, W(y') Ω⟩| ≤ C (M + 1) e^{-κ₀ r}` with the
distance `r` of the rows `y ≠ y'` on the circle of length `N`. -/
theorem IsLinkBasis.exists_windingLoop_correlation_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {z : G} (hz : z ∈ Subgroup.center G)
    {ω : ℂˣ} (hω : D z = (ω : ℂ) • 1) (hω1 : ω ≠ 1) {a₀ β₀ Δ : ℝ} (ha₀ : 0 < a₀) (hβ₀ : 0 ≤ β₀)
    (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N]
      {a : (ZMod M × ZMod N) × Bool → ℝ} {β : ZMod M × ZMod N → ℂ}
      {Ω : ConfigL2 ((ZMod M × ZMod N) × Bool) κ} {E₀ : ℝ}, (∀ e, a₀ ≤ a e) → (∀ p, ‖β p‖ ≤ β₀) →
      ‖Ω‖ = 1 → (∀ v g, vertexGaugeL2 b (rectangularTorus M N) v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (rectangularPlaquette p).steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system (rectangularTorus M N) (noMatter _ D)).physical,
        E₀ * ‖toL2 (configBasis b _ ((ZMod M × ZMod N) × Bool)) y‖ ^ 2 +
          Δ * (‖toL2 (configBasis b _ ((ZMod M × ZMod N) × Bool)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ ((ZMod M × ZMod N) × Bool)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (rectangularPlaquette p).steps)
              (toL2 (configBasis b _ ((ZMod M × ZMod N) × Bool)) y)) →
      (∀ y : ZMod N, ⟪Ω, hb.loopOperator (windingLoop M y).steps Ω⟫_ℂ = 0) ∧
      ∀ y y' : ZMod N, y ≠ y' →
        ‖⟪hb.loopOperator (windingLoop M y).steps Ω,
          hb.loopOperator (windingLoop M y').steps Ω⟫_ℂ‖ ≤
            C * (M + 1) * Real.exp (-κ₀ * fold N 0 (y' - y)) := by
  obtain ⟨s, hs⟩ := hb.exists_finset_isGappedGroundState hT hTh 4 ha₀ hΔ.le
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering hT hTh 4 4 2 ha₀ hβ₀ hΔ
  refine ⟨C * (Fintype.card n + 1) ^ 2, κ₀, by positivity, hκ₀, ?_⟩
  intro M N _ _ a β Ω E₀ ha hβ hΩ1 hΩg hΩe hgap
  have h1 := (hs (rectangularTorus M N) ha linkDegree_rectangularTorus_le β
    (fun v ↦ ⟨v, rectangularPlaquette v⟩) le_rfl hΩ1 hΩg hΩe hgap).2
  have h2 (y : ZMod N) : ⟪Ω, hb.loopOperator (windingLoop M y).steps Ω⟫_ℂ = 0 := by
    refine hb.inner_loopOperator_eq_zero (γ := columnField z) (θ := columnField ω) hT (fun e ↦ ?_)
      (fun e ↦ ?_) (plaq := fun v ↦ ⟨v, rectangularPlaquette v⟩)
      (fun v ↦ linePhase_columnField_plaquette ω v) hΔ h1 ?_
    · rw [columnField]
      split_ifs
      exacts [hz, one_mem _]
    · rw [columnField, columnField]
      split_ifs
      · exact hω
      · rw [map_one, Units.val_one, one_smul]
    · rw [linePhase_columnField_windingLoop]
      exact fun h ↦ hω1 (inv_eq_one.1 h)
  refine ⟨h2, fun y y' hyy ↦ ?_⟩
  have hmem (y : ZMod N) : hb.loopOperator (windingLoop M y).steps ∈
      (configNet ((ZMod M × ZMod N) × Bool) κ).region (rowLinks y) :=
    hb.loopOperator_mem fun t ht ↦ mem_rowLinks_of_mem_steps ht
  have hr : 1 ≤ fold N 0 (y' - y) := by
    have h3 : (y' - y).val ≠ 0 := fun h ↦ hyy (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)).symm
    have h4 := (y' - y).val_lt
    rw [fold]
    omega
  have h3 := H (rectangularTorus M N) (fun v ↦ ⟨v, rectangularPlaquette v⟩) ha hβ
    linkDegree_rectangularTorus_le (fun v ↦ by rw [steps_rectangularPlaquette]; rfl)
    card_rectangularPlaquette_le hΩ1 hΩg hΩe hgap (d := rowDist y)
    (fun t e he e' he' ↦ rowDist_le_add_one y t he he') (Y := rowLinks y) (Z := rowLinks y')
    (fun e he ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
      simp [rowDist, fold]) hr
    (fun e he ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 he
      exact le_rfl)
    (star_mem_configNet_region (hmem y)) (hmem y')
  rw [h2 y', mul_zero, sub_zero] at h3
  have h4 : ⟪hb.loopOperator (windingLoop M y).steps Ω,
      hb.loopOperator (windingLoop M y').steps Ω⟫_ℂ =
        ⟪Ω, (star (hb.loopOperator (windingLoop M y).steps) *
          hb.loopOperator (windingLoop M y').steps) Ω⟫_ℂ := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [h4]
  refine h3.trans ?_
  have h5 (l : List (((ZMod M × ZMod N) × Bool) × Bool)) :
      ‖hb.loopOperator l‖ ≤ Fintype.card n + 1 :=
    (hb.norm_loopOperator_le l).trans (by linarith)
  have h6 : ((rowLinks (M := M) y').card : ℝ) ≤ M := by exact_mod_cast card_rowLinks_le y'
  rw [norm_star]
  calc _ ≤ C * (M + 1) * (Fintype.card n + 1) * (Fintype.card n + 1) *
        Real.exp (-κ₀ * fold N 0 (y' - y)) := by
        gcongr
        exacts [h5 _, h5 _]
    _ = _ := by ring

end YangMills

end LGT
