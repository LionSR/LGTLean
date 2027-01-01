/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.PatchStationarity
import QICLean.ManyBody.Entropy.Filter.Regularized.ListCoordinates
import QICLean.ManyBody.Entropy.Filter.Regularized.MinimizerStationarity
import QICLean.ManyBody.Entropy.Filter.Regularized.Minimum

/-!
# Cylinders from invariant patch filters

QICLean's regularized patch objective is the norm of the product of the filters
`(x_j + b)^(-a_j/2)` on nested regions applied to a vector `Ω`, as a function of density matrices
`x_j` (`ManyBody.regularizedPatchObjective`). A bound of its minimum over all density matrices gives
an approximation of `Ω` by a sum of cylinders of small dimension. Here the same is proved **with the
minimum over the invariant density matrices** of an on-site symmetry
(`ManyBody.OnsiteSymmetry.invariantPatchDomain`), for an invariant `Ω`. All outputs of the filters
are then invariant, so a gap on the invariant vectors is sufficient to control them.

* `ManyBody.OnsiteSymmetry.exists_isMinOn_invariantPatchDomain`: the minimum is attained.
* `ManyBody.OnsiteSymmetry.exists_clipped_filter_of_isMinOn_invariant`: the filters of a minimizer
  commute with the states of its output, with clipped spectra.
* `ManyBody.OnsiteSymmetry.exists_cylinders_of_invariant_marginal_closeness`: if the entropies of
  `Ω` on the regions are at most `C (1 + u)` and the states of the outputs of the minimizers are
  close to those of `Ω`, then `Ω` is close to a sum of cylinders.

*Proof.* The proofs of QICLean and TNLean use the minimum through the stationarity of a minimizer,
which holds for the invariant minimizers in the same form
(`ManyBody.OnsiteSymmetry.invariantPatch_stationarity`).

The statements mention no gauge theory and belong in QICLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Proposition 4.1, as formalized in QICLean and TNLean, for the theorem without a symmetry. The
  manuscript was not consulted for this file.
-/

open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal

noncomputable section

namespace ManyBody

namespace OnsiteSymmetry

variable {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ} {m : ℕ}
  (G : OnsiteSymmetry fun v ↦ Fin (n v)) (regions : Fin m → Finset V)

/-- The families of invariant density matrices. -/
def invariantPatchDomain :
    Set (∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ) :=
  {x | x ∈ regularizedPatchDomain (Out := fun v ↦ Fin (n v)) regions ∧
    ∀ j, G.IsInvariant (regions j) (x j)}

/-- The minimum of the objective over the invariant density matrices. -/
def invariantPatchMinimum (a : Fin m → ℝ) (b : ℝ) (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) : ℝ :=
  sInf (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω ''
    G.invariantPatchDomain regions)

variable {G regions}

theorem exists_isMinOn_invariantPatchDomain (a : Fin m → ℝ) {b : ℝ} (hb : 0 < b)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) (hΩ : ‖Ω‖ = 1) :
    ∃ x ∈ G.invariantPatchDomain regions,
      IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
        (G.invariantPatchDomain regions) x := by
  have hclosed : IsClosed {x : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ | ∀ j, G.IsInvariant (regions j) (x j)} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun j ↦ ?_
    have h1 : IsClosed {K | G.IsInvariant (regions j) K} := IsInvariant.isClosed
    have h2 : Continuous fun x : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
        (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ ↦ x j := continuous_apply j
    exact h1.preimage h2
  refine ((isCompact_regularizedPatchDomain (Out := fun v ↦ Fin (n v))
    regions).inter_right hclosed).exists_isMinOn ?_
      ((continuousOn_regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a hb Ω).mono
        inter_subset_left)
  have hΩ0 : Ω ≠ 0 := norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)
  obtain ⟨σ₀, -⟩ := Function.ne_iff.mp (show (Ω : _ → ℂ) ≠ 0 from fun h ↦ hΩ0 (by
    simpa using congrArg (WithLp.toLp 2) h))
  refine ⟨fun j ↦ ((Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (regions j)) : ℝ)⁻¹) • 1,
    fun j ↦ ⟨PosSemidef.one.smul (by positivity), ?_⟩, fun j ↦ ?_⟩
  · have h1 : (Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (regions j)) : ℂ) ≠ 0 := by
      have : Nonempty (RegionConfig (fun v ↦ Fin (n v)) (regions j)) := ⟨fun v ↦ σ₀ v⟩
      exact_mod_cast Fintype.card_ne_zero
    rw [trace_smul, trace_one, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ h1
  · have h1 := (IsInvariant.one (G := G) (D := regions j)).smul
      (((Fintype.card (RegionConfig (fun v ↦ Fin (n v)) (regions j)) : ℝ)⁻¹ : ℝ) : ℂ)
    rwa [Complex.coe_smul] at h1

theorem objective_eq_invariantPatchMinimum {a : Fin m → ℝ} {b : ℝ}
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    {x : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ} (hx : x ∈ G.invariantPatchDomain regions)
    (hmin : IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (G.invariantPatchDomain regions) x) :
    regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω x =
      G.invariantPatchMinimum regions a b Ω := by
  symm
  refine IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

theorem isLeast_log_objective {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {b : ℝ} (hb : 0 < b)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1) :
    IsLeast ((fun x ↦ Real.log (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b
      Ω x)) '' G.invariantPatchDomain regions)
        (Real.log (G.invariantPatchMinimum regions a b Ω)) := by
  obtain ⟨x, hx, hmin⟩ :=
    exists_isMinOn_invariantPatchDomain (G := G) (regions := regions) a hb Ω hΩ
  rw [← objective_eq_invariantPatchMinimum hx hmin]
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Real.log_le_log
    (regularizedPatchObjective_pos (Out := fun v ↦ Fin (n v)) regions a ha hb Ω hΩ hx.1) (hmin hy)

/-! ### Stationarity in the coordinates of the regions -/

/-- **Stationarity of a minimizer among the invariant density matrices**: `x_j` commutes with the
state `ρ_j` of the normalized output, and `Re tr(ρ_j (x_j + b)⁻¹ y) ≤ Re tr(ρ_j (x_j + b)⁻¹ x_j)`
for every density matrix `y`. -/
theorem stationarity_of_isMinOn_invariant (hnested : Monotone regions) {a : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω)
    {x : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ} (hx : x ∈ G.invariantPatchDomain regions)
    (hmin : IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (G.invariantPatchDomain regions) x) (j : Fin m) :
    Commute (x j) (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
        regions a b Ω x (regions j)) ∧
      ∀ y : Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
          (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ, y.PosSemidef → y.trace = 1 →
        (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
          regions a b Ω x (regions j) * (x j + b • 1) ^ (-1 : ℝ) * y).trace.re ≤
        (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
          regions a b Ω x (regions j) * (x j + b • 1) ^ (-1 : ℝ) * x j).trace.re := by
  let f : Fin m → Entropy.PatchFactor n := fun j ↦ ⟨regions j, a j, x j⟩
  let l := regularizedPatchFactorList regions a x
  have hindex {g : Entropy.PatchFactor n} (hg : g ∈ l) : ∃ j, f j = g :=
    List.mem_ofFn.mp (List.mem_reverse.mp hg)
  have hmem (j : Fin m) : f j ∈ l := List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hexp : ∀ g ∈ l, 0 < g.exponent := by
    intro g hg
    obtain ⟨j, rfl⟩ := hindex hg
    exact ha j
  have hden : ∀ g ∈ l,
      (g.density.PosSemidef ∧ g.density.trace = 1) ∧ G.IsInvariant g.region g.density := by
    intro g hg
    obtain ⟨j, rfl⟩ := hindex hg
    exact ⟨hx.1 j, hx.2 j⟩
  have hnest : l.Pairwise (fun g g' ↦ g'.region ⊆ g.region) := by
    change ((List.ofFn f).reverse).Pairwise _
    exact List.pairwise_reverse.mpr (List.pairwise_ofFn.mpr fun i j hij ↦ hnested hij.le)
  have hminList : G.IsInvariantPatchMinimizer b l Ω := by
    intro l' hregions hexponents hfeasible
    obtain ⟨⟨r, g⟩, hg⟩ := List.equivSigmaTuple.symm.surjective l'.reverse
    change List.ofFn g = l'.reverse at hg
    have hl : (List.ofFn g).reverse = l' := by
      simpa only [List.reverse_reverse] using congrArg List.reverse hg
    subst l'
    have hr : r = m := by
      simpa only [l, regularizedPatchFactorList, List.length_map, List.length_reverse,
        List.length_ofFn] using congrArg List.length hregions
    subst r
    have hR : (fun j ↦ (g j).region) = regions := List.ofFn_injective <| by
      simpa only [l, regularizedPatchFactorList, List.map_reverse, List.reverse_reverse,
        List.map_ofFn, Function.comp_def] using congrArg List.reverse hregions
    have ha' : (fun j ↦ (g j).exponent) = a := List.ofFn_injective <| by
      simpa only [l, regularizedPatchFactorList, List.map_reverse, List.reverse_reverse,
        List.map_ofFn, Function.comp_def] using congrArg List.reverse hexponents
    subst regions
    subst a
    have hf : regularizedPatchFactorList (fun j ↦ (g j).region)
        (fun j ↦ (g j).exponent) (fun j ↦ (g j).density) = (List.ofFn g).reverse := rfl
    rw [← hf, ← regularizedPatchObjective_eq_norm_patchOutput,
      ← regularizedPatchObjective_eq_norm_patchOutput]
    have h1 : ∀ j, (((g j).density.PosSemidef ∧ (g j).density.trace = 1) ∧
        G.IsInvariant (g j).region (g j).density) := fun j ↦
      hfeasible _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
    exact hmin ⟨fun j ↦ (h1 j).1, fun j ↦ (h1 j).2⟩
  have h := invariantPatch_stationarity hb hΩ hexp hden hnest hminList (f j) (hmem j)
  simpa only [f, normalizedRegularizedPatchMarginal_eq_regionState_patchState] using h

/-- **The filters of a minimizer among the invariant density matrices.** Each filter commutes with
the state of the normalized output on its region, and in a common eigenbasis its eigenvalues satisfy
the logarithmic bound with the coefficient `a_j / 2` on the support of the state. -/
theorem exists_clipped_filter_of_isMinOn_invariant (hnested : Monotone regions) {a : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) {b : ℝ} (hb : 0 < b) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) (hΩ1 : ‖Ω‖ = 1)
    {x : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
      (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ} (hx : x ∈ G.invariantPatchDomain regions)
    (hmin : IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a b Ω)
      (G.invariantPatchDomain regions) x) :
    let K : ∀ j : Fin m, Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
        (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ := fun j ↦ (x j + b • 1) ^ (-(a j) / 2)
    let φ : EuclideanSpace ℂ (∀ v, Fin (n v)) :=
      normalizedRegularizedPatchOutput (Out := fun v ↦ Fin (n v)) regions a b Ω x
    ∀ j : Fin m, K j * regionState φ (regions j) = regionState φ (regions j) * K j ∧
      ∃ (W : Matrix (RegionConfig (fun v ↦ Fin (n v)) (regions j))
          (RegionConfig (fun v ↦ Fin (n v)) (regions j)) ℂ)
        (l p : RegionConfig (fun v ↦ Fin (n v)) (regions j) → ℝ),
        Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧ K j = W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
        regionState φ (regions j) = W * diagonal (fun i ↦ (p i : ℂ)) * Wᴴ ∧
        ∀ i k, 0 < p i → 0 < p k →
          |Real.log (l i) - Real.log (l k)| ≤ a j / 2 * |Real.log (p i) - Real.log (p k)| := by
  intro K φ j
  obtain ⟨hcomm, hvar⟩ := stationarity_of_isMinOn_invariant hnested ha hb hΩ hx hmin j
  obtain ⟨U, s, p, lam, hU, _, hxdiag, hρdiag, hlam, _, hclip⟩ :=
    Matrix.PosSemidef.exists_unitary_diagonal_clipped_of_forall_density (x := x j) (hx.1 j).1
      (normalizedRegularizedPatchMarginal_posSemidef (Out := fun v ↦ Fin (n v))
        regions a b Ω x (regions j)) (hx.1 j).2
      (trace_normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
        regions a (fun k ↦ (ha k).le) hb Ω hΩ1 hx.1 (regions j)) hcomm hb
      fun y hy hyt _ ↦ hvar y hy hyt
  simpa only [K, φ, normalizedRegularizedPatchOutput_eq_patchState,
    normalizedRegularizedPatchMarginal_eq_regionState_patchState] using
    Matrix.exists_clipped_rpow_add_smul_one_of_diagonal_max hU hxdiag hρdiag hb hlam (ha j).le hclip

/-! ### The growth of the minimum -/

/-- The regulator at a minimizer, from a bound of the entropy of `σ` and the distance of `ρ` and
`σ`. -/
theorem trace_regulator_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι] {x ρ σ : Matrix ι ι ℂ}
    (hx : x.PosSemidef) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (hcomm : Commute x ρ) {C u R : ℝ} (hC : 0 < C) (hu : 0 ≤ u)
    (hR : (16 * C + Real.log 8) * (1 + u) ≤ R)
    (hS : _root_.vonNeumannEntropy σ hσ.isHermitian ≤ C * (1 + u))
    (hd : (CFC.abs (ρ - σ)).trace.re ≤ 1 / 16)
    (hvar : ∀ y : Matrix ι ι ℂ, y.PosSemidef → y.trace = 1 →
      (ρ * (x + Real.exp (-R) • 1) ^ (-1 : ℝ) * y).trace.re ≤
        (ρ * (x + Real.exp (-R) • 1) ^ (-1 : ℝ) * x).trace.re) :
    (Real.exp (-R) • (ρ * (x + Real.exp (-R) • (1 : Matrix ι ι ℂ))⁻¹)).trace.re ≤ 1 / 4 := by
  have hρx : ρ ≤ x + Real.exp (-R) • (1 : Matrix ι ι ℂ) := by
    have h := hx.le_trace_smul_add_smul_one_of_forall_density hρ hcomm (Real.exp_pos (-R))
      fun y hy hyt _ ↦ hvar y hy hyt
    rwa [hρ1, Complex.one_re, one_smul] at h
  have hspec := hσ.spectralProjectionGE_exp_entropy_bounds hσ1
    (mul_pos hC (by linarith)) (by norm_num : (0 : ℝ) < 16) hS
  let Q := Matrix.spectralProjectionGE σ (Real.exp (-16 * (C * (1 + u))))
  have hQ : IsStarProjection Q := hσ.isHermitian.isStarProjection_spectralProjectionGE _
  have hσtail : ((1 - Q) * σ).trace.re ≤ 1 / 16 := hspec.2
  have hdist : Matrix.traceDistance ρ σ ≤ 1 / 32 := by
    rw [Matrix.traceDistance, Matrix.traceNorm_eq_re_trace_abs]
    linarith
  have htail : ((1 - Q) * ρ).trace.re ≤ 1 / 8 := by
    have ht := Matrix.re_trace_mul_sub_le_traceDistance hρ.isHermitian hσ.isHermitian
      (hρ1.trans hσ1.symm) hQ.one_sub.nonneg (sub_le_self _ hQ.nonneg)
    linarith
  exact hx.trace_shiftedRegulator_le_quarter hρ hcomm.symm hu hR hρx hQ
    (by simpa only [mul_assoc] using hspec.1) htail

/-- **The growth of the minimum over the invariant density matrices**, from a bound of the entropy
of `Ω` on the regions and the closeness of the states of the minimizers. -/
theorem log_invariantPatchMinimum_le_of_entropy_distance (hnested : Monotone regions)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) (hΩ1 : ‖Ω‖ = 1) {C u R : ℝ} (hC : 0 < C) (hu : 0 ≤ u)
    (hR : (16 * C + Real.log 8) * (1 + u) ≤ R)
    (hS : ∀ j : Fin m, _root_.vonNeumannEntropy (regionState Ω (regions j))
      (regionState_posSemidef (regions j) Ω).isHermitian ≤ C * (1 + u))
    (hd : ∀ r ∈ Ico ((16 * C + Real.log 8) * (1 + u)) R, ∀ x ∈ G.invariantPatchDomain regions,
      IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a (Real.exp (-r)) Ω)
        (G.invariantPatchDomain regions) x →
      ∀ j : Fin m, (CFC.abs (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
        regions a (Real.exp (-r)) Ω x (regions j) - regionState Ω (regions j))).trace.re ≤
          1 / 16) :
    Real.log (G.invariantPatchMinimum regions a (Real.exp (-R)) Ω) ≤
      (∑ j, a j) / 2 * ((16 * C + Real.log 8) * (1 + u) + R / 4) := by
  set Rstart := (16 * C + Real.log 8) * (1 + u) with hRstart
  have hstart : 0 ≤ Rstart := mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hC.le)
    (Real.log_nonneg (by norm_num))) (by linarith)
  let κ : ℝ := ∑ j, a j
  let f := fun r x ↦ Real.log
    (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a (Real.exp (-r)) Ω x)
  let g := fun r ↦ Real.log (G.invariantPatchMinimum regions a (Real.exp (-r)) Ω)
  have ha0 (j : Fin m) : 0 ≤ a j := (ha j).le
  have hκ : 0 ≤ κ := Finset.sum_nonneg (fun j _ ↦ ha0 j)
  have hg : ContinuousOn g (Icc Rstart R) := by
    let K : ℝ≥0 := ⟨κ / 2 * (2 : ℝ) ^ (κ / 2) * Real.exp (κ * R / 2), by positivity⟩
    refine (lipschitzOnWith_of_isLeast (f := f) (g := g) (S := G.invariantPatchDomain regions)
      (J := Icc 0 R) (C := K) (fun r _ ↦ isLeast_log_objective ha0 (Real.exp_pos (-r)) hΩ1)
      fun x hx ↦ ?_).continuousOn.mono (Icc_subset_Icc_left hstart)
    have hder := exists_hasDerivAt_log_regularizedPatchObjective_exp_neg_uniform
      (Out := fun v ↦ Fin (n v)) regions a ha0 Ω hΩ1 R (hstart.trans hR) x hx.1
    refine (convex_Icc (0 : ℝ) R).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_
    · intro r hr
      obtain ⟨d, hd, -⟩ := hder r hr
      exact hd.differentiableAt
    · intro r hr
      obtain ⟨d, hd, hbound⟩ := hder r hr
      apply NNReal.coe_le_coe.mp
      change ‖deriv (fun r : ℝ ↦ f r x) r‖ ≤ _
      rw [hd.deriv, Real.norm_eq_abs]
      exact hbound
  have hle : ∀ r ∈ Icc Rstart R, ∀ x ∈ G.invariantPatchDomain regions, g r ≤ f r x :=
    fun r _ x hx ↦ (isLeast_log_objective ha0 (Real.exp_pos (-r)) hΩ1).2 (mem_image_of_mem _ hx)
  have hcontact : ∀ r ∈ Ico Rstart R, ∃ x ∈ G.invariantPatchDomain regions,
      ∃ d : ℝ, f r x = g r ∧ HasDerivWithinAt (fun z ↦ f z x) d (Ici r) r ∧ d ≤ κ / 8 := by
    intro r hr
    obtain ⟨x, hx, hmin⟩ := exists_isMinOn_invariantPatchDomain (G := G) (regions := regions) a
      (Real.exp_pos (-r)) Ω hΩ1
    have hst := stationarity_of_isMinOn_invariant hnested ha (Real.exp_pos (-r)) hΩ hx hmin
    have hder := hasDerivAt_log_regularizedPatchObjective_exp_neg_of_outer_commute
      (Out := fun v ↦ Fin (n v)) regions hnested a ha0 Ω hΩ1 x hx.1 r fun _ k _ ↦
        ((hx.1 k).1.commute_add_smul_one_rpow_iff (Real.exp_pos (-r))
          (div_ne_zero (neg_ne_zero.mpr (ha k).ne') (by norm_num))).mpr (hst k).1
    refine ⟨x, hx, _, congrArg Real.log (objective_eq_invariantPatchMinimum hx hmin),
      hder.hasDerivWithinAt, ?_⟩
    have hterm (j : Fin m) :
        (Matrix.trace (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
          regions a (Real.exp (-r)) Ω x (regions j) *
            (Real.exp (-r) • (x j + Real.exp (-r) • 1) ^ (-1 : ℝ)))).re ≤ 1 / 4 := by
      rw [← CFC.inverse_eq_rpow_neg_one
        ((hx.1 j).1.add_smul_one_posDef (Real.exp_pos (-r))).isStrictlyPositive,
        ← Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_smul]
      refine trace_regulator_le_quarter (σ := regionState Ω (regions j)) (hx.1 j).1
        (normalizedRegularizedPatchMarginal_posSemidef (Out := fun v ↦ Fin (n v)) regions a _ Ω x _)
        (regionState_posSemidef _ _)
        (trace_normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v)) regions a ha0
          (Real.exp_pos (-r)) Ω hΩ1 hx.1 _) ?_ (hst j).1 hC hu hr.1 (hS j) (hd r hr x hx hmin j)
        (hst j).2
      rw [trace_regionState, hΩ1]
      norm_num
    calc _ ≤ ∑ j : Fin m, (a j / 2) * (1 / 4) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hterm j) (div_nonneg (ha0 j) (by norm_num))
      _ = κ / 8 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring
  have hgrowth := lower_envelope_le_affine_of_hasDerivWithinAt hg hle hcontact (r := R)
    ⟨hR, le_rfl⟩
  have hinit : g Rstart ≤ Rstart * κ / 2 := by
    obtain ⟨x, hx, hmin⟩ := exists_isMinOn_invariantPatchDomain (G := G) (regions := regions) a
      (Real.exp_pos (-Rstart)) Ω hΩ1
    have hn := (regularizedPatchObjective_exp_bounds (Out := fun v ↦ Fin (n v))
      regions a ha0 Rstart Ω hΩ1 hx.1).2
    have hl := Real.log_le_log (regularizedPatchObjective_pos (Out := fun v ↦ Fin (n v))
      regions a ha0 (Real.exp_pos (-Rstart)) Ω hΩ1 hx.1) hn
    rw [objective_eq_invariantPatchMinimum hx hmin, Real.log_exp] at hl
    exact hl
  change g R ≤ κ / 2 * (Rstart + R / 4)
  nlinarith [mul_nonneg hκ hstart]

/-- **Cylinders from invariant filters.** Let `Ω` be an invariant unit vector whose entropy on every
region of a chain is at most `C (1 + u)`. If, for every minimizer among the invariant density
matrices with the regulator `e^(-r)`, `r ≥ (16 C + log 8)(1 + u)`, the states of the output on the
regions are within `1/16` of those of `Ω` in the trace norm, then for every
`R ≥ (16 C + log 8) (1 + u)` there is a vector in the sum of cylinders over the regions with inside
dimensions at most `e^R` whose distance from `Ω` is at most
`exp(κ/2 ((16 C + log 8)(1 + u) + R/4)) (2 e^(-R))^(κ/2)`, `κ = Σ_j a_j`. -/
theorem exists_cylinders_of_invariant_marginal_closeness (hnested : Monotone regions)
    {a : Fin m → ℝ} (ha : ∀ j, 0 < a j) {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hΩ : G.IsInvariantVector Ω) (hΩ1 : ‖Ω‖ = 1) {C u R : ℝ} (hC : 0 < C) (hu : 0 ≤ u)
    (hR : (16 * C + Real.log 8) * (1 + u) ≤ R)
    (hS : ∀ j : Fin m, regionEntropy Ω (regions j) ≤ C * (1 + u))
    (hd : ∀ r : ℝ, ∀ x ∈ G.invariantPatchDomain regions,
      IsMinOn (regularizedPatchObjective (Out := fun v ↦ Fin (n v)) regions a (Real.exp (-r)) Ω)
        (G.invariantPatchDomain regions) x →
      ∀ j : Fin m, (CFC.abs (normalizedRegularizedPatchMarginal (Out := fun v ↦ Fin (n v))
        regions a (Real.exp (-r)) Ω x (regions j) - regionState Ω (regions j))).trace.re ≤
          1 / 16) :
    ∃ (S : (j : Fin m) → Submodule ℂ (((w : regions j) → Fin (n w)) → ℂ))
      (v : EuclideanSpace ℂ (∀ v, Fin (n v))),
      (∀ j, (Module.finrank ℂ (S j) : ℝ) ≤ Real.exp R) ∧
      (v : (∀ v, Fin (n v)) → ℂ) ∈
        (⨆ j, dependentRegionCylinder (Out := fun v ↦ Fin (n v)) (regions j) (S j)) ∧
      ‖Ω - v‖ ≤ Real.exp ((∑ j, a j) / 2 * ((16 * C + Real.log 8) * (1 + u) + R / 4)) *
        (2 * Real.exp (-R)) ^ ((∑ j, a j) / 2) := by
  have hgrowth := log_invariantPatchMinimum_le_of_entropy_distance hnested ha hΩ hΩ1 hC hu hR hS
    fun r _ ↦ hd r
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_invariantPatchDomain (G := G) (regions := regions) a
    (Real.exp_pos (-R)) Ω hΩ1
  obtain ⟨S, v, hdim, hv, herr⟩ := exists_mem_iSup_dependentRegionCylinder_norm_sub_le
    (Out := fun v ↦ Fin (n v)) regions hnested a (fun j ↦ (ha j).le) (Real.exp_pos (-R)) Ω hΩ1 hx.1
  have hpos := regularizedPatchObjective_pos (Out := fun v ↦ Fin (n v)) regions a
    (fun j ↦ (ha j).le) (Real.exp_pos (-R)) Ω hΩ1 hx.1
  rw [← objective_eq_invariantPatchMinimum hx hmin, Real.log_le_iff_le_exp hpos] at hgrowth
  refine ⟨S, v, fun j ↦ (hdim j).trans_eq ?_, hv, herr.trans
    (mul_le_mul_of_nonneg_right hgrowth (Real.rpow_nonneg (by positivity) _))⟩
  rw [Real.exp_neg, one_div, inv_inv]

end OnsiteSymmetry

end ManyBody

end
