/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.TransferQuadratic

/-!
# The limit of continuous time of the transfer matrix

On a finite spatial lattice let `T_τ` be the transfer matrix of `SU(N)` lattice gauge theory with
time step `τ`, a temporal weight `w τ`, and a continuous gauge-invariant potential `S ≥ 0`, with the
Gauss law. For every `k` the energy `-(1/τ) log λ_k(T_τ)` converges, as `τ → 0`, to the `k`-th level
of the Kogut–Susskind Hamiltonian `-½ Δ + S` (`LGT.TransferMatrix.tendsto_transferEigenvalue`).

For the Wilson weight and the Hamiltonian `κ (-½ Δ) + S` this holds with the temporal factor
`exp ((β_t / N) Re Tr U)`, normalized, for `β_t = N / (κ τ)`
(`LGT.TransferMatrix.tendsto_transferEigenvalue_wilson`). In the usual normalization of the
generators, `Tr (T_a T_b) = δ_ab / 2`, `-½ Δ = ∑ E_a²` in the metric of the Frobenius norm, so the
Hamiltonian `(g² / 2a) ∑ E² + S` corresponds to `κ = g² / 2a` and `β_t = 2 N a / (g² τ)`. The
normalization of the temporal weight is divided out; it shifts all energies by the same amount.

**Attribution.** For `SU(2)` with the Wilson weight on periodic cubic lattices this is Theorem
`ham:time_continuum`, equation `ham:energies`, of the preprint arXiv:2611.11534v1 (not refereed),
which also proves convergence of the resolvents in norm. The theorem here extends the convergence of
the energies to `SU(N)`, to arbitrary finite graphs and to the temporal weights of
`LGT.TransferMatrix.IsTemporalWeight`, and is proved in a different way, without the expansion in
characters. It does not settle an open question.

**Scope restriction (levels):** the statement is on min-max values over real functions, without a
rate and without matter fields. Convergence of the operators is not stated, and that the max-min
values are the eigenvalues of the operators is not formalized. See
`docs/paper-gaps/mih26_continuous_time.tex`.

The levels are those of `LGT.Orbifold.gaugeKsLevel`, to which the levels of the orbifold Hamiltonian
converge as well (`LGT.Orbifold.tendsto_orbifold_gaugeLevel`);
`LGT.TransferMatrix.tendsto_transferEigenvalue_magnetic` has the same right side.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold Digitization

/-- The square of the mean of the absolute value is at most the mean of the square. -/
theorem sq_integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → ℝ} (h1 : Integrable h P) (h2 : Integrable (fun x ↦ h x ^ 2) P) :
    (∫ x, |h x| ∂P) ^ 2 ≤ ∫ x, h x ^ 2 ∂P := by
  set c := ∫ x, |h x| ∂P with hc
  have h0 : 0 ≤ ∫ x, (h x ^ 2 + (-(2 * c) * |h x| + c ^ 2)) ∂P := integral_nonneg fun x ↦ by
    change 0 ≤ h x ^ 2 + (-(2 * c) * |h x| + c ^ 2)
    rw [← sq_abs]; nlinarith [sq_nonneg (|h x| - c)]
  have i1 : Integrable (fun x ↦ -(2 * c) * |h x|) P := h1.abs.const_mul _
  have i2 : Integrable (fun x ↦ -(2 * c) * |h x| + c ^ 2) P := i1.add (integrable_const _)
  rw [integral_add h2 i2, integral_add i1 (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hc] at h0
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {w : ℝ → specialUnitaryGroup n ℂ → ℝ} {S : (L → Matrix n n ℂ) → ℝ}
  {f : (L → specialUnitaryGroup n ℂ) → ℝ} {τ : ℝ}

/-! ### The interpolation -/

theorem integrable_kernel_mul (δ : ℝ) (hf : Integrable f (haarLinks ν L)) (Y : L → Matrix n n ℂ) :
    Integrable (fun V ↦ bumpKernel δ (biAct 1 V Y) * f V) (haarLinks ν L) := by
  have hc : Continuous fun V : L → specialUnitaryGroup n ℂ ↦ bumpKernel δ (biAct 1 V Y) := by
    simp only [← bumpPair_eq]
    exact (contDiff_bumpPair δ).continuous.comp (continuous_coeLinks.prodMk continuous_const)
  refine hf.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun V ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bumpKernel_nonneg δ _)]
  exact bumpKernel_le_one δ _

theorem integrable_halfStep (hSc : Continuous S) (hf : Integrable f (haarLinks ν L)) :
    Integrable (halfStep S τ f) (haarLinks ν L) := by
  have h : Continuous fun U : L → specialUnitaryGroup n ℂ ↦
      Real.exp (-(τ / 2 * S (coeLinks U))) :=
    Real.continuous_exp.comp (continuous_const.mul (hSc.comp continuous_coeLinks)).neg
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous h
  exact hf.bdd_mul (c := M) h.aestronglyMeasurable (Eventually.of_forall hM)

/-- The smoothing after the multiplication by `exp (-τ S / 2)` as a linear map on all functions. -/
theorem exists_linear_smooth (hSc : Continuous S) (τ δ : ℝ) :
    ∃ J : ((L → specialUnitaryGroup n ℂ) → ℝ) →ₗ[ℝ] ((L → Matrix n n ℂ) → ℝ),
      ∀ f, Integrable f (haarLinks ν L) → J f = smooth ν δ (halfStep S τ f) := by
  let 𝒮 : Submodule ℝ ((L → specialUnitaryGroup n ℂ) → ℝ) :=
    { carrier := {f | Integrable f (haarLinks ν L)}
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := by
        change Integrable (fun _ : L → specialUnitaryGroup n ℂ ↦ (0 : ℝ)) (haarLinks ν L)
        exact integrable_const 0
      smul_mem' := fun c f hf ↦ by
        change Integrable (fun U ↦ c * f U) (haarLinks ν L)
        exact Integrable.const_mul hf c }
  let j : 𝒮 →ₗ[ℝ] ((L → Matrix n n ℂ) → ℝ) :=
    { toFun := fun f ↦ smooth ν δ (halfStep S τ f.1)
      map_add' := fun f g ↦ funext fun Y ↦ by
        have h1 := integrable_kernel_mul (ν := ν) δ (integrable_halfStep (τ := τ) hSc f.2) Y
        have h2 := integrable_kernel_mul (ν := ν) δ (integrable_halfStep (τ := τ) hSc g.2) Y
        change smooth ν δ (halfStep S τ (f.1 + g.1)) Y =
          smooth ν δ (halfStep S τ f.1) Y + smooth ν δ (halfStep S τ g.1) Y
        rw [smooth, smooth, smooth, ← mul_add, ← integral_add h1 h2]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
        simp only [halfStep, Pi.add_apply]; ring
      map_smul' := fun c f ↦ funext fun Y ↦ by
        change smooth ν δ (halfStep S τ (c • f.1)) Y = c * smooth ν δ (halfStep S τ f.1) Y
        have h1 : ∫ V, bumpKernel δ (biAct 1 V Y) * halfStep S τ (c • f.1) V ∂(haarLinks ν L) =
            c * ∫ V, bumpKernel δ (biAct 1 V Y) * halfStep S τ f.1 V ∂(haarLinks ν L) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
          simp only [halfStep, Pi.smul_apply, smul_eq_mul]; ring
        rw [smooth, smooth, h1]; ring }
  obtain ⟨J, hJ⟩ := LinearMap.exists_extend j
  exact ⟨J, fun f hf ↦ DFunLike.congr_fun hJ ⟨f, hf⟩⟩

/-- The smoothing map on the group: the error in norm and the kinetic form. -/
theorem smooth_bounds (hw : IsTemporalWeight ν w) (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ)
    {h : (L → specialUnitaryGroup n ℂ) → ℝ} (hh : IsL2 ν h) {c : ℝ}
    (hc : ∀ V ∈ linkBall L δ, shiftSq (haarLinks ν L) h V ≤ c) :
    (linkNorm ν fun U ↦ smooth ν δ h (coeLinks U) - h U) ≤ c ∧
      (kineticForm ν w τ fun U ↦ smooth ν δ h (coeLinks U)) ≤ kineticForm ν w τ h := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have hinv : (haarLinks ν L).IsInvInvariant := isInvInvariant_of_compactSpace _
  have e : (fun U : L → specialUnitaryGroup n ℂ ↦ smooth ν δ h (coeLinks U)) =
      translateMean (haarLinks ν L) (groupBump ν δ) h := funext fun U ↦ smooth_coeLinks ν δ h U
  constructor
  · simp only [linkNorm, smooth_coeLinks]
    exact integral_sq_translateMean_sub_le (continuous_groupBump ν δ).measurable
      (groupBump_nonneg ν δ) (groupBump_le ν δ) (integral_groupBump ν δ) hh.measurable
        hh.integrable fun Z hZ ↦ hc Z (mem_linkBall_of_groupBump_ne_zero ν hδ hZ)
  · rw [e, kineticForm, kineticForm]
    have hWc := hw.continuous_links (L := L) hτ
    obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hWc
    exact mul_le_mul_of_nonneg_left (integral_mul_shiftSq_translateMean_le
      (continuous_groupBump ν δ).measurable (groupBump_nonneg ν δ) (groupBump_le ν δ)
        (integral_groupBump ν δ) hh.measurable hh.integrable hWc.measurable (hw.links_nonneg hτ)
          (fun V ↦ (le_abs_self _).trans (hM V)) (hw.links_conj hτ)) (by positivity)

variable {V : Type*} [Fintype V] (Γ : Lattice V L)

/-- The combination of the estimates: the numerical part of the lower bound. -/
theorem levels_arith {ω B N Ng Df Dg P Pg E Q ρ : ℝ} (hω : 0 < ω) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hDf : 0 ≤ Df) (hP : 0 ≤ P)
    (h1 : N ≤ (1 + ω / 2) * Ng + (1 + 1 / (ω / 2)) * ρ)
    (h2 : (1 + 1 / (ω / 2)) * (1 + B) * ρ ≤ ω / 4 * N) (hρ : 0 ≤ ρ)
    (h3 : E ≤ Dg + ω / 4 * N) (h4 : Dg ≤ Df)
    (h5 : Pg ≤ (1 + ω / 2) * Q + (1 + 1 / (ω / 2)) * (B * ρ))
    (h6 : (1 + ω / 2) * Q ≤ (1 + ω / 2) * P + ω / 4 * N) :
    (1 - ω) * N ≤ Ng ∧ E + Pg ≤ (1 + ω) * (P + Df) + ω * N := by
  have hc : 0 ≤ (1 + 1 / (ω / 2)) := by positivity
  have h7 : (1 + 1 / (ω / 2)) * ρ ≤ ω / 4 * N := by
    refine le_trans ?_ h2
    have : 0 ≤ (1 + 1 / (ω / 2)) * ρ * B := by positivity
    nlinarith
  have h8 : (1 + 1 / (ω / 2)) * (B * ρ) ≤ ω / 4 * N := by
    refine le_trans ?_ h2
    have : 0 ≤ (1 + 1 / (ω / 2)) * ρ := by positivity
    nlinarith
  constructor
  · have h9 : (1 + ω / 2) * ((1 - ω) * N) ≤ (1 + ω / 2) * Ng := by
      nlinarith [mul_nonneg (sq_nonneg ω) hN, mul_nonneg hω.le hN]
    exact le_of_mul_le_mul_left h9 (by positivity)
  · nlinarith [mul_nonneg hω.le hDf, mul_nonneg hω.le hP, mul_nonneg hω.le hN]

/-- **The interpolation**: for small time steps there is a linear map from square-integrable
functions to `C¹` functions that obeys the Gauss law, loses almost no norm and gains almost no
energy. -/
theorem eventually_smooth [Nonempty n] (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) (hSi : ∀ (k : V → specialUnitaryGroup n ℂ) U,
      S (coeLinks (GroupElement.gaugeAct (Λ := Γ) k U)) = S (coeLinks U)) {ω Λ : ℝ} (hω : 0 < ω)
    (hΛ : 0 ≤ Λ) :
    ∀ᶠ τ in 𝓝[>] 0, ∃ J : ((L → specialUnitaryGroup n ℂ) → ℝ) →ₗ[ℝ] ((L → Matrix n n ℂ) → ℝ),
      ∀ f ∈ gaugeL2 ν Γ, J f ∈ gaugeFunctions Γ ∧
        (transferEnergy ν w S τ f ≤ Λ * linkNorm ν f →
          (1 - ω) * linkNorm ν f ≤ ksNorm ν (J f) ∧
            ksForm ν S (J f) ≤ (1 + ω) * transferEnergy ν w S τ f + ω * linkNorm ν f) := by
  obtain ⟨K, hK, hshift⟩ := hw.exists_shiftSq_le L
  obtain ⟨B, hB0, hB⟩ := exists_potential_bound (n := n) hSc
  -- the radius of the smoothing
  set m : ℝ := (1 + 1 / (ω / 2)) * (1 + B) with hm
  have hm0 : 0 < m := by positivity
  set N₀ : ℝ := Fintype.card n + 1 with hN₀
  have hN₀1 : 1 ≤ N₀ := by rw [hN₀]; linarith [(Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _)]
  set δ : ℝ := min (1 / N₀) (ω / (64 * m * K * (Λ + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans ((div_le_one (by linarith)).2 hN₀1)
  have hδ4 : Fintype.card n * δ < 4 := by
    have h1 : (Fintype.card n : ℝ) * δ ≤ N₀ * (1 / N₀) :=
      mul_le_mul (by rw [hN₀]; linarith) (min_le_left _ _) hδ.le (by linarith)
    rw [mul_one_div_cancel (by linarith)] at h1
    linarith
  have hδsq : m * (8 * K * δ ^ 2 * Λ) ≤ ω / 8 := by
    have h1 : δ ^ 2 ≤ ω / (64 * m * K * (Λ + 1)) := by
      calc δ ^ 2 = δ * δ := sq δ
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hδ1 hδ.le
        _ ≤ _ := by rw [one_mul]; exact min_le_right _ _
    calc _ = 8 * m * K * Λ * δ ^ 2 := by ring
      _ ≤ 8 * m * K * (Λ + 1) * (ω / (64 * m * K * (Λ + 1))) := by
          refine mul_le_mul ?_ h1 (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp; norm_num
  obtain ⟨A₀, C, hA₀, hC0, hexp⟩ := exists_smooth_expansion (n := n) (L := L) ν δ
  set ω₁ : ℝ := ω / (4 * (A₀ ^ 2 + 1)) with hω₁
  have hω₁0 : 0 < ω₁ := by positivity
  have hω₁A : ω₁ * A₀ ^ 2 ≤ ω / 4 := by
    calc _ ≤ ω₁ * (A₀ ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hω₁0.le
      _ = _ := by rw [hω₁]; field_simp
  have hτδ : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < δ ^ 2 :=
    (gt_mem_nhds (show (0 : ℝ) < δ ^ 2 by positivity)).filter_mono nhdsWithin_le_nhds
  have hτ1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ < 1 :=
    (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hshift, hτδ, hτ1,
    hw.abs_kineticForm_sub_le (L := L) hC0 hω₁0,
    (tendsto_mul_self_nhdsGT (m * (B ^ 2 / 2))).eventually
      (gt_mem_nhds (show 0 < ω / 8 by positivity)),
    (tendsto_mul_self_nhdsGT ((1 + ω / 2) * (B ^ 2 / 2))).eventually
      (gt_mem_nhds (show 0 < ω / 4 by positivity))]
    with τ (hτ : 0 < τ) hshift hτδ hτ1 hkin hsmall1 hsmall2
  obtain ⟨J, hJ⟩ := exists_linear_smooth (ν := ν) (n := n) hSc τ δ
  refine ⟨J, fun f hf ↦ ?_⟩
  have hfL : IsL2 ν f := isL2_of_mem ν Γ hf
  have hfi : Integrable f (haarLinks ν L) := integrable_of_sq hfL.measurable hfL.integrable
  have hhm := halfStep_mem_gaugeL2 ν Γ hS hSc hSi hτ hf
  set h := halfStep S τ f with hh
  have hhL : IsL2 ν h := isL2_of_mem ν Γ hhm
  have hhi : Integrable h (haarLinks ν L) := integrable_of_sq hhL.measurable hhL.integrable
  rw [hJ f hfi, ← hh]
  set φ := smooth ν δ h with hφ
  have hφc : ContDiff ℝ 1 φ := contDiff_smooth ν δ hhi
  refine ⟨⟨hφc, fun k u ↦ smooth_biAct ν δ (fun l ↦ k (Γ.src l)) (fun l ↦ k (Γ.dst l))
    (fun V ↦ hhm.2.2 k V) u⟩, fun hE ↦ ?_⟩
  -- the quantities
  set g : (L → specialUnitaryGroup n ℂ) → ℝ := fun U ↦ φ (coeLinks U) with hg
  have hgc : Continuous g := hφc.continuous.comp continuous_coeLinks
  have hgL : IsL2 ν g := IsL2.of_continuous hgc
  have hN0 : 0 ≤ linkNorm ν f := linkNorm_nonneg f
  have hP0 : 0 ≤ stepPotentialForm ν S τ f := integral_nonneg fun U ↦
    mul_nonneg (stepPotential_nonneg hS hτ U) (sq_nonneg _)
  have hD0 : 0 ≤ kineticForm ν w τ h := hw.kineticForm_nonneg hτ h
  have hDΛ : kineticForm ν w τ h ≤ Λ * linkNorm ν f := by
    refine le_trans ?_ hE
    rw [transferEnergy]; linarith
  -- the error in norm
  have hsτ : √τ ≤ δ := Real.sqrt_le_iff.2 ⟨hδ.le, hτδ.le⟩
  have hmod : ∀ V ∈ linkBall L δ, shiftSq (haarLinks ν L) h V ≤
      4 * K * δ ^ 2 * (Λ * linkNorm ν f) := fun V hV ↦ by
    refine (hshift h hhL.measurable hhL.integrable δ hδ.le hδ4 V hV).trans ?_
    have h1 : (δ + √τ) ^ 2 ≤ 4 * δ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (show δ + √τ ≤ 2 * δ by linarith) 2
      linarith
    calc _ ≤ K * (4 * δ ^ 2) * (Λ * linkNorm ν f) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le) hDΛ hD0 (by positivity)
      _ = _ := by ring
  obtain ⟨hn1, hkg⟩ := smooth_bounds hw hτ hδ hhL hmod
  have hn2 := linkNorm_halfStep_sub_le hS hSc hB hτ hfL
  rw [← hh] at hn2
  set ρ := linkNorm ν fun U ↦ f U - g U with hρ
  have hρ0 : 0 ≤ ρ := linkNorm_nonneg _
  have hρle : ρ ≤ 2 * (4 * K * δ ^ 2 * (Λ * linkNorm ν f)) +
      2 * ((τ / 2 * B) ^ 2 * linkNorm ν f) := by
    have i1 := (hgL.sub hhL).integrable
    have i2 := (hhL.sub hfL).integrable
    have h1 : ρ ≤ 2 * (linkNorm ν fun U ↦ g U - h U) + 2 * linkNorm ν fun U ↦ h U - f U := by
      rw [hρ, linkNorm, linkNorm, linkNorm, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul _) (i2.const_mul _)]
      refine integral_mono (hfL.sub hgL).integrable ((i1.const_mul _).add (i2.const_mul _))
        fun U ↦ ?_
      change (f U - g U) ^ 2 ≤ 2 * (g U - h U) ^ 2 + 2 * (h U - f U) ^ 2
      nlinarith [sq_nonneg ((g U - h U) - (h U - f U))]
    linarith
  have hρ2 : m * ρ ≤ ω / 4 * linkNorm ν f := by
    have h1 : 2 * (τ / 2 * B) ^ 2 ≤ B ^ 2 / 2 * τ := by
      have : τ ^ 2 ≤ τ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg B)]
    have h2 : m * (2 * (τ / 2 * B) ^ 2) ≤ ω / 8 := by
      refine (mul_le_mul_of_nonneg_left h1 hm0.le).trans ?_
      calc _ = m * (B ^ 2 / 2) * τ := by ring
        _ ≤ _ := hsmall1.le
    calc _ ≤ m * (2 * (4 * K * δ ^ 2 * (Λ * linkNorm ν f)) +
          2 * ((τ / 2 * B) ^ 2 * linkNorm ν f)) := mul_le_mul_of_nonneg_left hρle hm0.le
      _ = (m * (8 * K * δ ^ 2 * Λ) + m * (2 * (τ / 2 * B) ^ 2)) * linkNorm ν f := by ring
      _ ≤ (ω / 8 + ω / 8) * linkNorm ν f :=
          mul_le_mul_of_nonneg_right (add_le_add hδsq h2) hN0
      _ = _ := by ring
  -- the electric energy
  have hA2 : (A₀ * ∫ V, |h V| ∂(haarLinks ν L)) ^ 2 ≤ A₀ ^ 2 * linkNorm ν f := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (sq_integral_abs_le hhi hhL.integrable).trans ?_
    exact integral_mono hhL.integrable hfL.integrable fun U ↦ halfStep_sq_le hS hτ U
  have hel := hkin (A₀ * ∫ V, |h V| ∂(haarLinks ν L)) g (fun U ↦ groupGrad φ (coeLinks U)) hgc
    ((continuous_groupGrad hφc).comp continuous_coeLinks)
    (fun U l ↦ ⟨conjTranspose_lieProj _, trace_lieProj _⟩) (hexp h hhi).1 (hexp h hhi).2
  set E := ∫ U, 1 / 2 * sqF (groupGrad φ (coeLinks U)) ∂(haarLinks ν L) with hEdef
  have hE1 : E ≤ kineticForm ν w τ g + ω / 4 * linkNorm ν f := by
    have h1 := (abs_le.1 hel).1
    have h2 : ω₁ * (A₀ * ∫ V, |h V| ∂(haarLinks ν L)) ^ 2 ≤ ω / 4 * linkNorm ν f :=
      calc _ ≤ ω₁ * (A₀ ^ 2 * linkNorm ν f) := mul_le_mul_of_nonneg_left hA2 hω₁0.le
        _ = ω₁ * A₀ ^ 2 * linkNorm ν f := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hω₁A hN0
    linarith
  -- the potential energy
  have hSg : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ S (coeLinks U) :=
    hSc.comp continuous_coeLinks
  have hSb : ∀ U : L → specialUnitaryGroup n ℂ, ‖S (coeLinks U)‖ ≤ B := fun U ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hS _)]; exact hB U
  have hSi' : ∀ {p : (L → specialUnitaryGroup n ℂ) → ℝ}, IsL2 ν p →
      Integrable (fun U ↦ S (coeLinks U) * p U ^ 2) (haarLinks ν L) := fun hp ↦
    hp.integrable.bdd_mul (c := B) hSg.aestronglyMeasurable (Eventually.of_forall hSb)
  set Q := ∫ U, S (coeLinks U) * f U ^ 2 ∂(haarLinks ν L) with hQ
  set Pg := ∫ U, S (coeLinks U) * g U ^ 2 ∂(haarLinks ν L) with hPg
  have hpot : Pg ≤ (1 + ω / 2) * Q + (1 + 1 / (ω / 2)) * (B * ρ) := by
    have i1 := hSi' hfL
    have i2 := (hfL.sub hgL).integrable
    rw [hρ, linkNorm, ← integral_const_mul B, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) ((i2.const_mul _).const_mul _)]
    refine integral_mono (hSi' hgL) ((i1.const_mul _).add ((i2.const_mul _).const_mul _))
      fun U ↦ ?_
    change S (coeLinks U) * g U ^ 2 ≤ (1 + ω / 2) * (S (coeLinks U) * f U ^ 2) +
      (1 + 1 / (ω / 2)) * (B * (f U - g U) ^ 2)
    have h1 := mul_le_mul_of_nonneg_left (sq_le_add_mul_sq (g U) (f U) (half_pos hω))
      (hS (coeLinks U))
    have h2 : S (coeLinks U) * ((1 + 1 / (ω / 2)) * (f U - g U) ^ 2) ≤
        B * ((1 + 1 / (ω / 2)) * (f U - g U) ^ 2) :=
      mul_le_mul_of_nonneg_right (hB U) (by positivity)
    have h3 : (g U - f U) ^ 2 = (f U - g U) ^ 2 := by ring
    rw [h3] at h1
    linarith
  have hQP : (1 + ω / 2) * Q ≤ (1 + ω / 2) * stepPotentialForm ν S τ f +
      ω / 4 * linkNorm ν f := by
    have h1 := mul_le_mul_of_nonneg_left (abs_stepPotentialForm_sub_le hS hSc hB hτ hfL).2
      (show 0 ≤ 1 + ω / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsmall2.le hN0
    linarith
  have hnorm : linkNorm ν f ≤ (1 + ω / 2) * linkNorm ν g + (1 + 1 / (ω / 2)) * ρ :=
    linkNorm_le_add hfL hgL (half_pos hω)
  have hfin := levels_arith hω hB0 hN0 hD0 hP0 hnorm hρ2 hρ0 hE1 hkg hpot hQP
  refine ⟨hfin.1, ?_⟩
  have e : ksForm ν S φ = E + Pg := by
    have i1 : Integrable (fun U : L → specialUnitaryGroup n ℂ ↦
        1 / 2 * sqF (groupGrad φ (coeLinks U))) (haarLinks ν L) :=
      integrable_links ν ((continuous_const.mul (continuous_sqF.comp
        (continuous_groupGrad hφc))).comp continuous_coeLinks)
    rw [ksForm, integral_add i1 (hSi' hgL)]
  rw [e]
  exact hfin.2

/-! ### The limit of the levels -/

theorem coe_mem_gaugeL2 {φ : (L → Matrix n n ℂ) → ℝ} (hφ : φ ∈ gaugeFunctions Γ) :
    (fun U ↦ φ (coeLinks U)) ∈ gaugeL2 ν Γ :=
  have hc : Continuous fun U : L → specialUnitaryGroup n ℂ ↦ φ (coeLinks U) :=
    hφ.1.continuous.comp continuous_coeLinks
  ⟨hc.measurable, integrable_links ν (hc.pow 2), hφ.2⟩

/-- The restriction to the group, as a linear map. -/
def restrict : ((L → Matrix n n ℂ) → ℝ) →ₗ[ℝ] ((L → specialUnitaryGroup n ℂ) → ℝ) where
  toFun φ U := φ (coeLinks U)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gaugeFunctions_combo {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {φ : ι → (L → Matrix n n ℂ) → ℝ} (h : ∀ i, φ i ∈ gaugeFunctions Γ) :
    combo c φ ∈ gaugeFunctions Γ :=
  ⟨ContDiff.sum fun i _ ↦ contDiff_const.mul (h i).1, fun k u ↦ by
    simp only [combo, (h _).2 k u]⟩

/-- The bilinear forms of restrictions converge. -/
theorem tendsto_transferBilin [Nonempty n] (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) {φ ψ : (L → Matrix n n ℂ) → ℝ} (hφ : φ ∈ gaugeFunctions Γ)
    (hψ : ψ ∈ gaugeFunctions Γ) :
    Tendsto (fun τ ↦ transferBilin ν w S τ (restrict φ) (restrict ψ)) (𝓝[>] 0)
      (𝓝 (ksBilin ν S φ ψ)) := by
  have hm : ∀ i : Fin 2, (![φ, ψ] : Fin 2 → (L → Matrix n n ℂ) → ℝ) i ∈ gaugeFunctions Γ :=
    fun i ↦ by fin_cases i <;> assumption
  have e1 : ∀ c : Fin 2 → ℝ, combo c ![(restrict φ : (L → specialUnitaryGroup n ℂ) → ℝ),
      restrict ψ] = fun U ↦ combo c ![φ, ψ] (coeLinks U) := fun c ↦ funext fun U ↦ by
    simp only [combo, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  have h : ∀ c : Fin 2 → ℝ, Tendsto (fun τ ↦ transferEnergy ν w S τ
      (combo c ![(restrict φ : (L → specialUnitaryGroup n ℂ) → ℝ), restrict ψ])) (𝓝[>] 0)
        (𝓝 (ksForm ν S (combo c ![φ, ψ]))) := fun c ↦ by
    rw [e1]; exact tendsto_transferEnergy hw hS hSc (gaugeFunctions_combo Γ c hm).1
  have h0 := ((h ![1, 1]).sub (h ![1, -1])).const_mul (1 / 4)
  rw [bilin_eq (isQuadratic_ksForm ν hS hSc) (ksBilin_comm ν) hφ.1 hψ.1]
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  exact (bilin_eq (isQuadratic_transferEnergy ν Γ hw hS hSc hτ) (transferBilin_comm ν)
    (coe_mem_gaugeL2 Γ hφ) (coe_mem_gaugeL2 Γ hψ)).symm

theorem isQuadratic_ksNorm : IsQuadratic (gaugeFunctions (n := n) Γ) (ksNorm ν)
    fun φ ψ ↦ ∫ U, restrict φ U * restrict ψ U ∂(haarLinks ν L) where
  nonneg φ := ksNorm_nonneg ν φ
  const_mul c φ := ksNorm_const_mul ν c φ
  combo c φ hφ := (isQuadratic_linkNorm ν Γ).combo c (fun i ↦ restrict (φ i))
    fun i ↦ coe_mem_gaugeL2 Γ (hφ i)

/-- The min-max values of the energy form of the transfer matrix converge. -/
theorem tendsto_minMax_transferEnergy [Nonempty n] (hw : IsTemporalWeight ν w)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hSi : ∀ (k : V → specialUnitaryGroup n ℂ) U,
      S (coeLinks (GroupElement.gaugeAct (Λ := Γ) k U)) = S (coeLinks U)) {k : ℕ}
    (hne : ∃ e φ, IsTrial (gaugeFunctions Γ) (ksForm ν S) (ksNorm ν) k e φ) :
    Tendsto (fun τ ↦ minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k) (𝓝[>] 0)
      (𝓝 (gaugeKsLevel Γ ν S k)) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  -- a sequence of positive time steps
  let v : ℕ → ℝ := fun m ↦ if 0 < u m then u m else 1
  have hv0 : ∀ m, 0 < v m := fun m ↦ by
    by_cases h : 0 < u m <;> simp [v, h]
  have huv : ∀ᶠ m in atTop, v m = u m := by
    filter_upwards [hu.eventually self_mem_nhdsWithin] with m hm
    exact ite_eq_left hm
  have hv : Tendsto v atTop (𝓝[>] 0) := hu.congr' (huv.mono fun m h ↦ h.symm)
  have hmono : gaugeFunctions Γ ⊆ {φ : (L → Matrix n n ℂ) → ℝ | ContDiff ℝ 1 φ} := fun φ h ↦ h.1
  have h := tendsto_minMax (Y := fun _ ↦ L → specialUnitaryGroup n ℂ)
    ((isQuadratic_ksForm ν hS hSc).mono hmono) (isQuadratic_ksNorm (ν := ν) Γ)
    (𝒜' := fun _ ↦ gaugeL2 ν Γ) (q' := fun m ↦ transferEnergy ν w S (v m))
    (N' := fun _ ↦ linkNorm ν)
    (fun m ↦ isQuadratic_transferEnergy ν Γ hw hS hSc (hv0 m)) (fun _ ↦ isQuadratic_linkNorm ν Γ)
    (fun _ _ c f hf ↦ combo_mem_gaugeL2 ν Γ c hf) (fun _ ↦ restrict)
    (fun _ φ hφ ↦ coe_mem_gaugeL2 Γ hφ)
    (fun φ hφ φ' hφ' ↦ (tendsto_transferBilin Γ hw hS hSc hφ hφ').comp hv)
    (fun φ _ φ' _ ↦ tendsto_const_nhds)
    (fun ω Λ hω hΛ ↦ hv.eventually (eventually_smooth Γ hw hS hSc hSi hω hΛ)) hne
  refine Tendsto.congr' ?_ h
  filter_upwards [huv] with m hm
  simp only [Function.comp, hm]

/-- For every time step the transfer matrix has trial spaces if the Kogut–Susskind form has. -/
theorem exists_isTrial_transferEnergy (hw : IsTemporalWeight ν w) (hS : ∀ Y, 0 ≤ S Y)
    (hSc : Continuous S) (hτ : 0 < τ) {k : ℕ}
    (hne : ∃ e φ, IsTrial (gaugeFunctions Γ) (ksForm ν S) (ksNorm ν) k e φ) :
    ∃ e ψ, IsTrial (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k e ψ := by
  obtain ⟨e, φ, h1, h2, -⟩ := hne
  obtain ⟨e', h⟩ := exists_isTrial_of_isQuadratic (isQuadratic_transferEnergy ν Γ hw hS hSc hτ)
    (isQuadratic_linkNorm ν Γ) (φ := fun i ↦ restrict (φ i)) (fun i ↦ coe_mem_gaugeL2 Γ (h1 i)) h2
  exact ⟨e', _, h⟩

/-- **The limit of continuous time of the transfer matrix.** For a finite oriented graph, `SU(N)`, a
temporal weight `w` and a continuous gauge-invariant potential `S ≥ 0`, the energies
`-(1/τ) log λ_k(T_τ)` of the transfer matrix with the Gauss law converge, as the time step `τ` tends
to zero, to the levels of the Kogut–Susskind Hamiltonian `-½ Δ + S`, provided that the latter has a
trial space of dimension `k + 1`. -/
theorem tendsto_transferEigenvalue [Nonempty n] (hw : IsTemporalWeight ν w)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hSi : ∀ (k : V → specialUnitaryGroup n ℂ) U,
      S (coeLinks (GroupElement.gaugeAct (Λ := Γ) k U)) = S (coeLinks U)) {k : ℕ}
    (hne : ∃ e φ, IsTrial (gaugeFunctions Γ) (ksForm ν S) (ksNorm ν) k e φ) :
    Tendsto (fun τ ↦ -(1 / τ) * Real.log (transferEigenvalue ν Γ w S τ k)) (𝓝[>] 0)
      (𝓝 (gaugeKsLevel Γ ν S k)) := by
  have hx := tendsto_minMax_transferEnergy Γ hw hS hSc hSi hne
  have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hτx := hid.mul hx
  rw [zero_mul] at hτx
  have hupper : Tendsto (fun τ ↦ minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k /
      (1 - τ * minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k)) (𝓝[>] 0)
        (𝓝 (gaugeKsLevel Γ ν S k)) := by
    have h := hx.div (tendsto_const_nhds.sub hτx) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [sub_zero, div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hupper ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin, hτx.eventually (gt_mem_nhds one_pos)]
      with τ (hτ : 0 < τ) h1
    rw [transferEigenvalue_eq ν Γ hw hS hSc hτ (exists_isTrial_transferEnergy Γ hw hS hSc hτ hne)]
    set x := minMax (gaugeL2 ν Γ) (transferEnergy ν w S τ) (linkNorm ν) k
    have hz : 0 < 1 - τ * x := by linarith
  · have h2 := Real.log_le_sub_one_of_pos hz
    rw [neg_mul, one_div_mul_eq_div, ← neg_div, le_div_iff₀ hτ]
    linarith
  · have h2 := Real.one_sub_inv_le_log_of_pos hz
    rw [neg_mul, one_div_mul_eq_div, ← neg_div, div_le_iff₀ hτ]
    have h3 : x / (1 - τ * x) * τ = (1 - τ * x)⁻¹ - 1 := by
      rw [div_mul_eq_mul_div, eq_sub_iff_add_eq, div_add_one hz.ne', inv_eq_one_div]
      congr 1; ring
    rw [h3]; linarith

/-- **The limit of continuous time for the Wilson action** with explicit couplings. The time step is
`τ`, the temporal plaquettes have the weight `exp ((β_t / N) Re Tr U)` with `β_t / N = 1 / (κ τ)`,
normalized, and the spatial potential enters as `exp (-τ S)`. The energies converge to the levels of
the Hamiltonian `κ (-½ Δ + S / κ) = κ (-½ Δ) + S`. For the coupling `g` and the spatial lattice
spacing `a` of the Hamiltonian `(g² / 2a) ∑ E² + S` this is `κ = g² / 2a` and
`β_t = 2 N a / (g² τ)`. -/
theorem tendsto_transferEigenvalue_wilson [Nonempty n] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (hSi : ∀ (k : V → specialUnitaryGroup n ℂ) U,
      S (coeLinks (GroupElement.gaugeAct (Λ := Γ) k U)) = S (coeLinks U)) {k : ℕ}
    (hne : ∃ e φ, IsTrial (gaugeFunctions Γ) (ksForm ν fun Y ↦ S Y / κ) (ksNorm ν) k e φ) :
    Tendsto (fun τ ↦ -(1 / τ) * Real.log (transferEigenvalue ν Γ (fun τ ↦ wilsonWeight ν (κ * τ))
      S τ k)) (𝓝[>] 0) (𝓝 (κ * gaugeKsLevel Γ ν (fun Y ↦ S Y / κ) k)) := by
  have h := tendsto_transferEigenvalue Γ (isTemporalWeight_wilson ν)
    (S := fun Y ↦ S Y / κ) (fun Y ↦ div_nonneg (hS Y) hκ.le) (hSc.div_const κ)
    (fun k U ↦ by rw [hSi]) hne
  have hl : Tendsto (fun τ : ℝ ↦ κ * τ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_mul_self_nhdsGT κ, by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ) using mul_pos hκ hτ⟩
  refine ((h.comp hl).const_mul κ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have e1 : ∀ U' U : L → specialUnitaryGroup n ℂ,
      transferKernel (wilsonWeight ν) (fun Y ↦ S Y / κ) (κ * τ) U' U =
        transferKernel (fun τ ↦ wilsonWeight ν (κ * τ)) S τ U' U := fun U' U ↦ by
    have e : ∀ s : ℝ, κ * τ / 2 * (s / κ) = τ / 2 * s := fun s ↦ by field_simp
    simp only [transferKernel, e]
  have e2 : transferEigenvalue ν Γ (wilsonWeight ν) (fun Y ↦ S Y / κ) (κ * τ) k =
      transferEigenvalue ν Γ (fun τ ↦ wilsonWeight ν (κ * τ)) S τ k := by
    simp only [transferEigenvalue, transferForm, e1]
  simp only [Function.comp, e2]
  field_simp

/-! ### Spatial lattices -/

variable {Λ D : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype D] [LinearOrder D]
  (e : D → Equiv.Perm Λ)

/-- **The limit of continuous time of the Wilson action on a finite spatial lattice.** For `N ≥ 2`
and at least one link the levels exist for every `k`. The right side with `κ = 1` is the limit of
infinite mass of the orbifold Hamiltonian, `LGT.Orbifold.tendsto_orbifold_gaugeLevel`. On the group
`magneticPotential` is the sum of the spatial plaquette terms of the Kogut–Susskind Hamiltonian. The
shifts `e` of the lattice commute. -/
theorem tendsto_transferEigenvalue_magnetic [Nontrivial n] [Nonempty Λ] [Nonempty D]
    (he : ∀ j k x, e k (e j x) = e j (e k x)) (P : Couplings) (k : ℕ) :
    Tendsto (fun τ ↦ -(1 / τ) * Real.log (transferEigenvalue ν (shiftLattice e) (wilsonWeight ν)
      (fun Y ↦ 2 * P.scale D * magneticPotential e P (√(P.scale D) • Y)) τ k)) (𝓝[>] 0)
      (𝓝 (gaugeKsLevel (shiftLattice e) ν
        (fun Y ↦ 2 * P.scale D * magneticPotential e P (√(P.scale D) • Y)) k)) := by
  have hc : 0 < P.scale D := P.scale_pos
  have hS0 : ∀ Y : Λ × D → Matrix n n ℂ,
      0 ≤ 2 * P.scale D * magneticPotential e P (√(P.scale D) • Y) := fun Y ↦
    mul_nonneg (by positivity) (magneticPotential_nonneg e P _)
  have hSc : Continuous fun Y : Λ × D → Matrix n n ℂ ↦
      2 * P.scale D * magneticPotential e P (√(P.scale D) • Y) :=
    continuous_const.mul ((continuous_magneticPotential e P).comp (continuous_const_smul _))
  refine tendsto_transferEigenvalue (shiftLattice e) (isTemporalWeight_wilson ν) hS0 hSc
    (fun g U ↦ ?_) (exists_isTrial_gauge ν e hS0 hSc k)
  rw [← gaugeLinks_coeLinks, ← map_smul, magneticPotential_gaugeLinks e P he]

end LGT.TransferMatrix
