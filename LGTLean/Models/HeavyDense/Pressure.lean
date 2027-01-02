/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.HeavyDense.HoppingExpansion
import LGTLean.Models.HeavyDense.SaturatedDeterminant
import LGTLean.Net.Elementary
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The pressure of heavy dense QCD on the filled lattice

O. Philipsen and J. Scheunert, arXiv:1908.03136, study lattice QCD with `N_f` flavors of Wilson
quarks at strong coupling, `β = 0`, by an expansion in the hopping parameter `κ`. For
`h₁ = (2 κ e^{a μ})^{N_τ} > 1` and `N_c → ∞` their table (TeX line 883) gives for `N_f = 2` the
pressure `a⁴ p ∼ (4 ln h₁ / N_τ) N_c - 12 κ² N_c + 198 κ⁴ N_c`.

This file computes the pressure exactly for `μ → ∞` at fixed `N_c ≥ 2`, on the lattice with `N_τ L³`
sites, `L ≥ 3`, with the partition function of the full Wilson determinant:

* `tendsto_det_wilson`: `det D / (2 κ e^μ)^{2 N_c N_τ L³} → ∏_t det(1 - κ A_t)²`;
* `tendsto_pressure`:
  `a⁴ p - 2 N_f N_c (ln (2 κ) + μ) → L⁻³ ln ∫ det(1 - κ A)^{2 N_f} dU` for small `κ`;
* `log_hoppingIntegral_cubic`: the limit is `-6 N_f N_c κ² - 33 N_f N_c κ⁴ + O(κ⁵)`.

For `N_f = 2` these are the terms `(4 ln h₁ / N_τ) N_c` and `-12 κ² N_c` of the table, and
`-66 κ⁴ N_c`. The printed coefficient of `κ⁴`, `+198 N_c`, disagrees with the exact one.

**Scope restriction (the limit):** the source takes `N_c → ∞` at fixed `h₁ > 1`; here `μ → ∞`, that
is `h₁ → ∞`, at fixed `N_c`. In both limits only the highest power of the fugacity remains, but for
the limit of the source this is
proved only to order `κ²`, in the effective theory (`LGTLean/Models/HeavyDense/LargeColorLimit.lean`). See
`docs/paper-gaps/heavy_dense_pressure.tex` and `docs/conjectures/heavy_dense_pressure.md`.
-/

open Matrix MeasureTheory Finset Filter Topology LGT.DualWeights

namespace LGT.HeavyDense

variable {Nt L N : ℕ} [NeZero Nt] [NeZero L]

/-- The index of the hopping matrices: time, spatial site and color. -/
abbrev Index (Nt L N : ℕ) : Type := (ZMod Nt × TorusSite 3 L) × Fin N

/-- The antiperiodic boundary condition in the direction of time. -/
def boundary (t : ZMod Nt) : ℂ := if t + 1 = 0 then -1 else 1

/-- The hopping in the direction of time. -/
def timeHop (u : ZMod Nt × TorusSite 3 L → SU N) : Matrix (Index Nt L N) (Index Nt L N) ℂ :=
  Matrix.of fun p q ↦ if q.1 = (p.1.1 + 1, p.1.2) then
    boundary p.1.1 * (u p.1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 else 0

/-- The hopping in the spatial direction `i`. -/
def spaceHop (v : ZMod Nt → TorusSite 3 L × Fin 3 → SU N) (i : Fin 3) :
    Matrix (Index Nt L N) (Index Nt L N) ℂ :=
  Matrix.of fun p q ↦ if q.1 = (p.1.1, p.1.2 + Pi.single i 1) then
    (v p.1.1 (p.1.2, i) : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 else 0

omit [NeZero Nt] in
theorem boundary_sq (t : ZMod Nt) : boundary t ^ 2 = 1 := by
  unfold boundary; split_ifs <;> norm_num

theorem det_timeHop_sq (u : ZMod Nt × TorusSite 3 L → SU N) : (timeHop u).det ^ 2 = 1 := by
  let e : Fin N × (ZMod Nt × TorusSite 3 L) ≃ Index Nt L N := Equiv.prodComm _ _
  let σ : Equiv.Perm (Fin N × (ZMod Nt × TorusSite 3 L)) :=
    (Equiv.refl _).prodCongr ((Equiv.addRight 1).prodCongr (Equiv.refl _))
  have h : ((timeHop u).submatrix e e).submatrix id σ =
      blockDiagonal fun p : ZMod Nt × TorusSite 3 L ↦
        boundary p.1 • (u p : Matrix (Fin N) (Fin N) ℂ) := by
    ext ⟨a, t, x⟩ ⟨b, t', x'⟩
    simp only [timeHop, submatrix_apply, id, of_apply, blockDiagonal_apply, e, σ,
        Equiv.prodComm_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight, Prod.swap,
          Prod.mk.injEq,
      add_left_inj, Matrix.smul_apply]
    by_cases h1 : t = t' <;> by_cases h2 : x = x' <;> simp [h1, h2, eq_comm]
  have h1 := congrArg Matrix.det h
  rw [det_permute', det_submatrix_equiv_self, det_blockDiagonal] at h1
  have h2 (p : ZMod Nt × TorusSite 3 L) : (boundary p.1 • (u p : Matrix (Fin N) (Fin N) ℂ)).det =
      boundary p.1 ^ N := by
    have h : (u p : Matrix (Fin N) (Fin N) ℂ).det = 1 := (u p).2.2
    rw [det_smul, Fintype.card_fin, h, mul_one]
  have h3 : ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  have h4 := congrArg (· ^ 2) h1
  simp only [mul_pow, h2] at h4
  rw [h3, one_mul] at h4
  rw [h4, ← prod_pow]
  refine prod_eq_one fun p _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul, boundary_sq, one_pow]

theorem hopping_apply (hL : 3 ≤ L) (u : TorusSite 3 L × Fin 3
    → SU N) (x y : TorusSite 3 L) (a b : Fin N) :
    hopping (cubic L hL) u (x, a) (y, b) =
      ∑ i, ((if y = x + Pi.single i 1 then (u (x, i) : Matrix (Fin N) (Fin N) ℂ) a b else 0) +
        if x = y + Pi.single i 1 then star ((u (y, i) : Matrix (Fin N) (Fin N) ℂ) b a) else 0) := by
  rw [hopping, Matrix.sum_apply, Fintype.sum_prod_type_right, Fintype.sum_bool, sum_add_distrib]
  simp only [kroneckerMap_apply, linkMatrix, LinkSet.start, LinkSet.stop, cubic, Bool.cond_true,
    Bool.cond_false, single_apply, star_apply]
  congr 1
  · rw [Fintype.sum_prod_type, sum_eq_single x]
    · refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : y = x + Pi.single i 1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro z _ hz; simp [hz]
    · simp
  · rw [Fintype.sum_prod_type, sum_eq_single y]
    · refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : x = y + Pi.single i 1
      · simp [h]
      · simp [h, Ne.symm h]
    · intro z _ hz; simp [hz]
    · simp

/-- The spatial hopping separates into the time slices. -/
theorem det_spaceHop (hL : 3 ≤ L) (κ : ℂ) (v : ZMod Nt → TorusSite 3 L × Fin 3 → SU N) :
    (1 - κ • ∑ i, (spaceHop v i + (spaceHop v i)ᴴ)).det =
      ∏ t, (1 - κ • hopping (cubic L hL) (v t)).det := by
  let e : (TorusSite 3 L × Fin N) × ZMod Nt ≃ Index Nt L N :=
    { toFun := fun p ↦ ((p.2, p.1.1), p.1.2)
      invFun := fun p ↦ ((p.1.2, p.2), p.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← det_submatrix_equiv_self e, ← det_blockDiagonal]
  congr 1
  ext ⟨⟨x, a⟩, t⟩ ⟨⟨y, b⟩, t'⟩
  simp only [submatrix_apply, blockDiagonal_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.add_apply,
    conjTranspose_apply, spaceHop, of_apply, e, Equiv.coe_fn_mk, hopping_apply, Prod.mk.injEq,
    Matrix.one_apply]
  by_cases h : t = t'
  · subst h; simp only [true_and, ite_true, apply_ite star, star_zero]
  · have h' : ¬ t' = t := fun e ↦ h e.symm
    simp only [h, h', false_and, ite_false, star_zero, add_zero, sum_const_zero, smul_zero,
        sub_zero]

/-! ### The pressure -/

/-- The links in the direction of time and the spatial links on every time slice. -/
abbrev Config (Nt L N : ℕ) : Type :=
  (ZMod Nt × TorusSite 3 L → SU N) × (ZMod Nt → TorusSite 3 L × Fin 3 → SU N)

/-- The Haar measure of all links. -/
noncomputable abbrev configHaar (Nt L N : ℕ) [NeZero Nt] [NeZero L] : Measure (Config Nt L N) :=
  (linkHaar (ZMod Nt × TorusSite 3 L) N).prod (Measure.pi fun _ ↦
      linkHaar (TorusSite 3 L × Fin 3) N)

/-- **The partition function at `β = 0`** with `N_f` flavors: `Re ∫ det(D)^{N_f} dU`. -/
noncomputable def partition (Nt L N Nf : ℕ) [NeZero Nt] [NeZero L] (κ μ : ℝ) : ℝ :=
  (∫ c : Config Nt L N, (wilson (κ : ℂ) (Real.exp μ) (timeHop c.1) (spaceHop c.2)).det ^ Nf
    ∂configHaar Nt L N).re

omit [NeZero Nt] [NeZero L] in
theorem continuous_timeHop : Continuous (timeHop (Nt := Nt) (L := L) (N := N)) := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [timeHop, of_apply]
  split_ifs
  · exact continuous_const.mul ((continuous_subtypeVal.comp
      (continuous_apply p.1)).matrix_elem _ _)
  · exact continuous_const

omit [NeZero Nt] [NeZero L] in
theorem continuous_spaceHop (i : Fin 3) :
    Continuous fun v : ZMod Nt → TorusSite 3 L × Fin 3 → SU N ↦ spaceHop v i := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [spaceHop, of_apply]
  split_ifs
  · exact (continuous_subtypeVal.comp ((continuous_apply (p.1.2, i)).comp
      (continuous_apply p.1.1))).matrix_elem _ _
  · exact continuous_const

theorem continuous_scaled (κ : ℂ) : Continuous fun x : ℂ × Config Nt L N ↦
    (scaled κ x.1 (timeHop x.2.1) (spaceHop x.2.2)).det := by
  have hk {A : ℂ × Config Nt L N → Matrix Spin Spin ℂ} (hA : Continuous A)
      {B : ℂ × Config Nt L N → Matrix (Index Nt L N) (Index Nt L N) ℂ} (hB : Continuous B) :
      Continuous fun x ↦ kroneckerMap (· * ·) (A x) (B x) :=
    continuous_matrix fun p q ↦ (hA.matrix_elem p.1 q.1).mul (hB.matrix_elem p.2 q.2)
  have hb : Continuous fun x : ℂ × Config Nt L N ↦
      (fromBlocks 1 0 0 (x.1 • 1) : Matrix Spin Spin ℂ) := by fun_prop
  have h1 : Continuous fun x : ℂ × Config Nt L N ↦ timeHop x.2.1 :=
    continuous_timeHop.comp (continuous_fst.comp continuous_snd)
  have h2 (i : Fin 3) : Continuous fun x : ℂ × Config Nt L N ↦ spaceHop x.2.2 i :=
    (continuous_spaceHop i).comp (continuous_snd.comp continuous_snd)
  have h3 (i : Fin 3) := (hk ((continuous_const (y := 1 - gammaSpace i)).mul hb) (h2 i)).add
    (hk ((continuous_const (y := 1 + gammaSpace i)).mul hb) (h2 i).matrix_conjTranspose)
  have h4 := (hk (continuous_const (y := 1 - gammaTime)) h1).add
    (continuous_fst.smul (hk (continuous_const (y := 1 + gammaTime)) h1.matrix_conjTranspose))
  exact Continuous.matrix_det ((hk hb continuous_const).sub
    (((continuous_finsetSum univ fun i _ ↦ h3 i).add h4).const_smul κ))

/-! ### The top power of the fugacity -/

/-- **The Wilson determinant at large `μ`**: for one flavor, `κ ≠ 0` and all links,
`det D / (2 κ e^μ)^{2 N_c N_τ L³} → ∏_t det(1 - κ A_t)²`. -/
theorem tendsto_det_wilson (hL : 3 ≤ L) {κ : ℂ} (hκ : κ ≠ 0) (u : ZMod Nt × TorusSite 3 L → SU N)
    (v : ZMod Nt → TorusSite 3 L × Fin 3 → SU N) :
    Tendsto (fun μ : ℝ ↦ ((2 * κ * Real.exp μ) ^ (2 * Fintype.card (Index Nt L N)))⁻¹ *
      (wilson κ (Real.exp μ) (timeHop u) (spaceHop v)).det) atTop
      (𝓝 (∏ t, (1 - κ • hopping (cubic L hL) (v t)).det ^ 2)) := by
  have h0 : Continuous fun w : ℂ ↦ ((w, u, v) : ℂ × Config Nt L N) := by fun_prop
  have hc : Continuous fun w : ℂ ↦ (scaled κ w (timeHop u) (spaceHop v)).det := by
    simpa only [Function.comp_def] using (continuous_scaled κ).comp h0
  have hw : Tendsto (fun μ : ℝ ↦ ((Real.exp μ : ℂ))⁻¹) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    refine h2.congr fun μ ↦ ?_
    simp [Real.exp_neg]
  have h := ((hc.tendsto 0).comp hw).const_mul (((2 * κ) ^ (2 * Fintype.card (Index Nt L N)))⁻¹)
  rw [det_scaled_zero, det_timeHop_sq, det_spaceHop hL, mul_one, ← prod_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero hκ))] at h
  refine h.congr fun μ ↦ ?_
  have hz : (Real.exp μ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos μ).ne'
  rw [Function.comp_apply, ← det_wilson κ hz, mul_pow (2 * κ), mul_inv, mul_assoc]

/-- The partition function without the highest power of the fugacity converges for `μ → ∞`. -/
theorem tendsto_partition (hL : 3 ≤ L) {κ : ℝ} (hκ : 0 < κ) (Nf : ℕ) :
    Tendsto (fun μ : ℝ ↦ ((2 * κ * Real.exp μ) ^ (2 * Fintype.card (Index Nt L N) * Nf))⁻¹ *
      partition Nt L N Nf κ μ) atTop (𝓝 (hoppingIntegral (cubic L hL) N (2 * Nf) κ ^ Nt)) := by
  let F (μ : ℝ) (c : Config Nt L N) : ℂ :=
    (((2 * (κ : ℂ) * Real.exp μ) ^ (2 * Fintype.card (Index Nt L N)))⁻¹ *
      (wilson (κ : ℂ) (Real.exp μ) (timeHop c.1) (spaceHop c.2)).det) ^ Nf
  let g (v : ZMod Nt → TorusSite 3 L × Fin 3 → SU N) : ℂ :=
    ∏ t, (((((1 - (κ : ℂ) • hopping (cubic L hL) (v t)).det.re) ^ (2 * Nf) : ℝ)) : ℂ)
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hF (μ : ℝ) (c : Config Nt L N) : F μ c = (((2 * (κ : ℂ)) ^ (2 * Fintype.card
      (Index Nt L N)))⁻¹ *
      (scaled κ (Real.exp μ : ℂ)⁻¹ (timeHop c.1) (spaceHop c.2)).det) ^ Nf := by
    have hz : (Real.exp μ : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos μ).ne'
    simp only [F]
    rw [← det_wilson (κ : ℂ) hz, mul_pow (2 * (κ : ℂ)), mul_inv, mul_assoc]
  -- the bound
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x ∈ Metric.closedBall (0 : ℂ) 1 ×ˢ (Set.univ : Set (Config Nt L N)),
      ‖(scaled κ x.1 (timeHop x.2.1) (spaceHop x.2.2)).det‖ ≤ B :=
    ((isCompact_closedBall _ _).prod isCompact_univ).exists_bound_of_continuousOn
      (continuous_scaled (κ : ℂ)).continuousOn
  have hcF (μ : ℝ) : Continuous (F μ) := by
    have h := (continuous_scaled (Nt := Nt) (L := L) (N := N) (κ : ℂ)).comp
      (Continuous.prodMk_right ((Real.exp μ : ℂ)⁻¹))
    have e : F μ = fun c ↦ (((2 * (κ : ℂ)) ^ (2 * Fintype.card (Index Nt L N)))⁻¹ *
      (scaled κ (Real.exp μ : ℂ)⁻¹ (timeHop c.1) (spaceHop c.2)).det) ^ Nf := funext (hF μ)
    rw [e]
    exact (continuous_const.mul h).pow Nf
  have hlim : Tendsto (fun μ ↦ ∫ c, F μ c ∂configHaar Nt L N) atTop
      (𝓝 (∫ c, g c.2 ∂configHaar Nt L N)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (‖((2 * (κ : ℂ)) ^ (2 * Fintype.card (Index Nt L N)))⁻¹‖ * B) ^ Nf)
      (Eventually.of_forall fun μ ↦ (hcF μ).aestronglyMeasurable) ?_ (integrable_const _)
      (Eventually.of_forall fun c ↦ ?_)
    · filter_upwards [eventually_ge_atTop 0] with μ hμ
      refine Eventually.of_forall fun c ↦ ?_
      rw [hF, norm_pow, norm_mul]
      have h1 : ((Real.exp μ : ℂ)⁻¹, c) ∈
          Metric.closedBall (0 : ℂ) 1 ×ˢ (Set.univ : Set (Config Nt L N)) := by
        refine ⟨?_, trivial⟩
        rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg
          (Real.exp_pos _).le]
        exact inv_le_one_of_one_le₀ (Real.one_le_exp hμ)
      have h2 := hB _ h1
      gcongr
    · have h := (tendsto_det_wilson hL hκ' c.1 c.2).pow Nf
      refine h.congr' ?_ |>.trans (le_of_eq ?_)
      · exact Eventually.of_forall fun μ ↦ rfl
      · congr 1
        simp only [g]
        rw [← prod_pow]
        refine prod_congr rfl fun t _ ↦ ?_
        rw [det_one_sub_smul (hopping_isHermitian (cubic L hL) (c.2 t)), Complex.ofReal_re]
        push_cast
        rw [pow_mul]
  have hg : ∫ c, g c.2 ∂configHaar Nt L N =
      ((hoppingIntegral (cubic L hL) N (2 * Nf) κ ^ Nt : ℝ) : ℂ) := by
    rw [integral_fun_snd, probReal_univ, one_smul]
    simp only [g]
    rw [integral_fintype_prod_eq_prod (fun _ (w : TorusSite 3 L × Fin 3 → SU N) ↦
      (((((1 - (κ : ℂ) • hopping (cubic L hL) w).det.re) ^ (2 * Nf) : ℝ)) : ℂ)), prod_const,
          card_univ,
      ZMod.card, integral_complex_ofReal]
    push_cast
    rfl
  rw [hg] at hlim
  have h := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at h
  refine h.congr fun μ ↦ ?_
  have e1 : ∫ c, F μ c ∂configHaar Nt L N =
      ((((2 * κ * Real.exp μ) ^ (2 * Fintype.card (Index Nt L N) * Nf))⁻¹ : ℝ) : ℂ) *
        ∫ c : Config Nt L N, (wilson (κ : ℂ) (Real.exp μ) (timeHop c.1) (spaceHop c.2)).det ^ Nf
          ∂configHaar Nt L N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
    simp only [F]
    rw [mul_pow, inv_pow, ← pow_mul]
    push_cast
    rfl
  rw [Function.comp_apply, e1, Complex.re_ofReal_mul]
  rfl

/-- The pressure `a⁴ p = ln Z / (N_τ L³)` at `β = 0`. -/
noncomputable def pressure (Nt L N Nf : ℕ) [NeZero Nt] [NeZero L] (κ μ : ℝ) : ℝ :=
  Real.log (partition Nt L N Nf κ μ) / (Nt * L ^ 3)

/-- The integral over one time slice is positive for small `κ`. -/
theorem hoppingIntegral_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {r : ℕ}
    (G : LinkSet V E r) (m : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / (2 * (1 + traceSq V r N))) :
    0 < hoppingIntegral G N m κ := by
  classical
  have hpos (u : E → SU N) : 0 < ((1 - (κ : ℂ) • hopping G u).det.re) ^ m := by
    obtain ⟨ρ, -, h⟩ := det_pow_eq G m hκ u
    rw [h]; exact Real.exp_pos _
  refine (integral_pos_iff_support_of_nonneg (fun u ↦ (hpos u).le)
    (integrable_real (continuous_det_pow G m κ))).mpr ?_
  rw [Function.support_eq_univ fun u ↦ (hpos u).ne', measure_univ]
  exact one_pos

/-- **The pressure of the filled lattice.** For `μ → ∞` the pressure approaches
`2 N_f N_c (ln (2 κ) + μ) + L⁻³ ln ∫ det(1 - κ A)^{2 N_f} dU`. -/
theorem tendsto_pressure (hL : 3 ≤ L) (Nf : ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ ≤ 1 / (2 * (1 + traceSq (TorusSite 3 L) 6 N))) :
    Tendsto (fun μ : ℝ ↦ pressure Nt L N Nf κ μ - 2 * Nf * N * (Real.log (2 * κ) + μ)) atTop
      (𝓝 (Real.log (hoppingIntegral (cubic L hL) N (2 * Nf) κ) / L ^ 3)) := by
  have hI : 0 < hoppingIntegral (cubic L hL) N (2 * Nf) κ :=
    hoppingIntegral_pos _ _ (by rwa [abs_of_pos hκ])
  have h := tendsto_partition (Nt := Nt) (N := N) hL hκ Nf
  have hIN : 0 < hoppingIntegral (cubic L hL) N (2 * Nf) κ ^ Nt := pow_pos hI _
  have h1 := (Real.continuousAt_log hIN.ne').tendsto.comp h
  have hNt : (Nt : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Nt
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h2 := h1.div_const ((Nt : ℝ) * L ^ 3)
  rw [Real.log_pow, mul_div_mul_left _ _ hNt] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually_const_lt hIN] with μ hμ
  have hz : 0 < 2 * κ * Real.exp μ := by positivity
  have hZ : partition Nt L N Nf κ μ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hμ; exact lt_irrefl _ hμ
  have hcard : (Fintype.card (Index Nt L N) : ℝ) = Nt * L ^ 3 * N := by
    simp [ZMod.card]
  rw [Function.comp_apply, Real.log_mul (inv_ne_zero (pow_pos hz _).ne') hZ, Real.log_inv,
    Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos μ).ne', Real.log_exp, pressure]
  push_cast
  rw [hcard]
  field_simp
  ring

end LGT.HeavyDense
