/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsCutoff
import LGTLean.Realization.RepresentativeFunctionsSpectrum
import LGTLean.Realization.UnitaryLinkHaar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UrysohnsLemma

/-!
# The electric energy of a link has finitely many eigenvalues below every level

For a compact gauge group whose elements near the identity are exponentials of small generators
(`LGT.RepFunctions.HasSmallLogarithms`), the eigenfunctions of the electric energy `E²` of a link
with eigenvalues at most `r` span a finite-dimensional space
(`LGT.RepFunctions.HasSmallLogarithms.isProperCasimir`), for every `r`. This is the discreteness of
the spectrum of the Laplacian on a compact group. It holds for `SU(N)`
(`LGT.RepFunctions.isProperCasimir_specialUnitary`).

The proof does not use the classification of the representations. Let `f` be a normalized
eigenfunction, `E² f = t f`, `t ≤ r`. For `h = exp(i Σ_a x_a T_a)`,
`|⟨f, Θᴸ_h f⟩ - 1| ≤ (Σ_a x_a²)^{1/2} r^{1/2}`, so the real part of `⟨f, Θᴸ_h f⟩` is at least `1/2`
for `h` in a neighbourhood of the identity that depends on `r` only. Averaged over the
neighbourhood, this is a lower bound for `⟨f, K f⟩` with an integral operator `K` that has a
bounded kernel, and by Bessel's inequality only finitely many orthonormal functions satisfy it.
-/

open Matrix MeasureTheory ManyBody
open scoped InnerProductSpace Topology

noncomputable section

namespace LGT

namespace RepFunctions

/-! ### Orthonormal functions that vary slowly under translations -/

section Kernel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Bessel's inequality for the averages over translations.** Let `f_i` be continuous functions
on a compact group, orthonormal for an invariant probability measure, and `0 ≤ φ ≤ 1` continuous
with `Re ⟨f_i(h ·), f_i⟩ ≥ 1/2` wherever `φ(h) ≠ 0`. The number of the `f_i` is at most
`4 / (∫ φ)²`. -/
theorem card_mul_sq_integral_le (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → G → ℂ} (hf : ∀ i, Continuous (f i))
    (hon : ∀ i j, ∫ x, star (f i x) * f j x ∂μ = if i = j then 1 else 0) {φ : G → ℝ}
    (hφ : Continuous φ) (hφ0 : ∀ h, 0 ≤ φ h) (hφ1 : ∀ h, φ h ≤ 1)
    (h : ∀ i h, φ h ≠ 0 → 1 / 2 ≤ (∫ y, star (f i (h * y)) * f i y ∂μ).re) :
    Fintype.card ι * (∫ x, φ x ∂μ) ^ 2 ≤ 4 := by
  classical
  set I := ∫ x, φ x ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg hφ0
  have hint : ∀ {E : Type} [NormedAddCommGroup E] {g : G → E}, Continuous g → Integrable g μ :=
    fun hg ↦ hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the averages, and their continuity
  let c : ι → G → ℂ := fun i x ↦ ∫ y, (φ (x * y⁻¹) : ℂ) * f i y ∂μ
  have hc : ∀ i, Continuous (c i) := fun i ↦ by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support isCompact_univ ?_ fun _ x _ hx ↦
      absurd (Set.mem_univ x) hx
    have := hf i
    exact Continuous.continuousOn (by
      change Continuous fun p : G × G ↦ (φ (p.1 * p.2⁻¹) : ℂ) * f i p.2
      fun_prop)
  -- Bessel's inequality
  have hbessel : ∀ x, ∑ i, ‖c i x‖ ^ 2 ≤ 1 := fun x ↦ by
    have hmem : ∀ {g : G → ℂ}, Continuous g → MemLp g 2 μ := fun hg ↦
      hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hin : ∀ {g g' : G → ℂ} (hg : Continuous g) (hg' : Continuous g'),
        ⟪(hmem hg).toLp g, (hmem hg').toLp g'⟫_ℂ = ∫ y, star (g y) * g' y ∂μ := fun hg hg' ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem hg).coeFn_toLp, (hmem hg').coeFn_toLp] with y h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
      rfl
    have hon' : Orthonormal ℂ fun i ↦ (hmem (hf i)).toLp (f i) :=
      orthonormal_iff_ite.2 fun i j ↦ by rw [hin (hf i) (hf j), hon]
    have hψ : Continuous fun y ↦ (φ (x * y⁻¹) : ℂ) := by fun_prop
    have key := hon'.sum_inner_products_le (s := Finset.univ) ((hmem hψ).toLp _)
    have h1 : ‖(hmem hψ).toLp _‖ ^ 2 ≤ 1 := by
      have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) ((hmem hψ).toLp _)
      rw [hin hψ hψ] at h2
      rw [← h2]
      have h3 : ∫ y, star (φ (x * y⁻¹) : ℂ) * (φ (x * y⁻¹) : ℂ) ∂μ =
          ((∫ y, φ (x * y⁻¹) ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp [sq]
      rw [h3]
      change ∫ y, φ (x * y⁻¹) ^ 2 ∂μ ≤ 1
      calc ∫ y, φ (x * y⁻¹) ^ 2 ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
            integral_mono (hint (by fun_prop)) (hint continuous_const) fun y ↦
              pow_le_one₀ (hφ0 _) (hφ1 _)
        _ = 1 := by simp
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (key.trans h1)
    rw [← norm_inner_symm, hin hψ (hf i)]
    refine le_of_eq ?_
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp
  -- the averages are close to the functions
  have hlow : ∀ i, I / 2 ≤ (∫ x, star (f i x) * c i x ∂μ).re := fun i ↦ by
    have hfi := hf i
    have h1 : ∫ x, star (f i x) * c i x ∂μ =
        ∫ h, (φ h : ℂ) * ∫ y, star (f i (h * y)) * f i y ∂μ ∂μ := by
      calc ∫ x, star (f i x) * c i x ∂μ
          = ∫ x, ∫ y, star (f i x) * ((φ (x * y⁻¹) : ℂ) * f i y) ∂μ ∂μ := by
            simp only [c, integral_const_mul]
        _ = ∫ y, ∫ x, star (f i x) * ((φ (x * y⁻¹) : ℂ) * f i y) ∂μ ∂μ :=
            integral_integral_swap_of_hasCompactSupport (by
              change Continuous fun p : G × G ↦ star (f i p.1) * ((φ (p.1 * p.2⁻¹) : ℂ) * f i p.2)
              fun_prop) (HasCompactSupport.of_compactSpace _)
        _ = ∫ y, ∫ h, star (f i (h * y)) * ((φ h : ℂ) * f i y) ∂μ ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            have := integral_mul_right_eq_self (μ := μ)
              (fun x ↦ star (f i x) * ((φ (x * y⁻¹) : ℂ) * f i y)) y
            simpa only [mul_inv_cancel_right] using this.symm
        _ = ∫ h, ∫ y, star (f i (h * y)) * ((φ h : ℂ) * f i y) ∂μ ∂μ :=
            integral_integral_swap_of_hasCompactSupport (by
              change Continuous fun p : G × G ↦ star (f i (p.2 * p.1)) * ((φ p.2 : ℂ) * f i p.1)
              fun_prop) (HasCompactSupport.of_compactSpace _)
        _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
            simp only
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            simp only
            ring
    have hcont : Continuous fun h ↦ ∫ y, star (f i (h * y)) * f i y ∂μ := by
      rw [← continuousOn_univ]
      refine continuousOn_integral_of_compact_support isCompact_univ ?_ fun _ x _ hx ↦
        absurd (Set.mem_univ x) hx
      exact Continuous.continuousOn (by
        change Continuous fun p : G × G ↦ star (f i (p.1 * p.2)) * f i p.2
        fun_prop)
    have h2 : Integrable (fun h ↦ (φ h : ℂ) * ∫ y, star (f i (h * y)) * f i y ∂μ) μ :=
      hint (by fun_prop)
    rw [h1]
    change _ ≤ RCLike.re (∫ h, (φ h : ℂ) * ∫ y, star (f i (h * y)) * f i y ∂μ ∂μ)
    rw [← integral_re h2, hI, ← integral_div]
    refine integral_mono (hint (by fun_prop)) h2.re fun x ↦ ?_
    change φ x / 2 ≤ ((φ x : ℂ) * ∫ y, star (f i (x * y)) * f i y ∂μ).re
    rw [Complex.re_ofReal_mul]
    by_cases hx : φ x = 0
    · simp [hx]
    · have := mul_le_mul_of_nonneg_left (h i x hx) (hφ0 x)
      linarith
  have hnorm : ∀ i, ∫ x, ‖f i x‖ ^ 2 ∂μ = 1 := fun i ↦ by
    have h1 := hon i i
    rw [ite_eq_left rfl] at h1
    have h2 : ∫ x, star (f i x) * f i x ∂μ = ((∫ x, ‖f i x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    exact_mod_cast h2.symm.trans h1
  -- the sum over the functions
  have hsum : ∀ t, 0 < t → Fintype.card ι * (I / 2) ≤ (t * Fintype.card ι + 1 / t) / 2 :=
    fun t ht ↦ by
      calc (Fintype.card ι : ℝ) * (I / 2)
          ≤ ∑ i, (∫ x, star (f i x) * c i x ∂μ).re := by
            rw [← nsmul_eq_mul, ← Finset.card_univ]
            exact Finset.card_nsmul_le_sum _ _ _ fun i _ ↦ hlow i
        _ ≤ ∑ i, ∫ x, (t * ‖f i x‖ ^ 2 + ‖c i x‖ ^ 2 / t) / 2 ∂μ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hfi := hf i
            have hci := hc i
            refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
            refine integral_mono (hint (by fun_prop)) (hint (by fun_prop)) fun x ↦ ?_
            simp only
            rw [norm_mul, norm_star, le_div_iff₀ two_pos]
            have h3 : 0 ≤ (t * ‖f i x‖ - ‖c i x‖) ^ 2 / t := by positivity
            have h4 : (t * ‖f i x‖ - ‖c i x‖) ^ 2 / t =
                t * ‖f i x‖ ^ 2 + ‖c i x‖ ^ 2 / t - ‖f i x‖ * ‖c i x‖ * 2 := by
              field_simp
              ring
            linarith
        _ = (t * Fintype.card ι + (∫ x, ∑ i, ‖c i x‖ ^ 2 ∂μ) / t) / 2 := by
            have h1 : ∀ i, ∫ x, (t * ‖f i x‖ ^ 2 + ‖c i x‖ ^ 2 / t) / 2 ∂μ =
                (t + (∫ x, ‖c i x‖ ^ 2 ∂μ) / t) / 2 := fun i ↦ by
              have hfi := hf i
              have hci := hc i
              rw [integral_div, integral_add (hint (by fun_prop)) (hint (by fun_prop)),
                integral_const_mul, integral_div, hnorm, mul_one]
            rw [integral_finsetSum _ fun i _ ↦ by
              have hci := hc i
              exact hint (by fun_prop)]
            simp only [h1]
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_comm t]
        _ ≤ _ := by
            have h1 : ∫ x, ∑ i, ‖c i x‖ ^ 2 ∂μ ≤ 1 := by
              calc _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono (hint (continuous_finsetSum _ fun i _ ↦ by
                    have hci := hc i
                    fun_prop)) (hint continuous_const) hbessel
                _ = 1 := by simp
            gcongr
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · have h1 := hsum (I / 2) (half_pos h0)
    have h2 : 1 / (I / 2) = 2 / I := by field_simp
    rw [h2] at h1
    have h3 : (Fintype.card ι : ℝ) * I / 4 ≤ 1 / I := by
      have : 2 / I = 2 * (1 / I) := by ring
      nlinarith
    rw [le_div_iff₀ h0] at h3
    nlinarith

end Kernel

/-! ### Eigenfunctions of small energy vary slowly -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

/-- **The electric energy of a link has finitely many eigenvalues below every level**, counted with
multiplicity: for every `r`, a finite-dimensional space contains the eigenfunctions of `E²` with
the eigenvalues at most `r`. -/
def IsProperCasimir (T : ι → lieAlgebra D) : Prop :=
  ∀ r : ℝ, ∃ W : Submodule ℂ (Space D), FiniteDimensional ℂ W ∧
    ∀ (t : ℝ) (f : Space D), t ≤ r → casimir T f = (t : ℂ) • f → f ∈ W

/-- **The elements of the group near the identity are exponentials of small generators**
`exp(i Σ_a x_a T_a)` with real `x_a`. -/
def HasSmallLogarithms [TopologicalSpace G] (T : ι → lieAlgebra D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝 (1 : G), ∃ x : ι → ℝ, ∑ a, x a ^ 2 ≤ ε ∧
    ∃ γ, IsOneParameter D (∑ a, (x a : ℂ) • (T a).1) γ ∧ γ 1 = g

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- **An eigenfunction of small energy varies slowly under translations**: if `E² f = t f`,
`‖f‖ = 1`, and `(Σ_a x_a²) t ≤ 1/4`, then `Re ⟨f, Θᴸ_h f⟩ ≥ 1/2` for `h = exp(i Σ_a x_a T_a)`. -/
theorem half_le_haarInner_leftHom [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hT : ∀ a, (T a).1.IsHermitian) (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) {f : Space D}
    (hf : haarInner μ hD hU f f = 1) {t : ℝ} (ht : casimir T f = (t : ℂ) • f) {x : ι → ℝ}
    (hx : (∑ a, x a ^ 2) * t ≤ 1 / 4) {γ : ℝ → G}
    (hγ : IsOneParameter D (∑ a, (x a : ℂ) • (T a).1) γ) :
    1 / 2 ≤ (haarInner μ hD hU f (leftHom D (γ 1) f)).re := by
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have hin : ∀ f f' : Space D, ⟪f, f'⟫_ℂ = haarInner μ hD hU f f' := fun _ _ ↦ rfl
  have hn : ∀ f : Space D, ‖f‖ ^ 2 = (haarInner μ hD hU f f).re := fun f ↦
    (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  have hf1 : ‖f‖ = 1 := by
    have h1 := hn f
    rw [hf, Complex.one_re] at h1
    nlinarith [norm_nonneg f]
  let X : lieAlgebra D := ∑ a, (x a : ℂ) • T a
  have hX : X.1 = ∑ a, (x a : ℂ) • (T a).1 := by
    simp only [X, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [← hX] at hγ
  -- the generator is small on `f`
  have hXf : ‖leftGen D X f‖ ≤ 1 / 2 := by
    have h1 : leftGen D X f = ∑ a, (x a : ℂ) • leftGen D (T a) f := by
      change leftGenₗ D X f = _
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul]; rfl
    have h2 : ∑ a, ‖leftGen D (T a) f‖ ^ 2 = t := by
      have h3 := haarInner_casimir μ hD hU hT h f
      rw [ht, ← hin, inner_smul_right, hin, hf, mul_one] at h3
      have h4 := congrArg Complex.re h3
      rw [Complex.ofReal_re, Complex.re_sum] at h4
      rw [h4]
      exact Finset.sum_congr rfl fun a _ ↦ hn _
    have h3 : ‖leftGen D X f‖ ≤ ∑ a, |x a| * ‖leftGen D (T a) f‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ |x a|)
      fun a ↦ ‖leftGen D (T a) f‖
    simp only [sq_abs] at h4
    rw [h2] at h4
    have h5 : (∑ a, |x a| * ‖leftGen D (T a) f‖) ^ 2 ≤ (1 / 2) ^ 2 := by
      norm_num
      linarith
    exact h3.trans (le_of_sq_le_sq h5 (by norm_num))
  -- the matrix element along the one-parameter group
  have hder : ∀ s, HasDerivAt (fun s ↦ haarInner μ hD hU f (leftHom D (γ s) f))
      (haarInner μ hD hU f (leftHom D (γ s) ((Complex.I • leftGen D X) f))) s := by
    obtain ⟨κ, _, c, c', m, hc, hu, hu'⟩ := (hγ.isFlowGenerator_leftHom X.2 f).map
      ((integral μ hD) ∘ₗ LinearMap.mulLeft ℂ (conj hU f))
    intro s
    have h1 : HasDerivAt (fun s ↦ ∑ k, c k s • m k) (∑ k, c' k s • m k) s :=
      HasDerivAt.fun_sum fun k _ ↦ (hc k s).smul_const (m k)
    have h2 : (fun s ↦ haarInner μ hD hU f (leftHom D (γ s) f)) = fun s ↦ ∑ k, c k s • m k :=
      funext hu
    have h3 : haarInner μ hD hU f (leftHom D (γ s) ((Complex.I • leftGen D X) f)) =
      ∑ k, c' k s • m k := hu' s
    rw [h2, h3]
    exact h1
  have hbound : ∀ s, ‖haarInner μ hD hU f (leftHom D (γ s) ((Complex.I • leftGen D X) f))‖ ≤
      1 / 2 := fun s ↦ by
    rw [← hin]
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖leftHom D (γ s) ((Complex.I • leftGen D X) f)‖ = ‖leftGen D X f‖ := by
      have h2 : ‖leftHom D (γ s) ((Complex.I • leftGen D X) f)‖ ^ 2 =
          ‖(Complex.I • leftGen D X) f‖ ^ 2 := by
        rw [hn, hn, haarInner_leftHom]
      rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2, LinearMap.smul_apply, norm_smul,
        Complex.norm_I, one_mul]
    rw [h1, hf1, one_mul]
    exact hXf
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hder s).hasDerivWithinAt) fun s _ ↦ hbound s
  have h0 : haarInner μ hD hU f (leftHom D (γ 0) f) = 1 := by
    rw [hγ.leftHom_zero, Module.End.one_apply, hf]
  rw [h0] at h1
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [neg_le_of_abs_le h2]

include hD hU in
/-- **The electric energy of a link has finitely many eigenvalues below every level**, for a compact
gauge group whose elements near the identity are exponentials of small generators. -/
theorem HasSmallLogarithms.isProperCasimir (hlog : HasSmallLogarithms T)
    (hT : ∀ a, (T a).1.IsHermitian) (h : ∀ a, ∃ γ, IsOneParameter D (T a).1 γ) :
    IsProperCasimir T := by
  classical
  intro r
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hright : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hT h
  -- a bump function in a neighbourhood of the identity
  set r' := max r 1 with hr'
  have hr0 : 0 < r' := lt_max_of_lt_right one_pos
  have hN := (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually
    (hlog (1 / (4 * r')) (by positivity))
  obtain ⟨N, hNs, hNo, hN1⟩ := mem_nhds_iff.1 hN
  obtain ⟨φ, hφ1, hφ0, -, hφ⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hNo.isClosed_compl
    (Set.disjoint_singleton_left.2 fun h ↦ h hN1)
  have hI : 0 < ∫ x, φ x ∂μ := φ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x ↦ (hφ x).1) (x := 1)
    (by rw [hφ1 rfl]; exact one_ne_zero)
  -- finitely many eigenvalues at most `r`
  have hcard : ∀ s : Finset κ, (∀ k ∈ s, ev k ≤ r) → (s.card : ℝ) ≤ 4 / (∫ x, φ x ∂μ) ^ 2 :=
    fun s hs ↦ by
      rw [le_div_iff₀ (by positivity), ← Fintype.card_coe]
      refine card_mul_sq_integral_le μ (f := fun k : s ↦ (b k).1)
        (fun k ↦ RepFunctions.continuous hD _) (fun i j ↦ ?_) φ.continuous (fun x ↦ (hφ x).1)
        (fun x ↦ (hφ x).2) fun k g hg ↦ ?_
      · rw [← haarInner_eq μ hD hU, hb, basisInner_basis]
        simp only [Subtype.ext_iff]
      · have hgN : g ∈ N := by
          by_contra hg'
          exact hg (hφ0 hg')
        obtain ⟨x, hx, γ, hγ, hγ1⟩ := hNs hgN
        have h1 := half_le_haarInner_leftHom μ hD hU hT h (f := b k) (t := ev k) (x := x)
          (by rw [hb, basisInner_basis, ite_eq_left rfl]) (hev k) (by
            have h2 : ev k ≤ r' := (hs k k.2).trans (le_max_left _ _)
            calc (∑ a, x a ^ 2) * ev k ≤ (∑ a, x a ^ 2) * r' :=
                  mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
              _ ≤ 1 / (4 * r') * r' := mul_le_mul_of_nonneg_right hx hr0.le
              _ = 1 / 4 := by field_simp) hγ
        rw [hγ1, ← star_haarInner, Complex.star_def, Complex.conj_re, haarInner_eq] at h1
        have h2 : ∀ y, (leftHom D g⁻¹ (b k)).1 y = (b k).1 (g * y) := fun y ↦ by
          rw [leftHom_apply, leftTranslate_apply, inv_inv]
        simpa only [h2] using h1
  have hfin : {k | ev k ≤ r}.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hsc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊4 / (∫ x, φ x ∂μ) ^ 2⌋₊ + 1)
    have h1 := hcard s fun k hk ↦ hs hk
    rw [hsc] at h1
    push_cast at h1
    exact absurd h1 (not_le.2 (Nat.lt_floor_add_one _))
  refine ⟨Submodule.span ℂ (b '' {k | ev k ≤ r}), FiniteDimensional.span_of_finite ℂ
    (hfin.image b), fun t f ht hf ↦ b.mem_span_image.2 fun k hk ↦ ?_⟩
  have h1 := repr_apply_of_eigenbasis b hev f k
  rw [hf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := mul_right_cancel₀ (Finsupp.mem_support_iff.1 hk) h1
  change ev k ≤ r
  rwa [← Complex.ofReal_injective h2]

/-! ### The special unitary groups -/

open scoped Matrix.Norms.L2Operator in
/-- **The elements of `SU(N)` near the identity are exponentials of small generators**: the
logarithm of a unitary matrix is continuous near the identity, and its trace, a multiple of `2πi`,
vanishes there. -/
theorem hasSmallLogarithms_specialUnitary [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hTb : IsColourBasis T)
    (hT : ∀ a, (T a).1.IsHermitian) : HasSmallLogarithms T := by
  intro ε hε
  let u : specialUnitaryGroup n ℂ → unitary (Matrix n n ℂ) := fun g ↦
    ⟨g.1, specialUnitaryHom_mem_unitaryGroup g⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  have hu1 : u 1 = 1 := rfl
  let X : specialUnitaryGroup n ℂ → Matrix n n ℂ := fun g ↦ (Unitary.argSelfAdjoint (u g)).1
  have hball : Metric.ball (1 : unitary (Matrix n n ℂ)) 2 ∈ 𝓝 (u 1) :=
    hu1 ▸ Metric.ball_mem_nhds _ two_pos
  have hX : ContinuousAt X 1 := continuous_subtype_val.continuousAt.comp
    ((Unitary.continuousOn_argSelfAdjoint.continuousAt hball).comp hu.continuousAt)
  have hX1 : X 1 = 0 := by
    have h1 : ‖Unitary.argSelfAdjoint (1 : unitary (Matrix n n ℂ))‖ = 0 := by
      rw [Unitary.norm_argSelfAdjoint (by simp)]
      simp
    change ((Unitary.argSelfAdjoint (u 1)).1 : Matrix n n ℂ) = 0
    rw [hu1, norm_eq_zero.1 h1]
    rfl
  let x : specialUnitaryGroup n ℂ → ι → ℝ := fun g a ↦ (2 * (X g * (T a).1).trace).re
  have h1 : ∀ᶠ g in 𝓝 1, ‖(X g).trace‖ < 2 * Real.pi := by
    have h2 : ContinuousAt (fun g ↦ ‖(X g).trace‖) 1 :=
      ((continuous_id.matrix_trace.continuousAt).comp hX).norm
    refine h2.eventually_lt_const ?_
    simpa [hX1] using Real.pi_pos
  have h2 : ∀ᶠ g in 𝓝 1, ∑ a, x g a ^ 2 < ε := by
    have h3 : ContinuousAt (fun g ↦ ∑ a, x g a ^ 2) 1 := by
      have h4 : Continuous fun Y : Matrix n n ℂ ↦ ∑ a, (2 * (Y * (T a).1).trace).re ^ 2 :=
        continuous_finsetSum _ fun a _ ↦ (Complex.continuous_re.comp (continuous_const.mul
          (continuous_id.matrix_mul continuous_const).matrix_trace)).pow 2
      exact h4.continuousAt.comp hX
    refine h3.eventually_lt_const ?_
    simpa [x, hX1] using hε
  filter_upwards [h1, h2, hu.continuousAt hball] with g hg1 hg2 hg3
  have hXh : (X g).IsHermitian := (Unitary.argSelfAdjoint (u g)).2
  have hexp : NormedSpace.exp (Complex.I • X g) = g.1 := by
    have h3 := congrArg Subtype.val (expUnitary_argSelfAdjoint (u := u g) (by
      rwa [Set.mem_preimage, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hg3))
    rwa [selfAdjoint.expUnitary_coe] at h3
  have hexp' : NormedSpace.exp (((1 : ℝ) * Complex.I : ℂ) • X g) = g.1 := by
    rw [Complex.ofReal_one, one_mul, hexp]
  -- the trace vanishes
  have htr : (X g).trace = 0 := by
    obtain ⟨V, θ, hV, hV', hθ⟩ := hXh.exists_eq_ofEigen
    have h3 := (mem_specialUnitaryGroup_iff.1 g.2).2
    rw [← hexp', hθ, det_exp_ofEigen hV', Complex.ofReal_one, one_mul,
      Complex.exp_eq_one_iff] at h3
    obtain ⟨k, hk⟩ := h3
    have h4 : (X g).trace = k * (2 * Real.pi) := by
      rw [hθ, trace_ofEigen hV]
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      ring
    have h5 : k = 0 := by
      rw [h4, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le] at hg1
      have h6 : |(k : ℝ)| < 1 := by
        by_contra! h7
        nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, h5]
    simp
  have hreal : ∀ a, (x g a : ℂ) = 2 * (X g * (T a).1).trace := fun a ↦ by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [map_mul, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, (hT a).eq, hXh.eq,
      trace_mul_comm]
    simp
  obtain ⟨γ, hγ⟩ := exists_isOneParameter_specialUnitary hXh htr
  have hsum : X g = ∑ a, (x g a : ℂ) • (T a).1 := by
    have h3 := congrArg Subtype.val (hTb.eq_sum ⟨X g, (mem_lieAlgebra_specialUnitary _).2 htr⟩)
    simp only [hreal]
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h3
  refine ⟨x g, hg2.le, γ, hsum ▸ hγ, Subtype.ext ?_⟩
  exact (hγ.apply 1).trans hexp'

/-- **The electric energy of an `SU(N)` link has finitely many eigenvalues below every level**,
counted with multiplicity. -/
theorem isProperCasimir_specialUnitary [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hTb : IsColourBasis T) : IsProperCasimir T := by
  let _ : MeasurableSpace (specialUnitaryGroup n ℂ) := borel _
  have : BorelSpace (specialUnitaryGroup n ℂ) := ⟨rfl⟩
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis_specialUnitary (n := n)
  have h := (hasSmallLogarithms_specialUnitary hT' hTh).isProperCasimir
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hTh fun a ↦
      exists_isOneParameter_specialUnitary (hTh a) ((mem_lieAlgebra_specialUnitary _).1 (T' a).2)
  rw [IsProperCasimir] at h ⊢
  rwa [casimir_eq_casimir hTb hT'] at h

end RepFunctions

end LGT

end
