/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawElectric
import LGTLean.Models.YangMills.PositiveWaves
import LGTLean.Reduction.GaussianShift

/-!
# Links of a gauge group that contains all phases

Let the matrices of the gauge group contain the phases `e^{i θ} 1`, as for `U(1)` and `U(N)`. The
electric field `Q` of the generator `1` is the abelian flux of a link. A basis `b` of the functions
of a link is *charged* (`LGT.YangMills.IsChargedBasis`) if `Q b_k = q_k b_k` and the translation by
the phase `e^{i θ}` multiplies `b_k` by `e^{i θ q_k}`.

* `Σ_a (E_a - τ y_a Q)² = E² - (2 τ - τ² |y|²) Q²` for `1 = Σ_a y_a T_a`
  (`LGT.YangMills.IsChargedBasis.casimir_shift`). So `E² ≥ Q² / |y|²`.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*}

/-- **A basis of functions of definite abelian flux** of a link: `Q b_k = q_k b_k` for the electric
field `Q` of the generator `1`, and the translation by the phase `z θ` multiplies `b_k` by
`e^{i θ q_k}`. -/
structure IsChargedBasis (b : Module.Basis κ ℂ (Space D)) (Q : lieAlgebra D) (z : ℝ → G)
    (q : κ → ℝ) : Prop where
  /-- The generator is the unit matrix. -/
  one : Q.val = 1
  /-- The matrices of the phases. -/
  phase : ∀ θ, D (z θ) = Complex.exp ((θ : ℂ) * Complex.I) • 1
  /-- The basis functions have a definite abelian flux. -/
  gen : ∀ k, leftGen D Q (b k) = (q k : ℂ) • b k
  /-- The translations by the phases. -/
  left : ∀ θ k, leftHom D (z θ) (b k) = Complex.exp ((θ * q k : ℝ) * Complex.I) • b k

namespace IsChargedBasis

variable {b : Module.Basis κ ℂ (Space D)} {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ}
  (h : IsChargedBasis b Q z q)

include h

/-- The abelian flux commutes with the electric fields. -/
theorem commute_gen (X : lieAlgebra D) (f : Space D) :
    leftGen D X (leftGen D Q f) = leftGen D Q (leftGen D X f) := by
  have h1 : ⁅X, Q⁆ = 0 := Subtype.ext (by
    change X.val * Q.val - Q.val * X.val = 0
    rw [h.one, mul_one, one_mul, sub_self])
  have h2 := leftGen_lie X Q
  rw [h1] at h2
  have h3 := LinearMap.congr_fun h2 f
  have h4 : leftGen D (0 : lieAlgebra D) = 0 := by rw [← leftGenₗ_apply, map_zero]
  rw [h4] at h3
  simp only [LinearMap.zero_apply, LinearMap.sub_apply, mul_apply_eq_comp] at h3
  exact sub_eq_zero.1 h3

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {y : ι → ℝ}

/-- **Completing the square**: `Σ_a (E_a - τ y_a Q)² = E² - (2 τ - τ² |y|²) Q²` on the basis
functions, for `1 = Σ_a y_a T_a`. -/
theorem casimir_shift (hy : Q = ∑ a, (y a : ℂ) • T a) {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (τ : ℝ) (k : κ) :
    casimir (fun a ↦ T a - ((τ * y a : ℝ) : ℂ) • Q) (b k) =
      ((ev k - (2 * τ - τ ^ 2 * ∑ a, y a ^ 2) * q k ^ 2 : ℝ) : ℂ) • b k := by
  have hsub : ∀ a f, leftGen D (T a - ((τ * y a : ℝ) : ℂ) • Q) f =
      leftGen D (T a) f - ((τ * y a : ℝ) : ℂ) • leftGen D Q f := fun a f ↦ by
    rw [← leftGenₗ_apply, map_sub, map_smul]
    rfl
  have hQ : ∑ a, (y a : ℂ) • leftGen D (T a) (b k) = (q k : ℂ) • b k := by
    rw [← h.gen]
    conv_rhs => rw [hy, ← leftGenₗ_apply, map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul]; rfl
  have hterm : ∀ a, leftGen D (T a - ((τ * y a : ℝ) : ℂ) • Q)
      (leftGen D (T a - ((τ * y a : ℝ) : ℂ) • Q) (b k)) =
        leftGen D (T a) (leftGen D (T a) (b k)) -
          (2 * τ * q k : ℂ) • ((y a : ℂ) • leftGen D (T a) (b k)) +
          ((τ ^ 2 * y a ^ 2 * q k ^ 2 : ℝ) : ℂ) • b k := fun a ↦ by
    have h1 : leftGen D Q (leftGen D (T a) (b k)) = (q k : ℂ) • leftGen D (T a) (b k) := by
      rw [← h.commute_gen, h.gen, map_smul]
    rw [hsub, hsub, map_sub, map_sub, map_smul, map_smul, h1, h.gen, map_smul, map_smul, h.gen]
    push_cast
    module
  rw [casimir_apply, Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← casimir_apply, hev, ← Finset.smul_sum, hQ, ← Finset.sum_smul,
    ← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  push_cast
  module

/-- The coefficients of the unit matrix are real. -/
theorem exists_real_coeff [DecidableEq ι] (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) : ∃ y : ι → ℝ, Q = ∑ a, (y a : ℂ) • T a := by
  refine ⟨fun a ↦ 2 * (T a).val.trace.re, ?_⟩
  conv_lhs => rw [hT.eq_sum Q]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (T a).val.trace = ((T a).val.trace.re : ℂ) := by
    refine Complex.ext rfl ?_
    have h2 : star (T a).val.trace = (T a).val.trace := by
      rw [← trace_conjTranspose, (hTh a).eq]
    have h3 := congrArg Complex.im h2
    rw [Complex.star_def, Complex.conj_im] at h3
    rw [Complex.ofReal_im]
    linarith
  rw [h.one, one_mul, h1]
  push_cast
  rfl

theorem isHermitian_shift (hTh : ∀ a, (T a).val.IsHermitian) (r : ι → ℝ) (a : ι) :
    (T a - (r a : ℂ) • Q).val.IsHermitian := by
  change ((T a).val - (r a : ℂ) • Q.val).IsHermitian
  rw [h.one]
  refine (hTh a).sub ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The electric energy is at least the energy of the abelian flux**: `q_k² ≤ |y|² ev_k`. -/
theorem sq_le (hb : IsLinkBasis μ hD hU T b ev o c) (hTh : ∀ a, (T a).val.IsHermitian)
    (hy : Q = ∑ a, (y a : ℂ) • T a) (hY : 0 < ∑ a, y a ^ 2) (k : κ) :
    q k ^ 2 ≤ (∑ a, y a ^ 2) * ev k := by
  classical
  set Y := ∑ a, y a ^ 2 with hYdef
  have h1 := haarInner_casimir_nonneg μ hD hU
    (h.isHermitian_shift hTh fun a ↦ Y⁻¹ * y a) (b k)
  rw [h.casimir_shift hy hb.casimir_eq, hb.haarInner_eq, map_smul, basisInner_basis,
    ite_eq_left rfl, smul_eq_mul, mul_one, Complex.ofReal_re, ← hYdef] at h1
  have h2 : 2 * Y⁻¹ - Y⁻¹ ^ 2 * Y = Y⁻¹ := by
    field_simp
    ring
  rw [h2, sub_nonneg, inv_mul_le_iff₀ hY] at h1
  exact h1

/-- **The electric energy without a part of the energy of the abelian flux** has the same link
  basis:
`E² - 3 Q² / (4 |y|²) ≥ E² / 4`. -/
theorem isLinkBasis_shift (hb : IsLinkBasis μ hD hU T b ev o c)
    (hTh : ∀ a, (T a).val.IsHermitian) (hy : Q = ∑ a, (y a : ℂ) • T a)
    (hY : 0 < ∑ a, y a ^ 2) :
    IsLinkBasis μ hD hU (fun a ↦ T a - (((2 * ∑ a, y a ^ 2)⁻¹ * y a : ℝ) : ℂ) • Q) b
      (fun k ↦ ev k - 3 / (4 * ∑ a, y a ^ 2) * q k ^ 2) o (c / 4) ∧
    ∀ k, ev k ≤ 4 * (ev k - 3 / (4 * ∑ a, y a ^ 2) * q k ^ 2) := by
  set Y := ∑ a, y a ^ 2 with hYdef
  have hle : ∀ k, ev k ≤ 4 * (ev k - 3 / (4 * Y) * q k ^ 2) := fun k ↦ by
    have h1 := h.sq_le hb hTh hy hY k
    have h2 : 3 / (4 * Y) * q k ^ 2 ≤ 3 / 4 * ev k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have ho : q o = 0 := by
    have h1 := h.sq_le hb hTh hy hY o
    rw [hb.ev_vacuum, mul_zero] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  refine ⟨⟨hb.haarInner_eq, fun k ↦ ?_, hb.vacuum, by rw [hb.ev_vacuum, ho]; ring, fun k hk ↦ ?_,
    fun r ↦ (hb.finite (4 * r)).subset fun k hk ↦ (hle k).trans
      (mul_le_mul_of_nonneg_left hk (by norm_num))⟩, hle⟩
  · rw [h.casimir_shift hy hb.casimir_eq, ← hYdef]
    congr 4
    field_simp
    ring
  · have h1 := hle k
    have h2 := hb.le_ev k hk
    linarith

end IsChargedBasis

/-! ### The operators in `L²` -/

section Operators

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V V' E : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E]
  [DecidableEq E] {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}

omit [DecidableEq V] [DecidableEq E] in
/-- The wave functions of the basis states are products over the links. -/
theorem wave_configBasis (k : E → κ) (u : E → G) :
    wave (configBasis b V E k) u = ∏ e, (b (k e)).val (u e) := by
  rw [configBasis_apply, pureBasis, productBasis_apply, wave_eq, value_tmul_tprod, map_smul]
  have h1 : (fun v : V ↦ noMatterBasis V v ((default : V → Unit) v)) = fun _ ↦ (1 : ℂ) :=
    funext fun v ↦ by simp [noMatterBasis]
  rw [h1, scalar_tprod_one, smul_eq_mul, mul_one]

omit [μ.IsMulLeftInvariant] [DecidableEq V] [DecidableEq V'] [DecidableEq E] in
/-- The identification of the states with `L²(G^E)` does not depend on the vertices. -/
theorem waveIso_vertices (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) :
    ∀ ψ, J (toL2 (configBasis b V' E) ψ) = waveLp V' E μ hD ψ := by
  classical
  have h1 : (J.toLinearEquiv.toLinearMap ∘ₗ toL2 (configBasis b V' E)) = waveLp V' E μ hD :=
    (configBasis b V' E).ext fun k ↦ by
      change J (toL2 (configBasis b V' E) (configBasis b V' E k)) = _
      rw [toL2_basis_eq_ketL2, ← toL2_basis_eq_ketL2 (b := configBasis b V E), hJ]
      refine Lp.ext ?_
      filter_upwards [coeFn_waveLp (μ := μ) hD (configBasis b V E k),
        coeFn_waveLp (μ := μ) hD (configBasis b V' E k)] with u h2 h3
      rw [h2, h3, wave_configBasis, wave_configBasis]
  exact LinearMap.congr_fun h1

omit [DecidableEq E] [Fintype E] in
/-- An operator with the basis states as eigenvectors is diagonal. -/
theorem clm_apply_eq_mul {A : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} {m : (E → κ) → ℂ}
    (hA : ∀ y, A (ketL2 y) y = m y) (hA' : ∀ x y, x ≠ y → A (ketL2 y) x = 0) (f : ConfigL2 E κ) (x :
    E → κ) :
    A f x = m x * f x := by
  classical
  have h1 := ((hasSum_smul_ketL2 f).mapL A).mapL (lp.evalCLM ℂ (fun _ : E → κ ↦ ℂ) 2 x)
  have h2 : ∀ y, lp.evalCLM ℂ (fun _ : E → κ ↦ ℂ) 2 x (A (f y • ketL2 y)) =
      if y = x then m x * f x else 0 := fun y ↦ by
    rw [map_smul, map_smul]
    change f y * A (ketL2 y) x = _
    by_cases hxy : y = x
    · subst hxy
      rw [hA, ite_eq_left rfl, mul_comm]
    · rw [hA' _ _ (Ne.symm hxy), ite_eq_right hxy, mul_zero]
  simp only [h2] at h1
  exact (h1.unique (hasSum_ite_eq x _))

variable (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ)
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hJ hb

/-- **Multiplying a link variable by a phase preserves the functions that are not negative.** -/
theorem phase_mem_posCone {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ} (h : IsChargedBasis b Q z q)
    (e : E) (θ : ℝ) (f f' : ConfigL2 E κ) (hf : f ∈ posCone J)
    (hf' : ∀ x, f' x = Complex.exp ((θ * q (x e) : ℝ) * Complex.I) * f x) : f' ∈ posCone J := by
  classical
  -- a lattice with one end of its own for every link
  set Λ : Lattice (Option E) E := ⟨some, fun _ ↦ none⟩ with hΛ
  set g : Option E → G := fun v ↦ if v = some e then z θ else 1 with hg
  have h1 := hb.gauge_mem_posCone (Λ := Λ) (waveIso_vertices (V' := Option E) hJ) g hf
  have h2 : ∀ x, linksGaugeL2 b Λ g f x = Complex.exp ((θ * q (x e) : ℝ) * Complex.I) * f x := by
    have h3 : ∀ (y : E → κ) e', b.repr ((leftHom D (g (Λ.src e')) * rightHom D (g (Λ.dst e')))
        (b (y e'))) = (if e' = e then Complex.exp ((θ * q (y e) : ℝ) * Complex.I) else 1) •
          Finsupp.single (y e') 1 := fun y e' ↦ by
      have h4 : g (Λ.dst e') = 1 := ite_eq_right (by simp [hΛ])
      rw [h4, map_one, mul_one]
      by_cases he : e' = e
      · subst he
        have h5 : g (Λ.src e') = z θ := ite_eq_left rfl
        rw [h5, h.left, map_smul, Module.Basis.repr_self, ite_eq_left rfl]
      · have h5 : g (Λ.src e') = 1 := ite_eq_right (by simpa [hΛ] using he)
        rw [h5, map_one, ite_eq_right he, one_smul]
        change b.repr (b (y e')) = _
        rw [Module.Basis.repr_self]
    refine clm_apply_eq_mul (m := fun x ↦ Complex.exp ((θ * q (x e) : ℝ) * Complex.I))
      (fun y ↦ ?_) (fun x y hxy ↦ ?_) f
    · rw [linksGaugeL2_ketL2 hb]
      simp only [h3, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [Finset.prod_ite_eq' Finset.univ e, ite_eq_left (Finset.mem_univ e)]
    · obtain ⟨e', he'⟩ := Function.ne_iff.1 hxy
      rw [linksGaugeL2_ketL2 hb]
      refine Finset.prod_eq_zero (Finset.mem_univ e') ?_
      rw [h3, Finsupp.smul_apply, Finsupp.single_eq_of_ne he', smul_zero]
  have h3 : f' = linksGaugeL2 b Λ g f := lp.ext (funext fun x ↦ by rw [hf', h2])
  rw [h3]
  exact h1

/-- **The modulus of a function has no larger electric energy**, for any family of Hermitian
generators: the version of `LGT.YangMills.IsLinkBasis.hasModulus` without a magnetic term. -/
theorem hasModulus_of_isHermitian (v₀ : V) (hTh : ∀ a, (T a).val.IsHermitian) {a : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) : HasModulus (posCone J) (fun k ↦ ∑ e, a e * ev (k e)) 0 :=
  fun φ hφ ε hε ↦ by
  classical
  obtain ⟨x, rfl⟩ := exists_toL2_eq (J := configBasis b V E) hφ
  set Λ : Lattice V E := ⟨fun _ ↦ v₀, fun _ ↦ v₀⟩ with hΛ
  obtain ⟨f, hf, -, hf1, hf2⟩ := exists_diamagnetic (Λ := Λ) (P := Empty) μ hU T hTh
    Empty.elim (fun p ↦ p.elim) hD ha x hε
  have hin : ∀ y y', latticeInner (noMatterBasis V) μ y y' =
      basisInner (configBasis b V E) y y' := fun y y' ↦ by
      rw [basisInner_configBasis, pureBasis,
        ← latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb.haarInner_eq]
  have hw0 : ∀ᵐ u ∂(Measure.pi fun _ : E ↦ μ), ∃ r : ℝ, ‖J (toL2 (configBasis b V E) x) u‖ ≤ r ∧
      J (toL2 (configBasis b V E) f) u = r := by
    rw [hJ, hJ]
    filter_upwards [coeFn_waveLp (μ := μ) hD x, coeFn_waveLp (μ := μ) hD f] with u h1 h2
    rw [h1, h2]
    exact hf u
  have hfin : (Function.support (toL2 (configBasis b V E) f)).Finite :=
    ((configBasis b V E).repr f).support.finite_toSet.subset fun k hk ↦ by
      simpa [toL2_apply] using hk
  have hS : (∑ p : Empty, hb.magneticOperator ((Empty.elim : Empty → ℂ) p)
      ((fun p : Empty ↦ (p.elim : Σ x : V, Λ.Path x x)) p).2.steps) = 0 := Finset.sum_empty
  refine ⟨toL2 (configBasis b V E) f, mem_posCone_iff.2 ?_, _,
    (LocalCutoff.summable_diag hfin _).hasSum, ?_, ?_, fun g hg ↦ ?_⟩
  · filter_upwards [hw0] with u ⟨r, h1, h2⟩
    rw [h2]
    exact_mod_cast (norm_nonneg _).trans h1
  · rw [norm_sq_toL2, norm_sq_toL2, ← hin, ← hin]
    exact hf1
  · have h1 := hb.energyForm_toL2_coupling Λ a (Empty.elim : Empty → ℂ) fun p ↦ p.elim
    simp only [LocalCutoff.energyForm] at h1
    rw [hS] at h1
    rw [h1, h1, ← basisInner_configBasis, ← hin, ← hin]
    exact hf2
  · rw [← J.inner_map_map, ← J.inner_map_map g, L2.inner_def, L2.inner_def]
    have h1 : ∀ y : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ), Integrable (fun u ↦ ⟪J g u, y u⟫_ℂ)
      (Measure.pi fun _ : E ↦ μ) := fun y ↦ L2.integrable_inner (𝕜 := ℂ) (J g) y
    have h2 : ∀ y : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
        (∫ u, ⟪J g u, y u⟫_ℂ ∂(Measure.pi fun _ : E ↦ μ)).re =
          ∫ u, (⟪J g u, y u⟫_ℂ).re ∂(Measure.pi fun _ : E ↦ μ) := fun y ↦
      (integral_re (h1 y)).symm
    rw [h2, h2]
    refine integral_mono_ae (h1 _).re (h1 _).re ?_
    filter_upwards [hw0, mem_posCone_iff.1 hg] with u ⟨r, h3, h4⟩ h5
    obtain ⟨h6, h7⟩ := Complex.le_def.1 h5
    rw [Complex.zero_re] at h6
    rw [Complex.zero_im] at h7
    change (⟪J g u, _⟫_ℂ).re ≤ (⟪J g u, _⟫_ℂ).re
    rw [h4, RCLike.inner_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, ← h7, Complex.ofReal_re]
    simp only [neg_zero, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans h3) h6

/-- **The semigroup of the electric energy preserves the functions that are not negative**, for any
family of Hermitian generators with a finite partition function. -/
theorem exp_mem_posCone (v₀ : V) (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, 0 ≤ ev k)
  {a : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) {s : ℝ} (hs : 0 < s)
    (hsum : ∀ e, Summable fun k ↦ Real.exp (-(s * (a e * ev k)))) (f f' : ConfigL2 E κ)
    (hf : f ∈ posCone J)
    (hf' : ∀ x, f' x = ((Real.exp (-(s * ∑ e, a e * ev (x e))) : ℝ) : ℂ) * f x) :
    f' ∈ posCone J := by
  classical
  have hu : ∀ x : E → κ, 0 ≤ ∑ e, a e * ev (x e) := fun x ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev _)
  have h1 : Summable fun x : E → κ ↦ Real.exp (-(s * ∑ e, a e * ev (x e))) :=
    summable_exp_neg_sum (β := s) (u := fun e k ↦ a e * ev k) hsum
  have hz : 0 < ∑' x : E → κ, Real.exp (-(s * ∑ e, a e * ev (x e))) :=
    h1.tsum_pos (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ o) (Real.exp_pos _)
  have hth : IsThermalFamily (fun x : E → κ ↦ ∑ e, a e * ev (x e)) 0 s
      (fun x : E → κ ↦ ketL2 x) (fun x ↦ ∑ e, a e * ev (x e))
      (fun x ↦ Real.exp (-(s * ∑ e, a e * ev (x e))) /
        ∑' x : E → κ, Real.exp (-(s * ∑ e, a e * ev (x e))))
      (∑' x : E → κ, Real.exp (-(s * ∑ e, a e * ev (x e)))) := by
    refine ⟨orthonormal_ketL2, fun k x ↦ ?_, hz, fun _ ↦ rfl, ?_⟩
    · change _ + (0 : ℂ) = _
      rw [ketL2_apply, add_zero]
      by_cases hx : x = k
      · rw [hx]
      · rw [ite_eq_right hx, mul_zero, mul_zero]
    · have h2 := h1.hasSum.div_const (∑' x : E → κ, Real.exp (-(s * ∑ e, a e * ev (x e))))
      rwa [div_self hz.ne'] at h2
  obtain ⟨v, hv⟩ := hth.exists_hilbertBasis fun x ↦ by
    simp only [inner_ketL2]
    exact FluxTail.hasSum_norm_sq x
  have h2 := (hasModulus_of_isHermitian hJ hb v₀ hTh ha).exp_mem isClosed_posCone hth hu
    (.zero _) hv hu hs hf
  have h3 : f' = expOp v hu hs.le f := lp.ext (funext fun x ↦ by
    have h4 := repr_specOp v (abs_exp_neg_le hu hs.le) f x
    rw [v.repr_apply_apply, v.repr_apply_apply, hv, inner_ketL2, inner_ketL2] at h4
    rw [hf']
    exact h4.symm)
  rw [h3]
  exact h2

end Operators

/-! ### The domination of the shifted theory -/

omit [Fintype n] [DecidableEq n] in
/-- A set with finitely many elements below every level is countable. -/
theorem countable_of_finite_levels {ev : κ → ℝ} (h : ∀ r, {k | ev k ≤ r}.Finite) :
    Countable κ := by
  have h1 : (Set.univ : Set κ) = ⋃ m : ℕ, {k | ev k ≤ m} := (Set.eq_univ_of_forall fun k ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge (ev k)
    exact Set.mem_iUnion.2 ⟨m, hm⟩).symm
  exact Set.countable_univ_iff.1 (h1 ▸ Set.countable_iUnion fun m ↦ (h m).countable)

section Shift

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {hb : IsLinkBasis μ hD hU T b ev o c₀} {V E P η η' : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ}
  {lam p : η → ℝ} {z₁ : ℝ} {ψ' : η' → ConfigL2 E κ} {lam' p' : η' → ℝ} {z₂ : ℝ}

/-- The electric energy as a sum of a positive part and the energy of the abelian fluxes. -/
theorem sum_energy_eq (a c : E → ℝ) (ev q : κ → ℝ) (Y : ℝ) (x : E → κ) :
    ∑ e, (a e * ev (x e) + 3 * a e / (4 * Y) * ((q (x e) - c e) ^ 2 - q (x e) ^ 2)) =
      ∑ e, a e * (ev (x e) - 3 / (4 * Y) * q (x e) ^ 2) +
        ∑ e, 3 * a e / (4 * Y) * (q (x e) - c e) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- The resolvents of the electric energies with and without a shift. -/
theorem dominated_resolvent_shift {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) (v₀ : V)
    (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)
    {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ} (hq : IsChargedBasis b Q z q) {y : ι → ℝ}
    (hy : Q = ∑ i, (y i : ℂ) • T i) {Y : ℝ} (hYy : Y = ∑ i, y i ^ 2) (hY : 0 < Y)
    (ha : ∀ e, 0 < a e) (c : E → ℝ) (C r : ℝ) (hC : 0 ≤ C) (hr : 0 < r) (f g f' g' : ConfigL2 E κ)
    (h : Dominated J f g)
    (hf' : ∀ x, f' x = ((1 + r * (∑ e, a e * (ev (x e) - 3 / (4 * Y) * q (x e) ^ 2) +
      ∑ e, 3 * a e / (4 * Y) * (q (x e) - c e) ^ 2 + C))⁻¹ : ℝ) * f x)
    (hg' : ∀ x, g' x = ((1 + r * (∑ e, a e * (ev (x e) - 3 / (4 * Y) * q (x e) ^ 2) +
      ∑ e, 3 * a e / (4 * Y) * q (x e) ^ 2 + C))⁻¹ : ℝ) * g x) : Dominated J f' g' := by
  have hκ : Countable κ := countable_of_finite_levels hb.finite
  subst hYy
  obtain ⟨hb', hle⟩ := hq.isLinkBasis_shift hb hTh hy hY
  have hev0 := hb.ev_nonneg_of_isColourBasis hT
  have hev0' : ∀ k, 0 ≤ ev k - 3 / (4 * ∑ i, y i ^ 2) * q k ^ 2 := fun k ↦ by
    linarith [hle k, hev0 k]
  refine dominated_resolvent_of_phases (fun e (x : E → κ) ↦ q (x e))
    (fun e ↦ div_nonneg (by linarith [ha e]) (by positivity)) c
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev0' _))
    (fun s hs f f' hf hf' ↦ ?_) (fun e θ f f' hf hf' ↦ phase_mem_posCone hJ hb hq e θ f f' hf hf')
    C r hC hr f g f' g' h hf' hg'
  refine exp_mem_posCone hJ hb' v₀ (hq.isHermitian_shift hTh _) hev0' (fun e ↦ (ha e).le) hs
    (fun e ↦ ?_) f f' hf hf'
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ Real.exp_le_exp.2 ?_)
    (summable_exp_ev hb hT (s := s * a e / 4) (by have := ha e; positivity))
  have h1 := mul_le_mul_of_nonneg_left (hle k) (mul_pos hs (ha e)).le
  linarith

/-- A constant minus the magnetic term preserves the domination. -/
theorem dominated_magnetic {J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) :
    ∃ M : ℝ, ‖∑ i, hb.magneticOperator (β i) (plaq i).2.steps‖ ≤ M ∧
      ∀ f g, Dominated J f g →
        Dominated J ((M : ℂ) • f - (∑ i, hb.magneticOperator (β i) (plaq i).2.steps) f)
          ((M : ℂ) • g - (∑ i, hb.magneticOperator (β i) (plaq i).2.steps) g) := by
  set S := ∑ i, hb.magneticOperator (β i) (plaq i).2.steps with hS
  refine ⟨‖S‖ + magneticBound (n := n) (0 - β), le_add_of_nonneg_right (magneticBound_nonneg _),
    fun f g hfg ↦ hfg.map_of_posCone (P := ((‖S‖ + magneticBound (n := n) (0 - β) : ℝ) : ℂ) •
      LinearMap.id - (S : ConfigL2 E κ →ₗ[ℂ] ConfigL2 E κ)) fun x hx ↦ ?_⟩
  have h1 := hb.magnetic_mem_posCone hJ β plaq 0 hx
  have h2 : ∑ p, hb.magneticOperator ((0 : P → ℂ) p) (plaq p).2.steps = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [IsLinkBasis.magneticOperator]
  rw [h2, ← hS] at h1
  have h3 := add_mem_posCone (smul_mem_posCone (norm_nonneg S) hx) h1
  convert h3 using 1
  change _ - S x = _ + ((0 - S x) + _)
  change ((‖S‖ + magneticBound (n := n) (0 - β) : ℝ) : ℂ) • x - S x = _
  push_cast
  module

/-- **The theory with shifted abelian fluxes is dominated by the theory without a shift.** Let
`1 = Σ_a y_a T_a`, `Y = |y|²`, let `H = Σ_e a_e E_e² + V` with any magnetic term `V`, and let

`H' = H + Σ_e (3 a_e / (4 Y)) ((Q_e - c_e)² - Q_e²)`

with real numbers `c_e`. Then `|Tr (e^{-β₀ H'} Γ(g))| ≤ Tr (e^{-β₀ H} Γ(g))` for every gauge
transformation `g`. -/
theorem IsPureThermal.norm_twistedPartition_shift_le (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z₁)
    (v₀ : V) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)
    (hinj : Function.Injective D) {Q : lieAlgebra D} {z : ℝ → G} {q : κ → ℝ}
    (hq : IsChargedBasis b Q z q) {y : ι → ℝ} (hy : Q = ∑ i, (y i : ℂ) • T i) {Y : ℝ}
    (hYy : Y = ∑ i, y i ^ 2) (hY : 0 < Y) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀) (c : E → ℝ)
    (h' : IsThermalFamily (fun x : E → κ ↦ ∑ e, (a e * ev (x e) +
      3 * a e / (4 * Y) * ((q (x e) - c e) ^ 2 - q (x e) ^ 2)))
      (∑ i, hb.magneticOperator (β i) (plaq i).2.steps) β₀ ψ' lam' p' z₂)
    (hψ' : ∀ x, HasSum (fun k ↦ ‖⟪ψ' k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (g : V → G) :
    ‖twistedPartition β₀ ψ' lam' (linksGaugeL2 b Λ g)‖ ≤ (loopPartition b Λ β₀ ψ lam g).re := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  obtain ⟨M, hM, hMd⟩ := dominated_magnetic hb hJ plaq β
  have hev0 := hb.ev_nonneg_of_isColourBasis hT
  have hle : ∀ k, 0 ≤ ev k - 3 / (4 * Y) * q k ^ 2 := fun k ↦ by
    subst hYy
    linarith [(hq.isLinkBasis_shift hb hTh hy hY).2 k, hev0 k]
  have hu : ∀ x : E → κ, ∑ e, a e * ev (x e) =
      ∑ e, a e * (ev (x e) - 3 / (4 * Y) * q (x e) ^ 2) + ∑ e, 3 * a e / (4 * Y) * q (x e) ^ 2 :=
    fun x ↦ by simpa using sum_energy_eq a 0 ev q Y x
  have hu0 : ∀ x : E → κ, 0 ≤ ∑ e, a e * ev (x e) := fun x ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev0 _)
  have hu0' : ∀ x : E → κ, 0 ≤ ∑ e, (a e * ev (x e) +
      3 * a e / (4 * Y) * ((q (x e) - c e) ^ 2 - q (x e) ^ 2)) := fun x ↦ by
    rw [sum_energy_eq]
    exact add_nonneg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hle _))
      (Finset.sum_nonneg fun e _ ↦ mul_nonneg
        (div_nonneg (by linarith [ha e]) (by positivity)) (sq_nonneg _))
  refine IsThermalFamily.norm_twistedPartition_le_of_dominated h.thermal h' h.complete hψ'
    hβ₀ hu0 hu0' hM (fun C r hC hr f g f' g' hfg hf' hg' ↦ ?_) hMd
    fun f f' hff ↦ hff.map_of_posCone (P := (linksGaugeL2 b Λ g : ConfigL2 E κ →ₗ[ℂ] ConfigL2 E κ))
      fun x hx ↦ hb.gauge_mem_posCone hJ g hx
  exact dominated_resolvent_shift hb hJ v₀ hT hTh hq hy hYy hY ha c C r hC hr f g f' g' hfg
    (fun x ↦ by rw [hf', sum_energy_eq]) fun x ↦ by rw [hg', hu]

end Shift

end YangMills

end LGT
