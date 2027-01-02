/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TracePositivity
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# The Perron–Frobenius theorem for operators on `L²`

Let a complex Hilbert space `𝓗` be identified with `L²(X, ρ)` for a finite measure `ρ`, and let `R`
be a bounded operator on `𝓗` that maps nonnegative functions to nonnegative functions, that is, it
maps the cone `LGT.posCone` to itself. The operator is **irreducible** (`LGT.IsIrreducible`) if the
nonnegative functions that vanish outside of a measurable set `S` are mapped to such functions only
when `S` or its complement is a null set.

If `R` is symmetric and irreducible, an eigenvalue `r ≥ ‖R‖` is simple, and its eigenfunctions are
the multiples of a function that is strictly positive almost everywhere
(`LGT.exists_pos_of_isIrreducible`). An operator that preserves the norm, the nonnegative functions
and the eigenspace fixes this function (`LGT.apply_eq_self_of_pos`). No compactness is used, and `R`
need not map nonnegative functions to strictly positive ones.

*Proof.* `R` preserves the real functions. For a real eigenfunction `f`,
`⟨|f|, R |f|⟩ - ⟨f, R f⟩ = ⟨|f| - f, R (|f| + f)⟩ ≥ 0`, so `|f|` attains the bound of the quadratic
form and is an eigenfunction. If `f ≥ 0` is an eigenfunction and `g ≥ 0` vanishes where `f` does
not, then `⟨R g, f⟩ = r ⟨g, f⟩ = 0`, so `R g` vanishes there too. Hence `f = 0`, or `f > 0` almost
everywhere. For a real eigenfunction `k` this holds for `|k| - k` and `|k| + k`, so that `k` or `-k`
is nonnegative; if `k` is orthogonal to a strictly positive function, then `k = 0`.

For matrices the corresponding statement is `LGT.FluxPotential.exists_isGapped_of_connected`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

/-! ### Real functions -/

section Real

private theorem inner_nonneg_of_nonneg {f g : Lp ℝ 2 ρ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ ⟪f, g⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with u h1 h2
  exact mul_nonneg h2 h1

/-- Orthogonal nonnegative functions have disjoint supports. -/
theorem ae_eq_zero_or_of_inner_eq_zero {f g : Lp ℝ 2 ρ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ⟪f, g⟫_ℝ = 0) : ∀ᵐ u ∂ρ, f u = 0 ∨ g u = 0 := by
  rw [L2.inner_def, integral_eq_zero_iff_of_nonneg_ae ?_ (L2.integrable_inner f g)] at h
  · filter_upwards [h] with u h1
    exact (mul_eq_zero.1 h1).symm
  · filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with u h1 h2
    exact mul_nonneg h2 h1

private theorem abs_add_nonneg (f : Lp ℝ 2 ρ) : 0 ≤ |f| + f := by
  have h := sub_nonneg.2 (neg_le_abs f)
  rwa [sub_neg_eq_add] at h

variable {Q : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ} (hQ : Q.IsSymmetric) (hpos : ∀ f, 0 ≤ f → 0 ≤ Q f) {r : ℝ}
  (hr : ∀ f, ‖Q f‖ ≤ r * ‖f‖)

include hQ hpos

include hr in
/-- The modulus of an eigenfunction for an upper bound of the norm is an eigenfunction. -/
private theorem map_abs_eq {f : Lp ℝ 2 ρ} (hf : Q f = r • f) : Q |f| = r • |f| := by
  have h1 : 0 ≤ ⟪|f| - f, Q (|f| + f)⟫_ℝ := inner_nonneg_of_nonneg
    (sub_nonneg.2 (le_abs_self f)) (hpos _ (abs_add_nonneg f))
  have h2 : ⟪|f| - f, Q (|f| + f)⟫_ℝ = ⟪|f|, Q |f|⟫_ℝ - r * ‖f‖ ^ 2 := by
    have h3 : ⟪f, Q |f|⟫_ℝ = ⟪|f|, Q f⟫_ℝ := by rw [← hQ, real_inner_comm]
    rw [map_add, inner_add_right, inner_sub_left, inner_sub_left, h3, hf, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have h3 : ‖Q |f| - r • |f|‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm, mul_pow, Real.norm_eq_abs,
      sq_abs, norm_abs_eq_norm]
    have h4 := hr |f|
    rw [norm_abs_eq_norm] at h4
    have h5 : 0 ≤ r * ‖f‖ := (norm_nonneg _).trans h4
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rcases (norm_nonneg f).eq_or_lt with h7 | h7
    · rw [← h7] at h4 h6 ⊢
      have h8 : |f| = 0 := by rw [← norm_eq_zero, norm_abs_eq_norm, ← h7]
      simp [h8]
    · have h8 : 0 ≤ r := nonneg_of_mul_nonneg_left h5 h7
      nlinarith
  have h4 : ‖Q |f| - r • |f|‖ = 0 := by
    have := sq_nonneg ‖Q |f| - r • |f|‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 this)
  exact sub_eq_zero.1 (norm_eq_zero.1 h4)

variable (hirr : ∀ S, MeasurableSet S → (∀ g : Lp ℝ 2 ρ, 0 ≤ g → (∀ᵐ u ∂ρ, u ∉ S → g u = 0) →
  ∀ᵐ u ∂ρ, u ∉ S → Q g u = 0) → ρ S = 0 ∨ ρ Sᶜ = 0)

include hirr

/-- A nonnegative eigenfunction that is not zero is strictly positive. -/
private theorem ae_pos_of_nonneg {f : Lp ℝ 2 ρ} (hf : Q f = r • f) (h0 : 0 ≤ f) (hne : f ≠ 0) :
    ∀ᵐ u ∂ρ, 0 < f u := by
  have hS : MeasurableSet {u | f u = 0} :=
    (Lp.stronglyMeasurable f).measurable (measurableSet_singleton 0)
  have hinv : ∀ g : Lp ℝ 2 ρ, 0 ≤ g → (∀ᵐ u ∂ρ, u ∉ {u | f u = 0} → g u = 0) →
      ∀ᵐ u ∂ρ, u ∉ {u | f u = 0} → Q g u = 0 := fun g hg hgS ↦ by
    have h1 : ⟪Q g, f⟫_ℝ = 0 := by
      rw [hQ, hf, inner_smul_right, L2.inner_def, integral_eq_zero_of_ae, mul_zero]
      filter_upwards [hgS] with u h2
      by_cases h3 : f u = 0
      · simp [h3]
      · simp [h2 h3]
    filter_upwards [ae_eq_zero_or_of_inner_eq_zero (hpos g hg) h0 h1] with u h2 h3
    exact h2.resolve_right h3
  rcases hirr _ hS hinv with h1 | h1
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, (Lp.coeFn_nonneg f).2 h0] with u h2 h3
    exact lt_of_le_of_ne h3 (Ne.symm h2)
  · refine absurd ((Lp.eq_zero_iff_ae_eq_zero).2 ?_) hne
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with u h2
    simpa using h2

include hr

/-- An eigenfunction that is not zero has one sign. -/
private theorem eq_abs_or_eq_neg_abs {f : Lp ℝ 2 ρ} (hf : Q f = r • f) : f = |f| ∨ f = -|f| := by
  by_contra! h
  have h1 := map_abs_eq hQ hpos hr hf
  have h2 := ae_pos_of_nonneg hQ hpos hirr (f := |f| - f) (by rw [map_sub, h1, hf, smul_sub])
    (sub_nonneg.2 (le_abs_self f)) fun h3 ↦ h.1 (sub_eq_zero.1 h3).symm
  have h3 := ae_pos_of_nonneg hQ hpos hirr (f := |f| + f) (by rw [map_add, h1, hf, smul_add])
    (abs_add_nonneg f) fun h3 ↦ h.2 (eq_neg_of_add_eq_zero_right h3)
  refine h.1 (Lp.ext ?_)
  filter_upwards [h2, h3, Lp.coeFn_sub |f| f, Lp.coeFn_add |f| f, Lp.coeFn_abs f]
    with u h4 h5 h6 h7 h8
  rw [h6, Pi.sub_apply, h8] at h4
  rw [h7, Pi.add_apply, h8] at h5
  rcases abs_cases (f u) with h9 | h9 <;> linarith

/-- An eigenfunction that is orthogonal to a strictly positive function is zero. -/
private theorem eq_zero_of_inner_eq_zero {f w : Lp ℝ 2 ρ} (hf : Q f = r • f)
    (hw : ∀ᵐ u ∂ρ, 0 < w u) (h : ⟪w, f⟫_ℝ = 0) : f = 0 := by
  have h1 : ⟪w, |f|⟫_ℝ = 0 := by
    rcases eq_abs_or_eq_neg_abs hQ hpos hr hirr hf with h2 | h2
    · rwa [← h2]
    · rwa [h2, inner_neg_right, neg_eq_zero] at h
  have h2 := ae_eq_zero_or_of_inner_eq_zero
    ((Lp.coeFn_nonneg w).1 (hw.mono fun _ h ↦ h.le)) (abs_nonneg f) h1
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [h2, hw, Lp.coeFn_abs f] with u h3 h4 h5
  have h6 := h3.resolve_left h4.ne'
  rwa [h5, abs_eq_zero] at h6

end Real

/-! ### The real functions in a complex Hilbert space -/

section Complex

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] (J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ)

/-- The vector of a real function. -/
private def ofRealL2 : Lp ℝ 2 ρ →ₗ[ℝ] 𝓗 :=
  (J.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ) ∘ₗ
    (Complex.ofRealCLM.compLpL 2 ρ : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℂ 2 ρ)

/-- The real part of the function of a vector. -/
private def reL2 : 𝓗 →ₗ[ℝ] Lp ℝ 2 ρ :=
  (Complex.reCLM.compLpL 2 ρ : Lp ℂ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ) ∘ₗ
    (J.toLinearEquiv.toLinearMap.restrictScalars ℝ)

private theorem coeFn_ofRealL2 (f : Lp ℝ 2 ρ) : J (ofRealL2 J f) =ᵐ[ρ] fun u ↦ (f u : ℂ) := by
  have h1 : J (ofRealL2 J f) = Complex.ofRealCLM.compLpL 2 ρ f := J.apply_symm_apply _
  rw [h1]
  exact ContinuousLinearMap.coeFn_compLpL _ _

private theorem coeFn_reL2 (x : 𝓗) : reL2 J x =ᵐ[ρ] fun u ↦ (J x u).re :=
  ContinuousLinearMap.coeFn_compLpL _ _

private theorem ofRealL2_reL2 {x : 𝓗} (h : ∀ᵐ u ∂ρ, (J x u).im = 0) :
    ofRealL2 J (reL2 J x) = x := by
  refine J.injective (Lp.ext ?_)
  filter_upwards [coeFn_ofRealL2 J (reL2 J x), coeFn_reL2 J x, h] with u h1 h2 h3
  rw [h1, h2]
  exact Complex.ext rfl h3.symm

private theorem reL2_ofRealL2 (f : Lp ℝ 2 ρ) : reL2 J (ofRealL2 J f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealL2 J f, coeFn_reL2 J (ofRealL2 J f)] with u h1 h2
  rw [h2, h1, Complex.ofReal_re]

private theorem inner_ofRealL2 (f g : Lp ℝ 2 ρ) :
    ⟪ofRealL2 J f, ofRealL2 J g⟫_ℂ = ((⟪f, g⟫_ℝ : ℝ) : ℂ) := by
  rw [← J.inner_map_map, L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealL2 J f, coeFn_ofRealL2 J g] with u h1 h2
  rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, real_inner_eq_re_inner ℝ]
  simp

private theorem norm_ofRealL2 (f : Lp ℝ 2 ρ) : ‖ofRealL2 J f‖ = ‖f‖ := by
  have h1 := congrArg Complex.re (inner_ofRealL2 J f f)
  rw [Complex.ofReal_re, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    ((inner_self_eq_norm_sq (𝕜 := ℂ) (ofRealL2 J f)).symm.trans h1)

/-- A vector is the sum of its real and its imaginary part. -/
private theorem eq_ofRealL2_add (x : 𝓗) :
    x = ofRealL2 J (reL2 J x) + Complex.I • ofRealL2 J (reL2 J (-Complex.I • x)) := by
  refine J.injective (Lp.ext ?_)
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (J (ofRealL2 J (reL2 J x)))
      (Complex.I • J (ofRealL2 J (reL2 J (-Complex.I • x)))),
    Lp.coeFn_smul Complex.I (J (ofRealL2 J (reL2 J (-Complex.I • x)))),
    coeFn_ofRealL2 J (reL2 J x), coeFn_ofRealL2 J (reL2 J (-Complex.I • x)), coeFn_reL2 J x,
    coeFn_reL2 J (-Complex.I • x), Lp.coeFn_smul (-Complex.I) (J x)] with u h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, map_smul, h7, Pi.smul_apply]
  apply Complex.ext <;> simp

variable [IsFiniteMeasure ρ]

private theorem ofRealL2_mem_posCone {f : Lp ℝ 2 ρ} : ofRealL2 J f ∈ posCone J ↔ 0 ≤ f := by
  rw [mem_posCone_iff, ← Lp.coeFn_nonneg]
  constructor <;> intro h <;> filter_upwards [h, coeFn_ofRealL2 J f] with u h1 h2
  · rw [h2] at h1
    exact_mod_cast h1
  · rw [h2]
    exact_mod_cast h1

variable {J}

/-- A nonnegative function is the vector of a nonnegative real function. -/
private theorem exists_ofRealL2_of_mem_posCone {x : 𝓗} (h : x ∈ posCone J) :
    ∃ f : Lp ℝ 2 ρ, 0 ≤ f ∧ ofRealL2 J f = x := by
  have h1 : ofRealL2 J (reL2 J x) = x := ofRealL2_reL2 J
    ((mem_posCone_iff.1 h).mono fun u hu ↦ (Complex.le_def.1 hu).2.symm)
  exact ⟨_, (ofRealL2_mem_posCone J).1 (by rwa [h1]), h1⟩

variable (J) in
/-- **An irreducible operator** on a Hilbert space that is identified with `L²(X, ρ)`: if it maps
the nonnegative functions that vanish outside of a measurable set `S` to functions that vanish
outside of `S`, then `S` or its complement is a null set. -/
def IsIrreducible (R : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∀ S, MeasurableSet S →
    (∀ x ∈ posCone J, (∀ᵐ u ∂ρ, u ∉ S → J x u = 0) → ∀ᵐ u ∂ρ, u ∉ S → J (R x) u = 0) →
      ρ S = 0 ∨ ρ Sᶜ = 0

/-- **The Perron–Frobenius theorem on `L²`.** Let `R` be a symmetric, irreducible operator that maps
nonnegative functions to nonnegative functions, and let `r ≥ ‖R‖` be an eigenvalue. Its
eigenfunctions are the multiples of one function `Ω` that is strictly positive almost everywhere. -/
theorem exists_pos_of_isIrreducible {R : 𝓗 →L[ℂ] 𝓗} (hR : (R : 𝓗 →ₗ[ℂ] 𝓗).IsSymmetric)
    (hpos : ∀ x ∈ posCone J, R x ∈ posCone J) (hirr : IsIrreducible J R) {r : ℝ} (hr : ‖R‖ ≤ r)
    {x : 𝓗} (hx0 : x ≠ 0) (hx : R x = (r : ℂ) • x) :
    ∃ Ω : 𝓗, ‖Ω‖ = 1 ∧ (∀ᵐ u ∂ρ, 0 < J Ω u) ∧
      ∀ y, R y = (r : ℂ) • y ↔ y ∈ Submodule.span ℂ {Ω} := by
  set ι := ofRealL2 J with hι
  -- the operator on the real functions
  let Q : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ := reL2 J ∘ₗ (R : 𝓗 →ₗ[ℂ] 𝓗).restrictScalars ℝ ∘ₗ ι
  have hQι : ∀ f, ι (Q f) = R (ι f) := fun f ↦ by
    have h1 : ∀ g : Lp ℝ 2 ρ, 0 ≤ g → ι (Q g) = R (ι g) := fun g hg ↦ by
      obtain ⟨g', -, hg'⟩ := exists_ofRealL2_of_mem_posCone
        (hpos _ ((ofRealL2_mem_posCone J).2 hg))
      change ι (reL2 J (R (ι g))) = _
      rw [hι, ← hg', reL2_ofRealL2]
    have h2 : f = |f| - (|f| - f) := by abel
    have h3 : ι (Q (|f| - (|f| - f))) = R (ι (|f| - (|f| - f))) := by
      rw [map_sub Q, map_sub ι (Q |f|), map_sub ι |f|, map_sub R, h1 _ (abs_nonneg f),
        h1 _ (sub_nonneg.2 (le_abs_self f))]
    rwa [← h2] at h3
  have hιinj : Function.Injective ι := fun f g h ↦ by
    rw [← reL2_ofRealL2 J f, ← reL2_ofRealL2 J g]
    exact congrArg _ h
  have hQs : Q.IsSymmetric := fun f g ↦ by
    have h1 : ⟪R (ι f), ι g⟫_ℂ = ⟪ι f, R (ι g)⟫_ℂ := hR _ _
    rw [← hQι, ← hQι, inner_ofRealL2, inner_ofRealL2] at h1
    exact_mod_cast h1
  have hQpos : ∀ f, 0 ≤ f → 0 ≤ Q f := fun f hf ↦ by
    rw [← ofRealL2_mem_posCone J, ← hι, hQι]
    exact hpos _ ((ofRealL2_mem_posCone J).2 hf)
  have hQr : ∀ f, ‖Q f‖ ≤ r * ‖f‖ := fun f ↦ by
    rw [← norm_ofRealL2 J, ← norm_ofRealL2 J f, ← hι, hQι]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  have hQirr : ∀ S, MeasurableSet S → (∀ g : Lp ℝ 2 ρ, 0 ≤ g → (∀ᵐ u ∂ρ, u ∉ S → g u = 0) →
      ∀ᵐ u ∂ρ, u ∉ S → Q g u = 0) → ρ S = 0 ∨ ρ Sᶜ = 0 := fun S hS h ↦ by
    refine hirr S hS fun y hy hyS ↦ ?_
    obtain ⟨g, hg, rfl⟩ := exists_ofRealL2_of_mem_posCone hy
    have h1 := h g hg (by
      filter_upwards [hyS, coeFn_ofRealL2 J g] with u h1 h2 h3
      have h4 := h1 h3
      rw [h2] at h4
      exact_mod_cast h4)
    filter_upwards [h1, coeFn_ofRealL2 J (Q g)] with u h2 h3 h4
    rw [← hι, ← hQι, hι, h3, h2 h4, Complex.ofReal_zero]
  -- the real and the imaginary part of an eigenvector
  have hsmul : ∀ (t : ℝ) (f : Lp ℝ 2 ρ), ι (t • f) = (t : ℂ) • ι f := fun t f ↦ by
    rw [map_smul, Complex.coe_smul]
  have hreal : ∀ y, R y = (r : ℂ) • y → Q (reL2 J y) = r • reL2 J y := fun y hy ↦ by
    have h1 := congrArg (reL2 J) hy
    rw [eq_ofRealL2_add J y] at h1
    rw [map_add, map_smul, smul_add, ← hι, ← hQι, ← hQι, smul_comm (r : ℂ) Complex.I, ← hsmul,
      ← hsmul, map_add, map_add, hι, reL2_ofRealL2, reL2_ofRealL2] at h1
    have h2 : ∀ f : Lp ℝ 2 ρ, reL2 J (Complex.I • ofRealL2 J f) = 0 := fun f ↦ by
      refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
      filter_upwards [coeFn_reL2 J (Complex.I • ofRealL2 J f), coeFn_ofRealL2 J f,
        Lp.coeFn_smul Complex.I (J (ofRealL2 J f))] with u h3 h4 h5
      rw [h3, map_smul, h5, Pi.smul_apply, h4]
      simp
    rwa [h2, h2, add_zero, add_zero] at h1
  have hI : ∀ y, R y = (r : ℂ) • y → R (-Complex.I • y) = (r : ℂ) • (-Complex.I • y) :=
    fun y hy ↦ by rw [map_smul, hy, smul_comm]
  -- a strictly positive eigenfunction
  obtain ⟨f, hf0, hf⟩ : ∃ f : Lp ℝ 2 ρ, f ≠ 0 ∧ Q f = r • f := by
    by_contra! h
    have h1 : ∀ y, R y = (r : ℂ) • y → reL2 J y = 0 := fun y hy ↦ by
      by_contra h2
      exact h _ h2 (hreal y hy)
    refine hx0 ?_
    rw [eq_ofRealL2_add J x, h1 x hx, h1 _ (hI x hx), map_zero, smul_zero, add_zero]
  have hw := map_abs_eq hQs hQpos hQr hf
  have hw0 : 0 < ‖|f|‖ := by rwa [norm_abs_eq_norm, norm_pos_iff]
  have hwpos := ae_pos_of_nonneg hQs hQpos hQirr hw (abs_nonneg f) (norm_pos_iff.1 hw0)
  set w : Lp ℝ 2 ρ := ‖|f|‖⁻¹ • |f| with hwdef
  have hw1 : ‖w‖ = 1 := by
    rw [hwdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hwQ : Q w = r • w := by rw [hwdef, map_smul, hw, smul_comm]
  have hwp : ∀ᵐ u ∂ρ, 0 < w u := by
    filter_upwards [hwpos, Lp.coeFn_smul ‖|f|‖⁻¹ |f|] with u h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hw0) h1
  have hwR : R (ι w) = (r : ℂ) • ι w := by rw [← hQι, hwQ, hsmul]
  refine ⟨ι w, (norm_ofRealL2 J w).trans hw1, ?_, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · filter_upwards [hwp, coeFn_ofRealL2 J w] with u h1 h2
    rw [h2]
    exact_mod_cast h1
  · -- an eigenfunction that is orthogonal to the positive one is zero
    refine Submodule.mem_span_singleton.2 ⟨⟪ι w, y⟫_ℂ, ?_⟩
    set z := y - ⟪ι w, y⟫_ℂ • ι w with hz
    have hzR : R z = (r : ℂ) • z := by
      rw [hz, map_sub, map_smul, hy, hwR, smul_sub, smul_comm (r : ℂ)]
    have hzw : ⟪ι w, z⟫_ℂ = 0 := by
      rw [hz, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hι, norm_ofRealL2,
        hw1]
      simp
    have h1 := hzw
    rw [eq_ofRealL2_add J z, inner_add_right, inner_smul_right, hι, inner_ofRealL2,
      inner_ofRealL2] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, zero_mul,
      mul_zero, sub_zero, zero_add, add_zero, one_mul] at h2 h3
    have h4 : z = 0 := by
      rw [eq_ofRealL2_add J z, eq_zero_of_inner_eq_zero hQs hQpos hQr hQirr (hreal z hzR) hwp h2,
        eq_zero_of_inner_eq_zero hQs hQpos hQr hQirr (hreal _ (hI z hzR)) hwp h3, map_zero,
        smul_zero, add_zero]
    exact (sub_eq_zero.1 h4).symm
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_smul, hwR, smul_comm]

/-- **A strictly positive function that spans an eigenspace is fixed by the symmetries**: by every
map that preserves the norm, the nonnegative functions and the multiples of the function. -/
theorem apply_eq_self_of_pos [NeZero ρ] {Ω : 𝓗} (hΩ : ∀ᵐ u ∂ρ, 0 < J Ω u) {U : 𝓗 → 𝓗}
    (hU : ‖U Ω‖ = ‖Ω‖) (hpos : U Ω ∈ posCone J) (hspan : U Ω ∈ Submodule.span ℂ {Ω}) :
    U Ω = Ω := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hspan
  have h1 : 0 ≤ c := by
    have h2 : ∀ᵐ u ∂ρ, 0 ≤ c := by
      filter_upwards [hΩ, mem_posCone_iff.1 hpos, Lp.coeFn_smul c (J Ω)] with u h3 h4 h5
      rw [← hc, map_smul, h5, Pi.smul_apply, smul_eq_mul] at h4
      obtain ⟨t, ht, h6⟩ := RCLike.pos_iff_exists_ofReal.1 h3
      rw [← h6] at h4
      have h7 := Complex.le_def.1 h4
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, Complex.zero_re,
        Complex.zero_im] at h7
      exact Complex.le_def.2 ⟨nonneg_of_mul_nonneg_left h7.1 ht,
        ((mul_eq_zero.1 h7.2.symm).resolve_right ht.ne').symm⟩
    exact h2.exists.choose_spec
  have hΩ0 : ‖Ω‖ ≠ 0 := fun h0 ↦ by
    rw [norm_eq_zero] at h0
    obtain ⟨u, h2, h3⟩ := (hΩ.and (Lp.coeFn_zero ℂ 2 ρ)).exists
    rw [h0, map_zero, h3] at h2
    exact lt_irrefl _ h2
  have h2 : ‖c‖ = 1 := by
    rw [← hc, norm_smul] at hU
    exact mul_right_cancel₀ hΩ0 (hU.trans (one_mul _).symm)
  have h3 : c = 1 := by
    rw [← Complex.norm_of_nonneg' h1, h2, Complex.ofReal_one]
  rw [← hc, h3, one_smul]

end Complex

end LGT

end
