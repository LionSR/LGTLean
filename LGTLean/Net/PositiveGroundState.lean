/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DominatedFunctions
import LGTLean.Net.MinMaxSpectrum
import LGTLean.Net.PositivityPreserving
import LGTLean.Net.SquareSummable

/-!
# Ground states that are strictly positive functions

Let `H = A + v` be a symmetric operator on a space `M` of vectors, embedded in a Hilbert space that
is identified with `L²(X, ρ)`, `ρ` finite, and let `H` have a compact resolvent. Here `v` multiplies
by a bounded real function, `M` contains the constant function `1`, and `A 1 = 0`. We assume

* the **diamagnetic inequality** (`ManyBody.IsDiamagnetic`): for every `ψ` in `M` there is, up to an
  arbitrarily small error, a function `f ≥ |ψ|` in `M` of no larger norm and energy `⟨f, A f⟩`;
* among the indicator functions only the constants are orthogonal to the range of `A`.

Then the lowest eigenvalue `E₀` of the self-adjoint closure of `H` is simple, with a gap, and its
eigenvectors are the multiples of a function `Ω` that is strictly positive almost everywhere
(`ManyBody.IsCompactResolvent.exists_pos_ground`). The size of `v` is arbitrary.

If `H` preserves a subspace `L` of `M` that contains the constant function, then `Ω` is in the
closure of `L`, and the restriction of `H` to `L` has the same lowest eigenvalue `E₀`, with at least
the same gap (`ManyBody.IsCompactResolvent.isGappedOperator_of_mem`). So `Ω` has every symmetry
that `H` and the constant function have.

*Proof.* `w = (H + s)⁻¹ f` is the minimum of `⟨φ, (H + s) φ⟩ - 2 Re ⟨f, φ⟩`. If `f ≥ 0`, the
diamagnetic inequality gives an approximate minimum that is nonnegative, so `w ≥ 0`: the resolvent
preserves positivity. This is the argument of Beurling and Deny, as in
`LGT.HasModulus.resolvent_mem`. The resolvent is irreducible: if it preserves the functions that
vanish outside of `S`, it commutes with the multiplication by `1_S`, and applied to
`(H + s) 1 = v + s` this shows that `1_S` is in the domain of `H` with `H 1_S = v 1_S`, that is,
`1_S` is orthogonal to the range of `A`. The theorem is then that of Perron and Frobenius,
`LGT.exists_pos_of_isIrreducible`. On `L` there is an eigenvector for `E₀`, as otherwise `L` would
be orthogonal to `Ω`, but `⟨1, Ω⟩ > 0`.

**The gap is not quantitative.** It is the distance between the two lowest points of a discrete
spectrum. No lower bound is given.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT MeasureTheory
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace ManyBody

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {M : Type*} [AddCommGroup M] [Module ℂ M]
  (I : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) (J : M →ₗ[ℂ] 𝓗)

/-! ### The diamagnetic inequality -/

/-- **The diamagnetic inequality** for an operator `T` on a space of functions: for every function
`ψ` there is, up to an arbitrarily small error, a function `f ≥ |ψ|` of no larger norm and
energy. -/
def IsDiamagnetic (T : Module.End ℂ M) : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∃ y, Dominated I (J x) (J y) ∧ ‖J y‖ ^ 2 ≤ ‖J x‖ ^ 2 + ε ∧
    (⟪J y, J (T y)⟫_ℂ).re ≤ (⟪J x, J (T x)⟫_ℂ).re + ε

variable {I J}

theorem norm_le_of_dominated {f g : 𝓗} (h : Dominated I f g) : ‖f‖ ≤ ‖g‖ := by
  rw [← I.norm_map f, ← I.norm_map g]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(dominated_iff.1 h).1] with u hu
  exact hu.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem re_inner_le_of_dominated {f g k : 𝓗} (h : Dominated I f g) (hk : k ∈ posCone I) :
    (⟪k, f⟫_ℂ).re ≤ (⟪k, g⟫_ℂ).re := by
  have h2 : ∀ y : 𝓗, (⟪k, y⟫_ℂ).re = ∫ u, (⟪I k u, I y u⟫_ℂ).re ∂ρ := fun y ↦ by
    rw [← I.inner_map_map, L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (I k) (I y))).symm
  rw [h2, h2]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℂ) (I k) (I f)).re
    (L2.integrable_inner (𝕜 := ℂ) (I k) (I g)).re ?_
  filter_upwards [(dominated_iff.1 h).1, mem_posCone_iff.1 hk] with u h3 h5
  obtain ⟨h6, h7⟩ := Complex.nonneg_iff.1 h5
  change (⟪I k u, I f u⟫_ℂ).re ≤ (⟪I k u, I g u⟫_ℂ).re
  rw [RCLike.inner_apply, RCLike.inner_apply, Complex.mul_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, ← h7]
  simp only [neg_zero, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans h3) h6

omit [IsFiniteMeasure ρ] in
/-- The expectation value of a real function. -/
private theorem re_inner_mul {f g : 𝓗} {v : X → ℝ} (h : ∀ᵐ u ∂ρ, I g u = v u * I f u) :
    (⟪f, g⟫_ℂ).re = ∫ u, v u * ‖I f u‖ ^ 2 ∂ρ ∧ Integrable (fun u ↦ v u * ‖I f u‖ ^ 2) ρ := by
  have h1 := (L2.integrable_inner (𝕜 := ℂ) (I f) (I g)).re
  have h2 : (fun u ↦ RCLike.re ⟪I f u, I g u⟫_ℂ) =ᵐ[ρ] fun u ↦ v u * ‖I f u‖ ^ 2 := by
    filter_upwards [h] with u hu
    rw [hu, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  refine ⟨?_, h1.congr h2⟩
  rw [← integral_congr_ae h2, ← I.inner_map_map, L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (I f) (I g))).symm

/-- **The diamagnetic inequality does not change under the addition of a bounded real function.** -/
theorem IsDiamagnetic.add {A B : Module.End ℂ M} (hA : IsDiamagnetic I J A) {v : X → ℝ} {K : ℝ}
    (hB : ∀ x, ∀ᵐ u ∂ρ, I (J (B x)) u = v u * I (J x) u) (hv : ∀ u, |v u| ≤ K) :
    IsDiamagnetic I J (A + B) := fun x ε hε ↦ by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨u₀⟩⟩
  · have h1 : ∀ z : 𝓗, z = 0 := fun z ↦ I.injective (Lp.ext (.of_forall fun u ↦ hX.elim u))
    refine ⟨x, ?_, by linarith, by linarith⟩
    rw [h1 (J x)]
    exact .zero
  have hK : 0 ≤ K := (abs_nonneg _).trans (hv u₀)
  obtain ⟨y, h1, h2, h3⟩ := hA x (ε / (1 + K)) (by positivity)
  have h4 : ε / (1 + K) ≤ ε := div_le_self hε.le (by linarith)
  refine ⟨y, h1, h2.trans (by linarith), ?_⟩
  have h5 : ε / (1 + K) + K * (ε / (1 + K)) = ε := by field_simp
  have h6 : (⟪J y, J (B y)⟫_ℂ).re - (⟪J x, J (B x)⟫_ℂ).re ≤ K * (‖J y‖ ^ 2 - ‖J x‖ ^ 2) := by
    obtain ⟨h7, h7'⟩ := re_inner_mul (hB x)
    obtain ⟨h8, h8'⟩ := re_inner_mul (hB y)
    have hn : ∀ z : 𝓗, ‖z‖ ^ 2 = ∫ u, 1 * ‖I z u‖ ^ 2 ∂ρ ∧
        Integrable (fun u ↦ 1 * ‖I z u‖ ^ 2) ρ := fun z ↦ by
      obtain ⟨h9, h9'⟩ := re_inner_mul (I := I) (f := z) (g := z) (v := fun _ ↦ 1)
        (.of_forall fun u ↦ by rw [Complex.ofReal_one, one_mul])
      refine ⟨?_, h9'⟩
      rw [← h9]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm
    obtain ⟨h9, h9'⟩ := hn (J x)
    obtain ⟨h10, h10'⟩ := hn (J y)
    rw [h7, h8, h9, h10, ← integral_sub h8' h7', ← integral_sub h10' h9', ← integral_const_mul]
    refine integral_mono_ae (h8'.sub h7') ((h10'.sub h9').const_mul K) ?_
    filter_upwards [(dominated_iff.1 h1).1] with u hu
    have h11 : ‖I (J x) u‖ ^ 2 ≤ ‖I (J y) u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (hu.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))) 2
    have h12 := (abs_le.1 (hv u)).2
    nlinarith
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_right, inner_add_right,
    Complex.add_re, Complex.add_re]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

/-! ### The resolvent -/

namespace IsCompactResolvent

variable {T A : Module.End ℂ M} {s : ℝ} {R : 𝓗 →L[ℂ] 𝓗} (h : IsCompactResolvent J T s R)

include h

/-- A bound of a nonnegative operator by its quadratic form. -/
private theorem norm_apply_sq_le (w : 𝓗) :
    ‖R w‖ ^ 2 ≤ (‖R‖ + 1) * (⟪w, R w⟫_ℂ).re := by
  set C := ‖R‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have h1 := h.re_inner_nonneg ((C : ℂ) • w - R w)
  have h2 : (⟪R w, R w⟫_ℂ).re = ‖R w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (R w)
  have h3 : (⟪R w, R (R w)⟫_ℂ).re ≤ ‖R‖ * ‖R w‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [R.le_opNorm (R w), norm_nonneg (R w)]
  have h4 : ⟪w, R (R w)⟫_ℂ = ⟪R w, R w⟫_ℂ := (h.inner_apply _ _).symm
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, h4, Complex.conj_ofReal] at h1
  simp only [Complex.sub_re, Complex.re_ofReal_mul, h2] at h1
  have h5 : 0 ≤ C * (C * (⟪w, R w⟫_ℂ).re - ‖R w‖ ^ 2) := by nlinarith [sq_nonneg ‖R w‖]
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h5 hC0)

/-- **The resolvent preserves positivity**, by the diamagnetic inequality. -/
theorem apply_mem_posCone (hT : IsDiamagnetic I J T) {f : 𝓗} (hf : f ∈ posCone I) :
    R f ∈ posCone I := by
  refine isClosed_posCone.closure_eq.subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  set C := ‖R‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  -- the functional that is minimal at `R f`
  have key : ∀ x, (⟪J (T x) + (s : ℂ) • J x - f, R (J (T x) + (s : ℂ) • J x - f)⟫_ℂ).re =
      (⟪J x, J (T x)⟫_ℂ).re + s * ‖J x‖ ^ 2 - 2 * (⟪f, J x⟫_ℂ).re + (⟪f, R f⟫_ℂ).re := fun x ↦ by
    have h1 : ⟪J (T x) + (s : ℂ) • J x, R f⟫_ℂ = ⟪J x, f⟫_ℂ := by
      rw [← h.inner_apply, h.apply_add]
    have h2 : (⟪J x, f⟫_ℂ).re = (⟪f, J x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    have h3 : (⟪J (T x), J x⟫_ℂ).re = (⟪J x, J (T x)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have h4 : (⟪J x, J x⟫_ℂ).re = ‖J x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (J x)
    rw [map_sub, h.apply_add, inner_sub_left, inner_sub_right, inner_sub_right, h1,
      inner_add_left, inner_smul_left, Complex.conj_ofReal]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, h2, h3, h4]
    ring
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 (h.denseRange_add f) (ε / (2 * C))
    (by positivity)
  obtain ⟨y, h1, h2, h3⟩ := hT x (ε ^ 2 / (4 * C * (1 + |s|))) (by positivity)
  refine ⟨J y, h1.mem_posCone, ?_⟩
  simp only at hx
  rw [dist_comm, dist_eq_norm] at hx
  set z := J (T x) + (s : ℂ) • J x - f with hz
  have h4 : (⟪z, R z⟫_ℂ).re ≤ ‖R‖ * ‖z‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    nlinarith [R.le_opNorm z, norm_nonneg z]
  have h5 := norm_le_of_dominated h1
  have h6 := re_inner_le_of_dominated h1 hf
  have h7 := h.norm_apply_sq_le (J (T y) + (s : ℂ) • J y - f)
  rw [key, map_sub, h.apply_add, ← hC] at h7
  rw [hz, key, ← hz] at h4
  have h8 : ε ^ 2 / (4 * C * (1 + |s|)) * (1 + |s|) = ε ^ 2 / (4 * C) := by
    field_simp
  have h9 : s * (‖J y‖ ^ 2 - ‖J x‖ ^ 2) ≤ |s| * (ε ^ 2 / (4 * C * (1 + |s|))) := by
    have h10 : 0 ≤ ‖J y‖ ^ 2 - ‖J x‖ ^ 2 :=
      sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h5 2)
    exact (mul_le_mul_of_nonneg_right (le_abs_self s) h10).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s))
  have h10 : C * ‖z‖ ^ 2 ≤ ε ^ 2 / (4 * C) := by
    have h11 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    calc C * ‖z‖ ^ 2 ≤ C * (ε / (2 * C)) ^ 2 := mul_le_mul_of_nonneg_left h11 hC0.le
      _ = ε ^ 2 / (4 * C) := by field_simp; ring
  have h11 : ‖R‖ * ‖z‖ ^ 2 ≤ C * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h12 : ‖J y - R f‖ ^ 2 ≤ C * (ε ^ 2 / (4 * C) + ε ^ 2 / (4 * C)) :=
    h7.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC0.le)
  have h13 : C * (ε ^ 2 / (4 * C) + ε ^ 2 / (4 * C)) = ε ^ 2 / 2 := by field_simp; ring
  rw [dist_comm, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have := sq_pos_of_pos hε
  linarith

omit [IsFiniteMeasure ρ] h in
/-- The restriction of a function to a set. -/
private theorem exists_restrict (I : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 ρ) {S : Set X} (hS : MeasurableSet S)
    (f : 𝓗) : ∃ g : 𝓗, ∀ᵐ u ∂ρ, I g u = S.indicator (I f) u := by
  refine ⟨I.symm (((Lp.memLp (I f)).indicator hS.nullMeasurableSet).toLp _), ?_⟩
  rw [I.apply_symm_apply]
  exact MemLp.coeFn_toLp _

/-- **The resolvent is irreducible** if among the indicator functions only the constants are
orthogonal to the range of `A`, where `T = A + v` and `A 1 = 0`. -/
theorem isIrreducible (hT : IsDiamagnetic I J T) {v : X → ℝ} {K : ℝ}
    (hv : ∀ u, |v u| ≤ K) (hA : ∀ x, ∀ᵐ u ∂ρ, I (J (T x)) u = I (J (A x)) u + v u * I (J x) u)
    {x₀ : M} (h1 : ∀ᵐ u ∂ρ, I (J x₀) u = 1) (h0 : A x₀ = 0)
    (hker : ∀ (S : Set X) (hS : MeasurableSet S),
      (∀ x, ⟪I.symm (indicatorL2 ρ hS), J (A x)⟫_ℂ = 0) → ρ S = 0 ∨ ρ Sᶜ = 0) :
    IsIrreducible I R := fun S hS hRS ↦ by
  classical
  refine hker S hS fun x ↦ ?_
  have hpos := fun f (hf : f ∈ posCone I) ↦ h.apply_mem_posCone hT hf
  set e := J x₀ with he
  set χ := I.symm (indicatorL2 ρ hS) with hχ
  have hχu : ∀ᵐ u ∂ρ, I χ u = S.indicator (fun _ ↦ (1 : ℂ)) u := by
    rw [hχ, I.apply_symm_apply]
    exact indicatorConstLp_coeFn
  -- the complement is preserved as well
  have hRS' : ∀ f ∈ posCone I, (∀ᵐ u ∂ρ, u ∈ S → I f u = 0) → ∀ᵐ u ∂ρ, u ∈ S → I (R f) u = 0 :=
    fun f hf hfS ↦ by
      have h2 : ⟪χ, R f⟫_ℂ = 0 := by
        rw [← h.inner_apply, ← I.inner_map_map, L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hRS χ (symm_indicatorL2_mem_posCone hS) (by
          filter_upwards [hχu] with u h3 h4
          rw [h3, Set.indicator_of_notMem h4]), hfS] with u h3 h4
        by_cases h5 : u ∈ S
        · rw [h4 h5, inner_zero_right, Pi.zero_apply]
        · rw [h3 h5, inner_zero_left, Pi.zero_apply]
      have h3 := mem_posCone_iff.1 (hpos f hf)
      have h4 : ∫ u in S, (I (R f) u).re ∂ρ = 0 := by
        have h5 : ⟪indicatorL2 ρ hS, I (R f)⟫_ℂ = 0 := by
          rw [← h2, ← I.inner_map_map χ, hχ, I.apply_symm_apply]
        rw [inner_indicatorL2] at h5
        have h6 := congrArg Complex.re h5
        rw [Complex.zero_re] at h6
        rw [← h6]
        exact integral_re ((Lp.memLp (I (R f))).integrable one_le_two).integrableOn
      have h5 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (h3.mono fun u hu ↦ (Complex.nonneg_iff.1 hu).1))
        ((Lp.memLp (I (R f))).integrable one_le_two).re.integrableOn).1 h4
      filter_upwards [(ae_restrict_iff' hS).1 h5, h3] with u h6 h7 h8
      exact Complex.ext (h6 h8) (Complex.nonneg_iff.1 h7).2.symm
  -- the function `v + s`, and its restrictions
  set g := J (T x₀) + (s : ℂ) • e with hg
  have hgu : ∀ᵐ u ∂ρ, I g u = ((v u + s : ℝ) : ℂ) := by
    filter_upwards [hA x₀, h1, Lp.coeFn_add (I (J (T x₀))) ((s : ℂ) • I e),
      Lp.coeFn_smul (s : ℂ) (I e), Lp.coeFn_zero ℂ 2 ρ] with u h2 h3 h4 h5 h6
    rw [hg, map_add, map_smul, h4, Pi.add_apply, h5, Pi.smul_apply, h2, h0, map_zero, map_zero, h6,
      Pi.zero_apply, h3]
    push_cast
    simp
  have hgR : R g = e := h.apply_add x₀
  have hcut : ∀ S' : Set X, MeasurableSet S' →
      (∀ f ∈ posCone I, (∀ᵐ u ∂ρ, u ∉ S' → I f u = 0) → ∀ᵐ u ∂ρ, u ∉ S' → I (R f) u = 0) →
      ∃ g' : 𝓗, (∀ᵐ u ∂ρ, I g' u = S'.indicator (I g) u) ∧ ∀ᵐ u ∂ρ, u ∉ S' → I (R g') u = 0 :=
    fun S' hS' h2 ↦ by
      obtain ⟨g', hg'⟩ := exists_restrict I hS' g
      obtain ⟨e', he'⟩ := exists_restrict I hS' e
      refine ⟨g', hg', ?_⟩
      set c : ℝ := K + |s| with hc
      have hp : ∀ᵐ u ∂ρ, I (g' + (c : ℂ) • e') u =
          S'.indicator (fun u ↦ ((v u + s + c : ℝ) : ℂ)) u := by
        filter_upwards [hg', he', hgu, h1, Lp.coeFn_add (I g') ((c : ℂ) • I e'),
          Lp.coeFn_smul (c : ℂ) (I e')] with u h3 h4 h5 h6 h7 h8
        rw [map_add, map_smul, h7, Pi.add_apply, h8, Pi.smul_apply, h3, h4]
        by_cases h9 : u ∈ S'
        · rw [Set.indicator_of_mem h9, Set.indicator_of_mem h9, Set.indicator_of_mem h9, h5, h6]
          push_cast
          simp
        · simp [Set.indicator_of_notMem h9]
      have h3 := h2 (g' + (c : ℂ) • e') (mem_posCone_iff.2 (by
        filter_upwards [hp] with u h3
        rw [h3]
        refine Set.indicator_nonneg (fun u _ ↦ ?_) u
        have h4 := (abs_le.1 (hv u)).1
        have h5 := neg_abs_le s
        exact Complex.zero_le_real.2 (by linarith))) (by
        filter_upwards [hp] with u h3 h4
        rw [h3, Set.indicator_of_notMem h4])
      have h4 := h2 e' (mem_posCone_iff.2 (by
        filter_upwards [he', h1] with u h3 h4
        rw [h3]
        by_cases h5 : u ∈ S'
        · rw [Set.indicator_of_mem h5, h4]
          exact zero_le_one
        · rw [Set.indicator_of_notMem h5])) (by
        filter_upwards [he'] with u h3 h4
        rw [h3, Set.indicator_of_notMem h4])
      have h5 : R g' = R (g' + (c : ℂ) • e') - (c : ℂ) • R e' := by
        rw [map_add, map_smul, add_sub_cancel_right]
      filter_upwards [h3, h4, Lp.coeFn_sub (I (R (g' + (c : ℂ) • e'))) ((c : ℂ) • I (R e')),
        Lp.coeFn_smul (c : ℂ) (I (R e'))] with u h6 h7 h8 h9 h10
      rw [h5, map_sub, map_smul, h8, Pi.sub_apply, h9, Pi.smul_apply, h6 h10, h7 h10, smul_zero,
        sub_zero]
  obtain ⟨g₁, hg₁, hRg₁⟩ := hcut S hS hRS
  obtain ⟨g₂, hg₂, hRg₂⟩ := hcut Sᶜ hS.compl fun f hf h2 ↦ by
    simp only [Set.notMem_compl_iff] at h2 ⊢
    exact hRS' f hf h2
  have hsum : g₁ + g₂ = g := I.injective (Lp.ext (by
    rw [map_add]
    filter_upwards [hg₁, hg₂, Lp.coeFn_add (I g₁) (I g₂)] with u h2 h3 h4
    rw [h4, Pi.add_apply, h2, h3, ← Pi.add_apply, Set.indicator_self_add_compl]))
  -- so `(H + s)⁻¹ (1_S (v + s)) = 1_S`
  have hRχ : R g₁ = χ := I.injective (Lp.ext (by
    have h2 : I (R g₁) + I (R g₂) = I e := by rw [← map_add, ← map_add, hsum, hgR]
    have h3 := Lp.coeFn_add (I (R g₁)) (I (R g₂))
    rw [h2] at h3
    filter_upwards [hRg₁, hRg₂, h3, h1, hχu] with u h4 h5 h6 h7 h8
    rw [h8]
    rw [h7, Pi.add_apply] at h6
    by_cases h9 : u ∈ S
    · rw [Set.indicator_of_mem h9, h6, h5 (Set.notMem_compl_iff.2 h9), add_zero]
    · rw [Set.indicator_of_notMem h9, h4 h9]))
  have h2 : ⟪χ, J (T x) + (s : ℂ) • J x⟫_ℂ = ⟪g₁, J x⟫_ℂ := by
    rw [← hRχ, h.inner_apply, h.apply_add]
  rw [← sub_eq_zero] at h2
  rw [← h2, ← I.inner_map_map, ← I.inner_map_map, ← I.inner_map_map g₁, L2.inner_def,
    L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner (𝕜 := ℂ) _ _)
      (L2.integrable_inner (𝕜 := ℂ) _ _)]
  refine integral_congr_ae ?_
  rw [map_add, map_smul]
  filter_upwards [hχu, hg₁, hgu, hA x, Lp.coeFn_add (I (J (T x))) ((s : ℂ) • I (J x)),
    Lp.coeFn_smul (s : ℂ) (I (J x))] with u h3 h4 h5 h6 h7 h8
  rw [h3, h4, h7, Pi.add_apply, h8, Pi.smul_apply, h6]
  by_cases h9 : u ∈ S
  · rw [Set.indicator_of_mem h9, Set.indicator_of_mem h9, h5]
    simp only [RCLike.inner_apply, map_one, Complex.conj_ofReal, smul_eq_mul]
    push_cast
    ring
  · simp [Set.indicator_of_notMem h9]

/-! ### The ground state -/

theorem smul_mem_graph_iff {t : ℝ} (ht : t ≠ 0) {x : 𝓗} :
    (x, ((t⁻¹ - s : ℝ) : ℂ) • x) ∈ (operatorOn J T).closure.graph ↔ R x = (t : ℂ) • x := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine ⟨fun h1 ↦ ?_, h.mem_graph_of_apply_eq ht⟩
  rw [h.mem_graph_closure_iff, ← add_smul, map_smul] at h1
  push_cast at h1
  rw [sub_add_cancel] at h1
  rw [← h1, smul_smul, mul_inv_cancel₀ ht', one_smul, h1]

/-- The largest eigenvalue of the resolvent, and a bound for the others. -/
private theorem exists_top_eigenvalue [CompleteSpace 𝓗] [Nontrivial 𝓗] :
    ∃ r r' : ℝ, 0 < r' ∧ r' < r ∧ ‖R‖ ≤ r ∧ (∃ x : 𝓗, x ≠ 0 ∧ R x = (r : ℂ) • x) ∧
      ∀ z ∈ spectrumSet (operatorOn J T).closure, z ≠ ((r⁻¹ - s : ℝ) : ℂ) →
        ∃ t : ℝ, z = t ∧ r'⁻¹ - s ≤ t := by
  classical
  obtain ⟨η, v, r, hr, hv, hfin⟩ := h.exists_hilbertBasis_resolvent
  have hex : ∀ x : 𝓗, x ≠ 0 → ∃ j, ⟪v j, x⟫_ℂ ≠ 0 := fun x hx ↦ by
    by_contra! h1
    refine hx (v.repr.injective (lp.ext (funext fun k ↦ ?_)))
    rw [v.repr_apply_apply, h1, map_zero]
    rfl
  obtain ⟨x, hx⟩ := exists_ne (0 : 𝓗)
  obtain ⟨j₁, -⟩ := hex x hx
  obtain ⟨j₀, hj₀, hmax⟩ := (hfin (r j₁) (hr j₁)).toFinset.exists_max_image r
    ⟨j₁, (hfin _ (hr j₁)).mem_toFinset.2 (le_refl (r j₁))⟩
  have hle : ∀ j, r j ≤ r j₀ := fun j ↦ by
    by_cases h1 : r j₁ ≤ r j
    · exact hmax j ((hfin _ (hr j₁)).mem_toFinset.2 h1)
    · exact (not_le.1 h1).le.trans ((hfin _ (hr j₁)).mem_toFinset.1 hj₀)
  have hrepr : ∀ (x : 𝓗) j, ⟪v j, R x⟫_ℂ = (r j : ℂ) * ⟪v j, x⟫_ℂ := fun x j ↦ by
    rw [← h.inner_apply, hv, inner_smul_left, Complex.conj_ofReal]
  -- the next eigenvalue
  obtain ⟨r', hr'0, hr'1, hr'⟩ : ∃ r', 0 < r' ∧ r' < r j₀ ∧ ∀ j, r j = r j₀ ∨ r j ≤ r' := by
    have h2 : 0 < r j₀ / 2 := half_pos (hr j₀)
    set F := (hfin _ h2).toFinset.filter fun j ↦ r j ≠ r j₀ with hF
    have h3 : ∀ j, r j = r j₀ ∨ r j ≤ r j₀ / 2 ∨ j ∈ F := fun j ↦ by
      by_cases h4 : r j = r j₀
      · exact .inl h4
      · by_cases h5 : r j ≤ r j₀ / 2
        · exact .inr (.inl h5)
        · exact .inr (.inr (Finset.mem_filter.2
            ⟨(hfin _ h2).mem_toFinset.2 (not_le.1 h5).le, h4⟩))
    rcases F.eq_empty_or_nonempty with h4 | h4
    · refine ⟨r j₀ / 2, h2, by linarith [hr j₀], fun j ↦ ?_⟩
      rcases h3 j with h5 | h5 | h5
      · exact .inl h5
      · exact .inr h5
      · simp [h4] at h5
    · obtain ⟨j₂, h5, h6⟩ := F.exists_max_image r h4
      have h7 := Finset.mem_filter.1 h5
      refine ⟨r j₂, hr _, lt_of_le_of_ne (hle _) h7.2, fun j ↦ ?_⟩
      rcases h3 j with h8 | h8 | h8
      · exact .inl h8
      · exact .inr (h8.trans ((hfin _ h2).mem_toFinset.1 h7.1))
      · exact .inr (h6 j h8)
  refine ⟨r j₀, r', hr'0, hr'1, ?_, ⟨v j₀, v.orthonormal.ne_zero _, hv j₀⟩, fun z hz hz0 ↦ ?_⟩
  · refine R.opNorm_le_bound (hr j₀).le fun x ↦ le_of_sq_le_sq ?_
      (mul_nonneg (hr j₀).le (norm_nonneg _))
    have h1 : ∀ y : 𝓗, HasSum (fun j ↦ ‖⟪v j, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := fun y ↦ by
      have h2 := FluxTail.hasSum_norm_sq (v.repr y)
      rw [v.repr.norm_map] at h2
      exact h2.congr_fun fun j ↦ by rw [v.repr_apply_apply]
    rw [mul_pow]
    refine hasSum_le (fun j ↦ ?_) (h1 (R x)) ((h1 x).mul_left _)
    rw [hrepr, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hr j).le]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr j).le (hle j) 2) (sq_nonneg _)
  · obtain ⟨x, hx0, hx⟩ := (h.mem_spectrumSet_iff z).1 hz
    obtain ⟨j, hj⟩ := hex x hx0
    rw [h.mem_graph_closure_iff, ← add_smul, map_smul] at hx
    have h1 := congrArg (fun y ↦ ⟪v j, y⟫_ℂ) hx
    simp only [inner_smul_right, hrepr] at h1
    have h2 : (z + s) * r j = 1 := mul_right_cancel₀ hj (by rw [mul_assoc, h1, one_mul])
    have h3 : z = ((r j)⁻¹ - s : ℝ) := by
      push_cast
      exact eq_sub_of_add_eq (eq_inv_of_mul_eq_one_left h2)
    refine ⟨_, h3, ?_⟩
    rcases hr' j with h4 | h4
    · exact absurd (h3.trans (by rw [h4])) hz0
    · have := inv_anti₀ (hr j) h4
      linarith

/-- **The ground state is unique and a strictly positive function.** Let `T = A + v` have a compact
resolvent and satisfy the diamagnetic inequality, where `v` is a bounded real function, `A 1 = 0`,
and among the indicator functions only the constants are orthogonal to the range of `A`. Then the
lowest eigenvalue `E₀` of the closure of `T` is simple, with a gap, and its eigenvectors are the
multiples of a function `Ω` that is strictly positive almost everywhere. Nothing is said about the
size of the gap. -/
theorem exists_pos_ground [CompleteSpace 𝓗] [NeZero ρ] (hT : IsDiamagnetic I J T) {v : X → ℝ}
    {K : ℝ} (hv : ∀ u, |v u| ≤ K)
    (hA : ∀ x, ∀ᵐ u ∂ρ, I (J (T x)) u = I (J (A x)) u + v u * I (J x) u)
    {x₀ : M} (h1 : ∀ᵐ u ∂ρ, I (J x₀) u = 1) (h0 : A x₀ = 0)
    (hker : ∀ (S : Set X) (hS : MeasurableSet S),
      (∀ x, ⟪I.symm (indicatorL2 ρ hS), J (A x)⟫_ℂ = 0) → ρ S = 0 ∨ ρ Sᶜ = 0) :
    ∃ (E₀ Δ : ℝ) (Ω : 𝓗), IsGappedOperator (operatorOn J T).closure E₀ Δ ∧ ‖Ω‖ = 1 ∧
      (∀ᵐ u ∂ρ, 0 < I Ω u) ∧
      ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J T).closure.graph ↔ x ∈ Submodule.span ℂ {Ω} := by
  have : Nontrivial 𝓗 := by
    refine ⟨⟨J x₀, 0, fun h2 ↦ ?_⟩⟩
    obtain ⟨u, h3, h4⟩ := (h1.and (Lp.coeFn_zero ℂ 2 ρ)).exists
    rw [h2, map_zero, h4, Pi.zero_apply] at h3
    exact zero_ne_one h3
  obtain ⟨r, r', hr', hr'r, hR, ⟨x, hx0, hx⟩, hgap⟩ := h.exists_top_eigenvalue
  have hr : 0 < r := hr'.trans hr'r
  obtain ⟨Ω, hΩ1, hΩ, hΩe⟩ := exists_pos_of_isIrreducible h.isSymmetric
    (fun f hf ↦ h.apply_mem_posCone hT hf) (h.isIrreducible hT hv hA h1 h0 hker) hR hx0 hx
  have h2 : ∀ x, (x, ((r⁻¹ - s : ℝ) : ℂ) • x) ∈ (operatorOn J T).closure.graph ↔
      x ∈ Submodule.span ℂ {Ω} := fun x ↦ (h.smul_mem_graph_iff hr.ne').trans (hΩe x)
  refine ⟨r⁻¹ - s, r'⁻¹ - r⁻¹, Ω, ⟨h.isSelfAdjoint_closure, (h.mem_spectrumSet_iff _).2
    ⟨x, hx0, h.mem_graph_of_apply_eq hr.ne' hx⟩, ⟨Ω, hΩ1, h2⟩,
    sub_pos.2 (inv_strictAnti₀ hr' hr'r), fun z hz hz0 ↦ ?_⟩, hΩ1, hΩ, h2⟩
  obtain ⟨t, ht, h3⟩ := hgap z hz hz0
  exact ⟨t, ht, by linarith⟩

/-! ### Min–max values -/

omit [MeasurableSpace X] [IsFiniteMeasure ρ] in
/-- **The min–max values of an operator with a simple lowest eigenvalue and a gap**: the lowest one
is the eigenvalue `E`, and the next one, if there is any, is at least `E + Δ`. -/
theorem ritzValue_of_isGappedOperator [CompleteSpace 𝓗] (hJ : Function.Injective J) {E Δ : ℝ}
    (hgap : IsGappedOperator (operatorOn J T).closure E Δ) :
    ritzValue J T 0 = E ∧ ((ritzBounds J T 1).Nonempty → E + Δ ≤ ritzValue J T 1) := by
  have hspec := h.spectrumSet_eq hJ
  have hle : ∀ k, (ritzBounds J T k).Nonempty →
      ritzValue J T k = E ∨ E + Δ ≤ ritzValue J T k := fun k hk ↦ by
    by_cases h1 : ritzValue J T k = E
    · exact .inl h1
    · obtain ⟨t, ht, h2⟩ := hgap.exists_le _ (hspec ▸ ⟨k, hk, rfl⟩)
        fun h3 ↦ h1 (Complex.ofReal_injective h3)
      exact .inr (h2.trans_eq (Complex.ofReal_injective ht).symm)
  obtain ⟨k, hk, hkE⟩ : (E : ℂ) ∈ (fun k ↦ (ritzValue J T k : ℂ)) ''
    {k | (ritzBounds J T k).Nonempty} := hspec ▸ hgap.mem_spectrumSet
  have h0 : (ritzBounds J T 0).Nonempty := hk.mono (ritzBounds_anti k.zero_le)
  have h2 : ritzValue J T 0 = E := by
    obtain ⟨t, ht, h3⟩ := (h.isGroundEnergy hJ h0).exists_le _ hgap.mem_spectrumSet
    have h4 := Complex.ofReal_injective ht
    rcases hle 0 h0 with h5 | h5
    · exact h5
    · linarith [hgap.gap_pos]
  refine ⟨h2, fun h1 ↦ (hle 1 h1).resolve_left fun h3 ↦ ?_⟩
  obtain ⟨v, hv, -⟩ := h.exists_hilbertBasis_ritzValue hJ
  obtain ⟨Ω, -, hΩ⟩ := hgap.exists_ground
  have h4 := hv ⟨0, h0⟩
  have h5 := hv ⟨1, h1⟩
  rw [h2, hΩ] at h4
  rw [h3, hΩ] at h5
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h4
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h5
  have h6 : ⟪v ⟨0, h0⟩, v ⟨1, h1⟩⟫_ℂ = 0 := v.orthonormal.2 fun h7 ↦ by
    simp at h7
  rw [← hc, ← hd, inner_smul_left, inner_smul_right, mul_eq_zero, mul_eq_zero,
    inner_self_eq_zero, map_eq_zero] at h6
  rcases h6 with h6 | h6 | h6
  · exact v.orthonormal.ne_zero ⟨0, h0⟩ (by rw [← hc, h6, zero_smul])
  · exact v.orthonormal.ne_zero ⟨1, h1⟩ (by rw [← hd, h6, zero_smul])
  · exact v.orthonormal.ne_zero ⟨1, h1⟩ (by rw [← hd, h6, smul_zero])

/-! ### Symmetries -/

/-- **The ground state has the symmetries of `T` that preserve positivity.** -/
theorem apply_eq_self_of_commute [NeZero ρ] {E₀ : ℝ} {Ω : 𝓗} (hΩ : ∀ᵐ u ∂ρ, 0 < I Ω u)
    (hΩe : ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J T).closure.graph ↔ x ∈ Submodule.span ℂ {Ω})
    {U : 𝓗 →ₗᵢ[ℂ] 𝓗} {Γ : Module.End ℂ M} (hU : ∀ x, U (J x) = J (Γ x))
    (hΓ : ∀ x, T (Γ x) = Γ (T x)) (hpos : U Ω ∈ posCone I) : U Ω = Ω := by
  have h1 : ∀ w, R (U w) = U (R w) := fun w ↦
    h.denseRange_add.induction_on (p := fun w ↦ R (U w) = U (R w)) w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by
        rw [h.apply_add, map_add, map_smul, hU, hU, ← hΓ, h.apply_add]
  refine apply_eq_self_of_pos hΩ (U.norm_map Ω) hpos ((hΩe _).1 ?_)
  have h2 := h.mem_graph_closure_iff.1 ((hΩe Ω).2 (Submodule.mem_span_singleton_self Ω))
  rw [h.mem_graph_closure_iff, ← map_smul, ← map_smul, ← map_add, h1, h2]

/-! ### Invariant subspaces -/

/-- **The ground state on an invariant subspace that contains the constant function.** In the
situation of `ManyBody.IsCompactResolvent.exists_pos_ground` let `T` preserve a subspace `L` that
contains a function `x₀` with `⟨x₀, Ω⟩ ≠ 0`. Then the ground state `Ω` is in the closure of `L`, and
the restriction of `T` to `L` has the lowest eigenvalue `E₀` and a gap of at least `Δ`. The closure
of `L` is represented by a Hilbert space `𝓚` with an isometry `W` to `𝓗`. -/
theorem isGappedOperator_of_mem [CompleteSpace 𝓗] {E₀ Δ : ℝ} {Ω : 𝓗}
    (hgap : IsGappedOperator (operatorOn J T).closure E₀ Δ) (hΩ1 : ‖Ω‖ = 1)
    (hΩ : ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J T).closure.graph ↔ x ∈ Submodule.span ℂ {Ω})
    {L : Submodule ℂ M} (hL : ∀ x ∈ L, T x ∈ L) {x₀ : M} (hx₀ : x₀ ∈ L) (h0 : ⟪J x₀, Ω⟫_ℂ ≠ 0)
    {𝓚 : Type*} [NormedAddCommGroup 𝓚] [InnerProductSpace ℂ 𝓚] [CompleteSpace 𝓚]
    {J' : L →ₗ[ℂ] 𝓚} {W : 𝓚 →ₗᵢ[ℂ] 𝓗} (hW : ∀ x, W (J' x) = J x) {s' : ℝ} {R' : 𝓚 →L[ℂ] 𝓚}
    (h' : IsCompactResolvent J' (T.restrict hL) s' R') :
    IsGappedOperator (operatorOn J' (T.restrict hL)).closure E₀ Δ ∧ ∃ ω : 𝓚, W ω = Ω ∧
      ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J' (T.restrict hL)).closure.graph ↔
        x ∈ Submodule.span ℂ {ω} := by
  -- the operator on `L` is a restriction
  have hgr : ∀ y y', (y, y') ∈ (operatorOn J' (T.restrict hL)).closure.graph →
      (W y, W y') ∈ (operatorOn J T).closure.graph := fun y y' hy ↦ by
    have h1 : ∀ w, R (W (w - (s' : ℂ) • R' w) + (s : ℂ) • W (R' w)) = W (R' w) := fun w ↦
      h'.denseRange_add.induction_on
        (p := fun w ↦ R (W (w - (s' : ℂ) • R' w) + (s : ℂ) • W (R' w)) = W (R' w)) w
        (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by
          rw [h'.apply_add, add_sub_cancel_right, hW, hW]
          exact h.apply_add x
    have h2 := h'.mem_graph_closure_iff.1 hy
    have h3 := h1 (y' + (s' : ℂ) • y)
    rw [h2, add_sub_cancel_right] at h3
    exact h.mem_graph_closure_iff.2 h3
  -- an eigenvector for `E₀`
  obtain ⟨ω₀, hω₀, hω₀e⟩ : ∃ ω₀ : 𝓚, ω₀ ≠ 0 ∧
      (ω₀, (E₀ : ℂ) • ω₀) ∈ (operatorOn J' (T.restrict hL)).closure.graph := by
    by_contra! hne
    obtain ⟨η, v, r, hr, hv, -⟩ := h'.exists_hilbertBasis_resolvent
    have h1 : ∀ j, ⟪W (v j), Ω⟫_ℂ = 0 := fun j ↦ by
      have h2 := h'.mem_graph_of_apply_eq (hr j).ne' (hv j)
      have h3 := hgr _ _ h2
      rw [map_smul] at h3
      have h4 := h.inner_symm_of_mem_graph h3 ((hΩ Ω).2 (Submodule.mem_span_singleton_self Ω))
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h4
      by_contra h5
      refine hne (v j) (v.orthonormal.ne_zero j) ?_
      rw [← mul_right_cancel₀ h5 h4]
      exact h2
    have h2 := ((v.hasSum_repr (J' ⟨x₀, hx₀⟩)).mapL
      (W.toContinuousLinearMap)).mapL (innerSL ℂ Ω)
    have h3 : ∀ j, innerSL ℂ Ω (W.toContinuousLinearMap
        (v.repr (J' ⟨x₀, hx₀⟩) j • v j)) = 0 := fun j ↦ by
      change ⟪Ω, W (v.repr (J' ⟨x₀, hx₀⟩) j • v j)⟫_ℂ = 0
      rw [map_smul, inner_smul_right, ← inner_conj_symm, h1, map_zero, mul_zero]
    simp only [h3] at h2
    have h4 : ⟪Ω, W (J' ⟨x₀, hx₀⟩)⟫_ℂ = 0 := h2.unique hasSum_zero
    rw [hW, ← inner_conj_symm, map_eq_zero] at h4
    exact h0 h4
  -- it is a multiple of `Ω`
  have hspan : ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J' (T.restrict hL)).closure.graph →
      W x ∈ Submodule.span ℂ {Ω} := fun x hx ↦ by
    have h1 := hgr _ _ hx
    rw [map_smul] at h1
    exact (hΩ _).1 h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan _ hω₀e)
  have hc0 : c ≠ 0 := fun h1 ↦ hω₀ (W.injective (by rw [← hc, h1, zero_smul, map_zero]))
  set ω := c⁻¹ • ω₀ with hω
  have hWω : W ω = Ω := by rw [hω, map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hωe : (ω, (E₀ : ℂ) • ω) ∈ (operatorOn J' (T.restrict hL)).closure.graph := by
    have h1 := (operatorOn J' (T.restrict hL)).closure.graph.smul_mem c⁻¹ hω₀e
    rwa [Prod.smul_mk, smul_comm] at h1
  have hiff : ∀ x, (x, (E₀ : ℂ) • x) ∈ (operatorOn J' (T.restrict hL)).closure.graph ↔
      x ∈ Submodule.span ℂ {ω} := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hspan x hx)
      refine Submodule.mem_span_singleton.2 ⟨d, W.injective ?_⟩
      rw [map_smul, hWω, hd]
    · intro hx
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h1 := (operatorOn J' (T.restrict hL)).closure.graph.smul_mem d hωe
      rwa [Prod.smul_mk, smul_comm d (E₀ : ℂ)] at h1
  have hω1 : ‖ω‖ = 1 := by rw [← W.norm_map, hWω, hΩ1]
  refine ⟨⟨h'.isSelfAdjoint_closure, (h'.mem_spectrumSet_iff _).2 ⟨ω, ?_, hωe⟩, ⟨ω, hω1, hiff⟩,
    hgap.gap_pos, fun z hz hz0 ↦ ?_⟩, ω, hWω, hiff⟩
  · rintro h1
    simp [h1] at hω1
  · obtain ⟨x, hx0, hx⟩ := (h'.mem_spectrumSet_iff _).1 hz
    have h1 := hgr _ _ hx
    rw [map_smul] at h1
    refine hgap.exists_le z ((h.mem_spectrumSet_iff _).2 ⟨W x, fun h2 ↦ hx0 (W.injective ?_), h1⟩)
      hz0
    rw [h2, map_zero]

end IsCompactResolvent

end ManyBody

end
