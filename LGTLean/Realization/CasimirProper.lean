/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLinkGap
import LGTLean.Realization.RepresentativeFunctionsCutoff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-!
# The electric energy of a link has finitely many eigenvalues below every level

For every compact gauge group with a continuous unitary representation `D`, the eigenfunctions of
the electric energy `E²` of a link with eigenvalues at most `r` lie in a finite-dimensional space
(`LGT.RepFunctions.exists_finiteDimensional_casimir_le`), for every `r`. This is the discreteness of
the spectrum of the Laplacian on a compact group. The group need not be connected.

The proof does not use the classification of the representations. Let `f` be a normalized
eigenfunction, `E² f = t f`, `t ≤ r`. The electric energy controls the translations near the
identity (`LGT.RepFunctions.eventually_haarInner_le`), so there is a neighbourhood of the identity
that depends on `r` only, on which the real part of `⟨f, L_h f⟩` is at least `1/2`. Averaged over
the neighbourhood, this is a lower bound for `⟨f, K f⟩` with an integral operator `K` that has a
bounded kernel, and by Bessel's inequality only finitely many orthonormal functions satisfy it
(`LGT.RepFunctions.card_mul_sq_integral_le`).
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

/-! ### The electric energy -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} [TopologicalSpace G]
  [CompactSpace G] [IsTopologicalGroup G] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- **The electric energy of a link has finitely many eigenvalues below every level**, counted with
multiplicity, for every compact gauge group: for every `r`, a finite-dimensional space contains the
eigenfunctions of `E²` with the eigenvalues at most `r`. -/
theorem exists_finiteDimensional_casimir_le (hT : IsColourBasis T) (r : ℝ) :
    ∃ W : Submodule ℂ (Space D), FiniteDimensional ℂ W ∧
      ∀ (t : ℝ) (f : Space D), t ≤ r → casimir T f = (t : ℂ) • f → f ∈ W := by
  classical
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hright : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [casimir_eq_casimir hT' hT]
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hb1 : ∀ k, haarInner μ hD hU (b k) (b k) = 1 := fun k ↦ by
    rw [hb, basisInner_basis, ite_eq_left rfl]
  -- a bump function in a neighbourhood of the identity
  set r' := max r 1 with hr'
  have hr0 : 0 < r' := lt_max_of_lt_right one_pos
  have hN := (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually
    (eventually_haarInner_le μ hD hU hT' hTh (ε := (√r')⁻¹) (by positivity))
  obtain ⟨N, hNs, hNo, hN1⟩ := mem_nhds_iff.1 hN
  obtain ⟨φ, hφ1, hφ0, -, hφ⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) hNo.isClosed_compl
    (Set.disjoint_singleton_left.2 fun h ↦ h hN1)
  have hI : 0 < ∫ x, φ x ∂μ := φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun x ↦ (hφ x).1) (x := 1)
    (by rw [hφ1 rfl]; exact one_ne_zero)
  -- finitely many eigenvalues at most `r`
  have hcard : ∀ s : Finset κ, (∀ k ∈ s, ev k ≤ r) → (s.card : ℝ) ≤ 4 / (∫ x, φ x ∂μ) ^ 2 :=
    fun s hs ↦ by
      rw [le_div_iff₀ (by positivity), ← Fintype.card_coe]
      refine card_mul_sq_integral_le μ (f := fun k : s ↦ (b k).val)
        (fun k ↦ RepFunctions.continuous hD _) (fun i j ↦ ?_) φ.continuous (fun x ↦ (hφ x).1)
        (fun x ↦ (hφ x).2) fun k g hg ↦ ?_
      · rw [← haarInner_eq μ hD hU, hb, basisInner_basis]
        simp only [Subtype.ext_iff]
      · have hgN : g ∈ N := by
          by_contra hg'
          exact hg (hφ0 hg')
        have h1 := hNs hgN (b k)
        have h2 : (haarInner μ hD hU (b k) (casimir T' (b k))).re = ev k := by
          rw [hev, haarInner, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
          change ev k * (haarInner μ hD hU (b k) (b k)).re = _
          rw [hb1, Complex.one_re, mul_one]
        rw [re_haarInner_leftHom_sub, h2, hb1, Complex.one_re, inv_pow, Real.sq_sqrt hr0.le,
          inv_mul_eq_div] at h1
        have h3 : ev k / r' ≤ 1 :=
          (div_le_one hr0).2 ((hs k k.property).trans (le_max_left _ _))
        have h4 : 1 / 2 ≤ (haarInner μ hD hU (b k) (leftHom D g⁻¹ (b k))).re := by linarith
        rw [← star_haarInner, Complex.star_def, Complex.conj_re, haarInner_eq] at h4
        have h5 : ∀ y, (leftHom D g⁻¹ (b k)).val y = (b k).val (g * y) := fun y ↦ by
          rw [leftHom_apply, leftTranslate_apply, inv_inv]
        simpa only [h5] using h4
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

end RepFunctions

end LGT

end
