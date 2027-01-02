/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ImplicitEuler
import LGTLean.Reduction.LimitBand

/-!
# The Hamiltonian on the band of a limit

Let the unitary groups `N_i(t)` of finite systems have bands `B_i` on which the generator `H_i` is
`λ` up to `δ`, and let all scalar products of vectors `x_i X` of the bands, at all times, converge
to those of vectors `y X` whose span is dense in `M`, for a unitary group `V(t)` with the generator
`H`.

* `LGT.exists_apply_of_tendsto`: **`M` is in the domain of `H`, and `H` is `λ` up to `δ` on `M`.**
* `LGT.tendsto_inner_generator`: **the energies converge**, `⟨x_i X, H_i x_i Y⟩ → ⟨y X, H y Y⟩`.
-/

open Filter ManyBody Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

/-- The part of the first order of a unitary group. -/
theorem norm_flow_sub_linear_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {V : UnitaryFlow E} {x y z : E} (hx : (x, y) ∈ V.generator.graph)
    (hy : (y, z) ∈ V.generator.graph) (t : ℝ) :
    ‖V t x - x + (Complex.I * t) • y‖ ≤ t ^ 2 * ‖z‖ := by
  have h1 := V.mem_graph_generator.1 hx
  have h2 := V.generatorGraph.smul_mem (-Complex.I) (V.mem_graph_generator.1 hy)
  have h3 := UnitaryFlow.norm_sub_linear_le h1 h2 t
  have h4 : V t x - (x + t • (-Complex.I • y)) = V t x - x + (Complex.I * t) • y := by
    rw [← Complex.coe_smul]
    module
  rw [h4] at h3
  simpa only [Prod.smul_snd, norm_smul, norm_neg, Complex.norm_I, one_mul] using h3

section Limit

variable {I 𝒜 E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {l : Filter I} [l.NeBot]
  {N : I → UnitaryFlow E} {V : UnitaryFlow K} {B : I → Submodule ℂ E} {lam δ : ℝ} (hδ : 0 ≤ δ)
  (hB : ∀ᶠ i in l, ∀ w ∈ B i, ∃ y ∈ B i, (w, y) ∈ (N i).generator.graph ∧
    ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖) {x : I → 𝒜 → E} (hx : ∀ X, ∀ᶠ i in l, x i X ∈ B i) {y : 𝒜 → K}
  (hlim : ∀ t X Y, Tendsto (fun i ↦ ⟪x i X, N i t (x i Y)⟫_ℂ) l (𝓝 ⟪y X, V t (y Y)⟫_ℂ))

omit [CompleteSpace E] in
/-- The distance of two vectors of the same norm in terms of their scalar product. -/
theorem norm_flow_sub_smul_sq (U : UnitaryFlow E) (t : ℝ) {c : ℂ} (hc : ‖c‖ = 1) (w : E) :
    ‖U t w - c • w‖ ^ 2 = 2 * (⟪w, w⟫_ℂ).re - 2 * (starRingEnd ℂ c * ⟪w, U t w⟫_ℂ).re := by
  rw [@norm_sub_sq ℂ, norm_smul, hc, one_mul, LinearIsometry.norm_map, inner_smul_right,
    ← inner_conj_symm (U t w) w]
  have h1 : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  have h2 : RCLike.re (c * starRingEnd ℂ ⟪w, U t w⟫_ℂ) = (starRingEnd ℂ c * ⟪w, U t w⟫_ℂ).re := by
    have h3 : c * starRingEnd ℂ ⟪w, U t w⟫_ℂ = starRingEnd ℂ (starRingEnd ℂ c * ⟪w, U t w⟫_ℂ) := by
      rw [map_mul, Complex.conj_conj]
    rw [h3]
    exact Complex.conj_re _
  rw [h1, h2]
  ring

omit [CompleteSpace E] in
/-- The unitary group on a vector in the domain that is almost an eigenvector. -/
theorem norm_flow_sub_phase_le {U : UnitaryFlow E} {w z : E} (h : (w, z) ∈ U.generator.graph)
    {ε : ℝ} (hε : ‖z - (lam : ℂ) • w‖ ≤ ε) (t : ℝ) :
    ‖U t w - Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • w‖ ≤ ε * |t| := by
  have h1 := UnitaryFlow.mem_generator_graph_rotate (V := U) lam h
  have h2 := UnitaryFlow.norm_apply_sub_apply_le ((U.rotate lam).mem_graph_generator.1 h1) 0 t
  rw [UnitaryFlow.map_zero, norm_smul, norm_neg, Complex.norm_I, one_mul, sub_zero] at h2
  have h3 : U t w - Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • w =
      Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • ((U.rotate lam) t w - w) := by
    rw [UnitaryFlow.rotate_apply, smul_sub, smul_smul, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
  rw [h3, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h2.trans (mul_le_mul_of_nonneg_right hε (abs_nonneg t))

omit [CompleteSpace E] in
/-- The size of the image of an almost eigenvector. -/
theorem norm_le_of_norm_sub_le {a b : E} (h : ‖b - (lam : ℂ) • a‖ ≤ δ * ‖a‖) :
    ‖b‖ ≤ (|lam| + δ) * ‖a‖ := by
  have h1 := norm_add_le (b - (lam : ℂ) • a) ((lam : ℂ) • a)
  rw [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

include hδ in
/-- **The matrix elements of the generator as difference quotients.** -/
theorem norm_inner_sub_quotient_le {U : UnitaryFlow E} {a b b₁ b₂ : E}
    (k1 : (b, b₁) ∈ U.generator.graph) (k2 : (b₁, b₂) ∈ U.generator.graph)
    (k3 : ‖b₁ - (lam : ℂ) • b‖ ≤ δ * ‖b‖) (k4 : ‖b₂ - (lam : ℂ) • b₁‖ ≤ δ * ‖b₁‖) {t : ℝ}
    (ht : 0 < t) : ‖⟪a, b₁⟫_ℂ - (Complex.I / t) * (⟪a, U t b⟫_ℂ - ⟪a, U 0 b⟫_ℂ)‖ ≤
      t * ((|lam| + δ) ^ 2 * (‖a‖ * ‖b‖)) := by
  have k5 := norm_flow_sub_linear_le k1 k2 t
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have k6 : ⟪a, b₁⟫_ℂ - (Complex.I / t) * (⟪a, U t b⟫_ℂ - ⟪a, U 0 b⟫_ℂ) =
      -(Complex.I / t) * ⟪a, U t b - b + (Complex.I * t) • b₁⟫_ℂ := by
    rw [UnitaryFlow.map_zero, inner_add_right, inner_sub_right, inner_smul_right, mul_add]
    have h1 : -(Complex.I / t) * (Complex.I * t * ⟪a, b₁⟫_ℂ) = ⟪a, b₁⟫_ℂ := by
      have h2 : -(Complex.I / t) * (Complex.I * t * ⟪a, b₁⟫_ℂ) =
          -(Complex.I * Complex.I) * (t / t) * ⟪a, b₁⟫_ℂ := by ring
      rw [h2, Complex.I_mul_I, div_self ht0]
      ring
    rw [h1]
    ring
  rw [k6, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  have k7 : ‖b₂‖ ≤ (|lam| + δ) ^ 2 * ‖b‖ := (norm_le_of_norm_sub_le k4).trans (by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_le_of_norm_sub_le k3) (by positivity))
  calc _ ≤ 1 / t * (‖a‖ * (t ^ 2 * ((|lam| + δ) ^ 2 * ‖b‖))) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (k5.trans (mul_le_mul_of_nonneg_left k7 (sq_nonneg t))) (norm_nonneg _))
    _ = _ := by field_simp

include hδ hB hx hlim

omit [CompleteSpace E] [CompleteSpace K] in
/-- The group on the vectors of the limit. -/
theorem norm_limit_flow_sub_phase_le (X : 𝒜) (t : ℝ) :
    ‖V t (y X) - Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • y X‖ ≤ δ * ‖y X‖ * |t| := by
  have hc : ‖Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have h0 : Tendsto (fun i ↦ ⟪x i X, x i X⟫_ℂ) l (𝓝 ⟪y X, y X⟫_ℂ) := by
    simpa only [UnitaryFlow.map_zero] using hlim 0 X X
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_flow_sub_smul_sq V t hc]
  have hre := Complex.continuous_re
  have h1 := (((hre.tendsto _).comp h0).const_mul 2).sub
    (((hre.tendsto _).comp ((hlim t X X).const_mul
      (starRingEnd ℂ (Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I))))).const_mul 2)
  have h2 : Tendsto (fun i ↦ δ ^ 2 * |t| ^ 2 * (⟪x i X, x i X⟫_ℂ).re) l
      (𝓝 ((δ * ‖y X‖ * |t|) ^ 2)) := by
    have h3 : (⟪y X, y X⟫_ℂ).re = ‖y X‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have h4 := ((hre.tendsto _).comp h0).const_mul (δ ^ 2 * |t| ^ 2)
    rw [h3] at h4
    have h5 : (δ * ‖y X‖ * |t|) ^ 2 = δ ^ 2 * |t| ^ 2 * ‖y X‖ ^ 2 := by ring
    rw [h5]
    exact h4
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [hB, hx X] with i k1 k2
  obtain ⟨z, -, hz, hzn⟩ := k1 _ k2
  have k3 := pow_le_pow_left₀ (norm_nonneg _) (norm_flow_sub_phase_le hz hzn t) 2
  rw [norm_flow_sub_smul_sq _ t hc] at k3
  refine k3.trans (le_of_eq ?_)
  have h3 : (⟪x i X, x i X⟫_ℂ).re = ‖x i X‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h3]
  ring

variable {M : Submodule ℂ K} (hM : IsClosed (M : Set K)) (hV : V.Preserves M)
  (hy : ∀ X, y X ∈ M) (hyd : ∀ w ∈ M, w ∈ closure (Set.range y))
include hM hV hyd

omit [CompleteSpace E] in
/-- **The subspace is in the domain of the generator**, and the generator on it is `λ` up to
`δ`. -/
theorem exists_apply_of_tendsto {w : K} (hw : w ∈ M) :
    ∃ z ∈ M, (w, z) ∈ V.generator.graph ∧ ‖z - (lam : ℂ) • w‖ ≤ δ * ‖w‖ := by
  have h1 : ∀ w ∈ M, ∀ t, ‖V t w - Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • w‖ ≤
      δ * ‖w‖ * |t| := fun w hw t ↦ by
    refine closure_minimal (t := {w | ‖V t w -
      Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • w‖ ≤ δ * ‖w‖ * |t|}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (hyd w hw)
    rintro _ ⟨X, rfl⟩
    exact norm_limit_flow_sub_phase_le hδ hB hx hlim X t
  have : CompleteSpace M := hM.completeSpace_coe
  -- the vectors of the domain
  have h2 : ∀ {w z : M}, (w, z) ∈ (V.restrict hV).generator.graph →
      ‖(z : K) - (lam : ℂ) • (w : K)‖ ≤ δ * ‖(w : K)‖ := fun {w z} hwz ↦ by
    have h3 := UnitaryFlow.mem_generator_graph_rotate lam
      ((UnitaryFlow.mem_generator_graph_restrict hV).1 hwz)
    have h4 : HasDerivAt (fun t ↦ V.rotate lam t (w : K)) _ 0 :=
      (V.rotate lam).mem_graph_generator.1 h3
    have h5 := h4.tendsto_slope_zero.norm
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul] at h5
    refine le_of_tendsto h5 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [zero_add, UnitaryFlow.map_zero, norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_le_iff₀ (abs_pos.2 ht'), mul_comm |t|]
    refine le_trans (le_of_eq ?_) (h1 w w.property t)
    have h6 : V.rotate lam t (w : K) - w = Complex.exp ((lam * t : ℝ) * Complex.I) •
        (V t (w : K) - Complex.exp (((-(lam * t) : ℝ) : ℂ) * Complex.I) • (w : K)) := by
      rw [UnitaryFlow.rotate_apply, smul_sub, smul_smul, ← Complex.exp_add, ← add_mul,
        ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_smul]
    rw [h6, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- a sequence in the domain
  obtain ⟨s, hs, hsw⟩ := mem_closure_iff_seq_limit.1 ((V.restrict hV).dense_domain_generator
    (⟨w, hw⟩ : M))
  set z : ℕ → M := fun j ↦ (V.restrict hV).generator ⟨s j, hs j⟩ with hz
  have hg : ∀ j, (s j, z j) ∈ (V.restrict hV).generator.graph := fun j ↦
    (V.restrict hV).generator.mem_graph ⟨s j, hs j⟩
  have hc : CauchySeq fun j ↦ z j - (lam : ℂ) • s j := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨j₀, hj₀⟩ := Metric.cauchySeq_iff'.1 hsw.cauchySeq (ε / (δ + 1)) (by positivity)
    refine ⟨j₀, fun j hj ↦ ?_⟩
    have h3 := h2 ((V.restrict hV).generator.graph.sub_mem (hg j) (hg j₀))
    have h4 := hj₀ j hj
    rw [dist_eq_norm] at h4 ⊢
    have h5 : z j - (lam : ℂ) • s j - (z j₀ - (lam : ℂ) • s j₀) =
        (z j - z j₀) - (lam : ℂ) • (s j - s j₀) := by module
    rw [h5]
    refine lt_of_le_of_lt h3 ?_
    calc δ * ‖s j - s j₀‖ ≤ (δ + 1) * ‖s j - s j₀‖ := by gcongr; linarith
      _ < (δ + 1) * (ε / (δ + 1)) := by gcongr
      _ = ε := by field_simp
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hc
  have hz₁ : Tendsto z atTop (𝓝 (z₀ + (lam : ℂ) • ⟨w, hw⟩)) := by
    simpa using hz₀.add (hsw.const_smul (lam : ℂ))
  have hclosed : (V.restrict hV).generator.IsClosed :=
    (V.restrict hV).isSelfAdjoint_generator.isClosed
  have h3 : ((⟨w, hw⟩ : M), z₀ + (lam : ℂ) • (⟨w, hw⟩ : M)) ∈ (V.restrict hV).generator.graph :=
    IsClosed.mem_of_tendsto hclosed (hsw.prodMk_nhds hz₁) (.of_forall hg)
  exact ⟨_, Subtype.property _, (UnitaryFlow.mem_generator_graph_restrict hV).1 h3, h2 h3⟩

include hy in
/-- **The energies converge.** -/
theorem tendsto_inner_generator (X Y : 𝒜) {z : I → E}
    (hz : ∀ᶠ i in l, z i ∈ B i ∧ (x i Y, z i) ∈ (N i).generator.graph) {w : K}
    (hw : (y Y, w) ∈ V.generator.graph) :
    Tendsto (fun i ↦ ⟪x i X, z i⟫_ℂ) l (𝓝 ⟪y X, w⟫_ℂ) := by
  have h0 : ∀ X, Tendsto (fun i ↦ ‖x i X‖) l (𝓝 ‖y X‖) := fun X ↦ by
    have h1 := (Complex.continuous_re.tendsto _).comp (hlim 0 X X)
    simp only [UnitaryFlow.map_zero, Function.comp_def] at h1
    rw [show (⟪y X, y X⟫_ℂ).re = ‖y X‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h1
    have h3 := (h1.congr fun i ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (x i X)).sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h3
  set c := |lam| + δ with hc
  have hc0 : 0 ≤ c := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R := (‖y X‖ + 1) * (‖y Y‖ + 1) with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ t * (c ^ 2 * R) ≤ ε / 4 :=
    ⟨ε / 4 / (c ^ 2 * R + 1), by positivity, by
      calc _ ≤ ε / 4 / (c ^ 2 * R + 1) * (c ^ 2 * R + 1) := by gcongr; linarith
        _ = ε / 4 := by field_simp⟩
  have hq := ((hlim t X Y).sub (hlim 0 X Y)).const_mul (Complex.I / t)
  have hmem : ∀ {X}, y X ∈ M := fun {X} ↦ hy X
  obtain ⟨w', hw'M, hw', hwn⟩ := exists_apply_of_tendsto hδ hB hx hlim hM hV hyd (hmem (X := Y))
  obtain rfl : w = w' := LinearPMap.mem_graph_snd_inj' _ hw hw' rfl
  obtain ⟨w₂, -, hw₂, hwn₂⟩ := exists_apply_of_tendsto hδ hB hx hlim hM hV hyd hw'M
  have k0 := norm_inner_sub_quotient_le (a := y X) hδ hw hw₂ hwn hwn₂ ht
  filter_upwards [hB, hz, hx Y, (h0 X).eventually_le_const (lt_add_one _),
    (h0 Y).eventually_le_const (lt_add_one _), Metric.tendsto_nhds.1 hq (ε / 4) (by positivity)]
    with i k1 ⟨k2, k3⟩ k4 k5 k6 k7
  obtain ⟨z', -, hz', hzn⟩ := k1 _ k4
  obtain rfl : z i = z' := LinearPMap.mem_graph_snd_inj' _ k3 hz' rfl
  obtain ⟨z₂, -, hz₂, hzn₂⟩ := k1 _ k2
  have k8 := norm_inner_sub_quotient_le (a := x i X) hδ hz' hz₂ hzn hzn₂ ht
  have k9 : t * (c ^ 2 * (‖x i X‖ * ‖x i Y‖)) ≤ ε / 4 := le_trans (by rw [hR]; gcongr) htε
  have k10 : t * (c ^ 2 * (‖y X‖ * ‖y Y‖)) ≤ ε / 4 := le_trans (by rw [hR]; gcongr <;> linarith) htε
  rw [dist_eq_norm] at k7 ⊢
  rw [norm_sub_rev] at k0
  have k11 := norm_add₃_le (a := ⟪x i X, z i⟫_ℂ - (Complex.I / t) * (⟪x i X, N i t (x i Y)⟫_ℂ -
      ⟪x i X, N i 0 (x i Y)⟫_ℂ))
    (b := (Complex.I / t) * (⟪x i X, N i t (x i Y)⟫_ℂ - ⟪x i X, N i 0 (x i Y)⟫_ℂ) -
      (Complex.I / t) * (⟪y X, V t (y Y)⟫_ℂ - ⟪y X, V 0 (y Y)⟫_ℂ))
    (c := (Complex.I / t) * (⟪y X, V t (y Y)⟫_ℂ - ⟪y X, V 0 (y Y)⟫_ℂ) - ⟪y X, w⟫_ℂ)
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at k11
  linarith

end Limit

end LGT

end
