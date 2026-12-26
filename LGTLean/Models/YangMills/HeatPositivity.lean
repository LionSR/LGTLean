/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Diamagnetic
import LGTLean.Realization.HeatKernel
import LGTLean.Realization.WeightGap

/-!
# The heat semigroup of a link preserves positive functions

For a compact group of matrices let `C` be the Casimir operator, the electric energy `E²` of a link.
If `f ≥ 0` is a representative function then so are `(1 + c C)⁻¹ f`, `c ≥ 0`
(`LGT.YangMills.nonneg_of_add_casimir_nonneg`), and `e^{-s C} f`, `s ≥ 0`
(`LGT.YangMills.heat_nonneg`). Hence
the heat kernel is nonnegative (`LGT.YangMills.heatKernel_nonneg`).

*Proof.* `v = (1 + c C)⁻¹ f` is the minimum of `⟨w, (1 + c C) w⟩ - 2 Re ⟨f, w⟩`. By the diamagnetic
inequality (`LGT.YangMills.exists_diamagnetic`) there is `w ≥ |v|` with nearly the same energy and
norm, and `⟨f, w⟩ ≥ ⟨f, |v|⟩`; so `w` is close to `v`, and `v = |v|`.
-/

open Matrix MeasureTheory ManyBody LGT.RepFunctions
open scoped TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### One link -/

/-- The lattice with one link. -/
def oneLink : Lattice Unit Unit := ⟨fun _ ↦ (), fun _ ↦ ()⟩

variable (D) in
/-- The states of the pure theory on one link are the representative functions. -/
def oneLinkEquiv : ((⨂[ℂ] _ : Unit, ℂ) ⊗[ℂ] (⨂[ℂ] _ : Unit, Space D)) ≃ₗ[ℂ] Space D :=
  (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ : Unit ↦ ℂ) ())
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Unit ↦ Space D) ())).trans
    (TensorProduct.lid ℂ (Space D))

theorem oneLinkEquiv_symm_apply (f : Space D) : (oneLinkEquiv D).symm f =
    PiTensorProduct.tprod ℂ (fun _ : Unit ↦ (1 : ℂ)) ⊗ₜ
      PiTensorProduct.tprod ℂ (fun _ : Unit ↦ f) := by
  rw [LinearEquiv.symm_apply_eq]
  simp [oneLinkEquiv, PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem wave_oneLinkEquiv_symm (f : Space D) (u : Unit → G) :
    wave ((oneLinkEquiv D).symm f) u = f.val (u ()) := by
  rw [wave_eq, oneLinkEquiv_symm_apply, value_tmul_tprod, map_smul, scalar_tprod_one]
  simp

theorem linkEmb_oneLinkEquiv_symm (A : Module.End ℂ (Space D)) (f : Space D) :
    (system oneLink (noMatter Unit D)).linkEmb () A ((oneLinkEquiv D).symm f) =
      (oneLinkEquiv D).symm (A f) := by
  rw [oneLinkEquiv_symm_apply, oneLinkEquiv_symm_apply]
  have h : siteEnd () A (PiTensorProduct.tprod ℂ fun _ : Unit ↦ f) =
      PiTensorProduct.tprod ℂ fun _ : Unit ↦ A f := by
    rw [siteEnd_tprod]
    exact congrArg _ (funext fun x ↦ Function.update_self ..)
  rw [← h]
  exact LinearMap.lTensor_tmul _ _ _ _

section Haar

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

theorem latticeInner_oneLinkEquiv_symm (f f' : Space D) :
    latticeInner (noMatterBasis Unit) μ ((oneLinkEquiv D).symm f) ((oneLinkEquiv D).symm f') =
      haarInner μ hD hU f f' := by
  rw [latticeInner_eq_wave, haarInner_eq]
  simp only [wave_oneLinkEquiv_symm]
  exact (measurePreserving_funUnique μ Unit).integral_comp'
    (g := fun g ↦ star (f.val g) * f'.val g)

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
  {T : ι → lieAlgebra D} (hTh : ∀ i, (T i).val.IsHermitian)

include hTh in
/-- **The diamagnetic inequality of one link.** For a representative function `f` and `η > 0` there
is a representative function `w ≥ |f|` with `‖w‖² ≤ ‖f‖² + η` and `⟨w, C w⟩ ≤ ⟨f, C f⟩ + η`. -/
theorem exists_diamagnetic_link (f : Space D) {η : ℝ} (hη : 0 < η) :
    ∃ w : Space D, (∀ g, ∃ r : ℝ, ‖f.val g‖ ≤ r ∧ w.val g = r) ∧
      (haarInner μ hD hU w w).re ≤ (haarInner μ hD hU f f).re + η ∧
      (haarInner μ hD hU w (casimir T w)).re ≤ (haarInner μ hD hU f (casimir T f)).re + η := by
  classical
  obtain ⟨ψ, h1, -, h2, h3⟩ := exists_diamagnetic (Λ := oneLink) (P := Empty) (V := Unit)
    (E := Unit) μ hU T hTh Empty.elim (fun p ↦ p.elim) hD (a := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    ((oneLinkEquiv D).symm f) hη
  obtain ⟨w, rfl⟩ := (oneLinkEquiv D).symm.surjective ψ
  have hH : ∀ f : Space D, couplingHamiltonian oneLink (noMatter Unit D) T (fun _ ↦ 1)
      (Empty.elim : Empty → ℂ) (fun p ↦ p.elim) ((oneLinkEquiv D).symm f) =
        (oneLinkEquiv D).symm (casimir T f) := fun f ↦ by
    rw [couplingHamiltonian, GaugeSystem.electric]
    simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_one, one_smul,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact linkEmb_oneLinkEquiv_symm _ f
  simp only [hH, latticeInner_oneLinkEquiv_symm μ hD hU] at h2 h3
  refine ⟨w, fun g ↦ ?_, h2, h3⟩
  obtain ⟨r, hr, hr'⟩ := h1 fun _ ↦ g
  rw [wave_oneLinkEquiv_symm] at hr hr'
  exact ⟨r, hr, hr'⟩

/-! ### The resolvent -/

include μ hD hU hTh in
/-- **The resolvent of the electric energy preserves positive functions**: if `v + c C v ≥ 0` with
`c ≥ 0` then `v ≥ 0`. -/
theorem nonneg_of_add_casimir_nonneg {c : ℝ} (hc : 0 ≤ c) {v : Space D}
    (hv : ∀ g, 0 ≤ (v + (c : ℂ) • casimir T v).val g) (g : G) : 0 ≤ v.val g := by
  set f := v + (c : ℂ) • casimir T v with hf
  have hcont : Continuous fun g ↦ (‖v.val g‖ - (v.val g).re) ^ 2 :=
    ((RepFunctions.continuous hD v).norm.sub
      (Complex.continuous_re.comp (RepFunctions.continuous hD v))).pow 2
  have key : ∀ η > 0, ∫ g, (‖v.val g‖ - (v.val g).re) ^ 2 ∂μ ≤ (1 + c) * η := fun η hη ↦ by
    obtain ⟨w, hw, hw2, hw3⟩ := exists_diamagnetic_link μ hD hU hTh v hη
    have hlin : (haarInner μ hD hU v f).re ≤ (haarInner μ hD hU w f).re := by
      rw [haarInner_eq, haarInner_eq]
      have hint : ∀ x : Space D, Integrable (fun g ↦ star (x.val g) * f.val g) μ := fun x ↦
        RepFunctions.integrable μ hD (conj hU x * f)
      refine (integral_re (hint v)).symm.trans_le ((integral_mono (hint v).re (hint w).re
        fun g ↦ ?_).trans_eq (integral_re (hint w)))
      obtain ⟨r, hr, hr'⟩ := hw g
      obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (hv g)
      have h3 := (Complex.re_le_norm (v.val g)).trans hr
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.star_def, Complex.conj_re, hr',
        Complex.ofReal_re, ← h2, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right h3 h1
    -- the energy of the difference
    set d := w - v with hd
    have hwv : w = v + d := by rw [hd]; abel
    have hs : (haarInner μ hD hU v d).re = (haarInner μ hD hU d v).re := by
      rw [← star_haarInner μ hD hU v d]; rfl
    have hsC : (haarInner μ hD hU v (casimir T d)).re = (haarInner μ hD hU d (casimir T v)).re := by
      rw [← haarInner_casimir_comm μ hD hU hTh, ← star_haarInner μ hD hU d]; rfl
    have hd0 := haarInner_casimir_nonneg μ hD hU hTh d
    have hd1 : (haarInner μ hD hU d d).re ≤ (1 + c) * η := by
      have h1 : 0 ≤ (haarInner μ hD hU d f).re := by
        have := hlin
        rw [hwv, haarInner_add_left, Complex.add_re] at this
        linarith
      rw [hf, haarInner_add_right, haarInner_smul_right, Complex.add_re,
        Complex.re_ofReal_mul] at h1
      rw [hwv] at hw2 hw3
      simp only [map_add, haarInner_add_left, haarInner_add_right, Complex.add_re] at hw2 hw3
      rw [hs] at hw2
      rw [hsC] at hw3
      nlinarith [mul_le_mul_of_nonneg_left hw3 hc, mul_nonneg hc hd0]
    refine le_trans ?_ hd1
    rw [haarInner_self, Complex.ofReal_re]
    refine integral_mono (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (((RepFunctions.continuous hD d).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)) fun g ↦ ?_
    obtain ⟨r, hr, hr'⟩ := hw g
    have h1 : d.val g = (r : ℂ) - v.val g := by rw [hd, ← hr']; rfl
    have h2 : r - (v.val g).re ≤ ‖d.val g‖ := by
      refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
      rw [h1, Complex.sub_re, Complex.ofReal_re]
    exact pow_le_pow_left₀ (sub_nonneg.2 (Complex.re_le_norm _)) (by linarith) 2
  have h0 : ∫ g, (‖v.val g‖ - (v.val g).re) ^ 2 ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := key (ε / (1 + c)) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : (1 + c) ≠ 0), ← zero_add ε] at h
  have h1 : (‖v.val g‖ - (v.val g).re) ^ 2 = 0 := by
    by_contra hg
    exact absurd h0 (not_le.2 (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ)
      (.of_compactSpace _) (fun g ↦ sq_nonneg _) hg))
  have h2 : (v.val g).re = ‖v.val g‖ := by
    have := pow_eq_zero_iff two_ne_zero |>.1 h1
    linarith
  exact Complex.nonneg_iff.2 ⟨h2 ▸ norm_nonneg _, ((Complex.abs_re_eq_norm.1
    (by rw [h2, abs_of_nonneg (norm_nonneg _)]))).symm⟩

/-! ### The heat semigroup -/

section Heat

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)

include μ hD hU hTh hev hev0

/-- **The heat semigroup of a link preserves positive functions**, on representative functions. -/
theorem heat_nonneg {s : ℝ} (hs : 0 ≤ s) {f : Space D} (hf : ∀ g, 0 ≤ f.val g) (g : G) :
    0 ≤ (diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val g := by
  classical
  have hval : ∀ (w : κ → ℂ), (diagonalEnd b w f).val g =
      ∑ k ∈ (b.repr f).support, w k * b.repr f k * (b k).val g := fun w ↦ by
    rw [eq_sum_repr_of_mem (b := b) (F := (b.repr f).support) (f := diagonalEnd b w f) fun k hk ↦
      Finsupp.mem_support_iff.2 fun h ↦ hk (by rw [repr_diagonalEnd, h, mul_zero])]
    refine (sum_smul_apply _ _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [repr_diagonalEnd]
  -- the powers of the resolvent
  have hpow : ∀ m j : ℕ, ∀ g, 0 ≤
      (diagonalEnd b (fun k ↦ ((((1 + s * ev k / (m + 1))⁻¹) ^ j : ℝ) : ℂ)) f).val g := fun m j ↦ by
    induction j with
    | zero =>
      have h : diagonalEnd b (fun k ↦ ((((1 + s * ev k / (m + 1))⁻¹) ^ 0 : ℝ) : ℂ)) f = f := by
        refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
        rw [repr_diagonalEnd, pow_zero, Complex.ofReal_one, one_mul]
      rw [h]
      exact hf
    | succ j ih =>
      refine nonneg_of_add_casimir_nonneg μ hD hU hTh (c := s / (m + 1)) (by positivity) ?_
      suffices h : ∀ v w : Space D, v = w → (∀ g, 0 ≤ w.val g) → ∀ g, 0 ≤ v.val g from h _ _ ?_ ih
      swap
      · rintro v w rfl h
        exact h
      refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
      have h3 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
        rw [hev, diagonalEnd_basis]
      have h4 : (1 + s * ev k / (m + 1)) ≠ 0 := by
        have := hev0 k
        positivity
      have h5 : (1 + s * ev k / (m + 1))⁻¹ ^ (j + 1) + s / (m + 1) *
          (ev k * (1 + s * ev k / (m + 1))⁻¹ ^ (j + 1)) = (1 + s * ev k / (m + 1))⁻¹ ^ j := by
        calc _ = (1 + s * ev k / (m + 1))⁻¹ ^ j *
              ((1 + s * ev k / (m + 1))⁻¹ * (1 + s * ev k / (m + 1))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ h4, mul_one]
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, h3]
      simp only [repr_diagonalEnd, smul_eq_mul]
      rw [← h5]
      push_cast
      ring
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      (diagonalEnd b (fun k ↦ ((((1 + s * ev k / (m + 1))⁻¹) ^ (m + 1) : ℝ) : ℂ)) f).val g)
      Filter.atTop (nhds ((diagonalEnd b (fun k ↦ (Real.exp (-(s * ev k)) : ℂ)) f).val g)) := by
    simp only [hval]
    refine tendsto_finsetSum _ fun k _ ↦ Filter.Tendsto.mul_const _ (Filter.Tendsto.mul_const _ ?_)
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have h1 := ((Real.tendsto_one_add_div_pow_exp (s * ev k)).comp
      (Filter.tendsto_add_atTop_nat 1)).inv₀ (Real.exp_pos _).ne'
    rw [Real.exp_neg]
    refine h1.congr fun m ↦ ?_
    simp [inv_pow]
  exact ge_of_tendsto' hlim fun m ↦ hpow m (m + 1) g

end Heat

/-! ### The heat kernel -/

omit [IsTopologicalGroup G] [Group G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
/-- A real continuous function with nonnegative integrals against the nonnegative continuous
functions is nonnegative. -/
theorem nonneg_of_integral_mul_nonneg [IsFiniteMeasure μ] {r : G → ℝ} (hr : Continuous r)
    (h : ∀ φ : G → ℝ, Continuous φ → (∀ g, 0 ≤ φ g) → 0 ≤ ∫ g, r g * φ g ∂μ) (g : G) : 0 ≤ r g := by
  by_contra! hg
  have hc : Continuous fun g ↦ (max (-r g) 0) ^ 2 := (hr.neg.max continuous_const).pow 2
  have h1 := h (fun g ↦ max (-r g) 0) (hr.neg.max continuous_const) fun g ↦ le_max_right _ _
  have h2 : ∀ g, r g * max (-r g) 0 = -(max (-r g) 0) ^ 2 := fun g ↦ by
    rcases le_total (r g) 0 with h | h
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  simp only [h2, integral_neg] at h1
  have h3 := hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) (x := g)
    (.of_compactSpace _) (fun g ↦ sq_nonneg _) (pow_ne_zero 2 (by
      rw [max_eq_left (by linarith)]
      linarith))
  linarith

omit [μ.IsMulLeftInvariant] in
include hD hU in
/-- **Positivity is tested by the representative functions**: a continuous function whose integrals
against the nonnegative representative functions are nonnegative is nonnegative. -/
theorem nonneg_of_integral_mul_space (hinj : Function.Injective D) {K : G → ℂ}
    (hK : Continuous K)
    (h : ∀ f : Space D, (∀ g, 0 ≤ f.val g) → 0 ≤ ∫ g, K g * f.val g ∂μ) (g : G) : 0 ≤ K g := by
  have hint : ∀ F : G → ℂ, Continuous F → Integrable F μ := fun F hF ↦
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  set K' : C(G, ℂ) := ⟨K, hK⟩ with hK'
  have hcont : Continuous fun F : C(G, ℂ) ↦ ∫ g, (K' * (star F * F)) g ∂μ := by
    have h1 : LipschitzWith 1 fun F : C(G, ℂ) ↦ ∫ g, F g ∂μ := by
      refine LipschitzWith.of_dist_le_mul fun F F' ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        ← integral_sub (hint _ F.continuous) (hint _ F'.continuous)]
      refine (norm_integral_le_of_norm_le_const (C := ‖F - F'‖)
        (.of_forall fun g ↦ (F - F').norm_coe_le_norm g)).trans_eq ?_
      rw [probReal_univ, mul_one]
    exact h1.continuous.comp (continuous_const.mul (continuous_star.mul continuous_id))
  have hall : ∀ F : C(G, ℂ), 0 ≤ ∫ g, (K' * (star F * F)) g ∂μ := fun F ↦ by
    refine (denseRange_toContinuousMap hD hU hinj).induction_on F
      (isClosed_Ici.preimage hcont) fun f ↦ ?_
    exact h (conj hU f * f) fun g ↦ star_mul_self_nonneg (f.val g)
  have hφ : ∀ φ : G → ℝ, Continuous φ → (∀ g, 0 ≤ φ g) → 0 ≤ ∫ g, K g * φ g ∂μ := fun φ hc h0 ↦ by
    have h1 := hall ⟨fun g ↦ (Real.sqrt (φ g) : ℂ),
      Complex.continuous_ofReal.comp hc.sqrt⟩
    refine h1.trans_eq (integral_congr_ae (.of_forall fun g ↦ ?_))
    change K g * (star (Real.sqrt (φ g) : ℂ) * (Real.sqrt (φ g) : ℂ)) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 g)]
  have hi : ∀ φ : G → ℝ, Continuous φ → Integrable (fun g ↦ K g * (φ g : ℂ)) μ := fun φ hc ↦
    hint _ (hK.mul (Complex.continuous_ofReal.comp hc))
  have hre : ∀ φ : G → ℝ, Continuous φ →
      ∫ g, (K g).re * φ g ∂μ = (∫ g, K g * φ g ∂μ).re := fun φ hc ↦ by
    refine Eq.trans ?_ (integral_re (hi φ hc))
    exact integral_congr_ae (.of_forall fun g ↦ (Complex.re_mul_ofReal _ _).symm)
  have him : ∀ φ : G → ℝ, Continuous φ →
      ∫ g, (K g).im * φ g ∂μ = (∫ g, K g * φ g ∂μ).im := fun φ hc ↦ by
    refine Eq.trans ?_ (integral_im (hi φ hc))
    exact integral_congr_ae (.of_forall fun g ↦ (Complex.im_mul_ofReal _ _).symm)
  have h1 := nonneg_of_integral_mul_nonneg μ (Complex.continuous_re.comp hK) (fun φ hc h0 ↦ by
    simp only [Function.comp_apply]
    rw [hre φ hc]
    exact (Complex.nonneg_iff.1 (hφ φ hc h0)).1) g
  have h2 := nonneg_of_integral_mul_nonneg μ (Complex.continuous_im.comp hK) (fun φ hc h0 ↦ by
    simp only [Function.comp_apply]
    rw [him φ hc]
    exact (Complex.nonneg_iff.1 (hφ φ hc h0)).2.le) g
  have h3 := nonneg_of_integral_mul_nonneg μ (Complex.continuous_im.comp hK).neg (fun φ hc h0 ↦ by
    simp only [Pi.neg_apply, Function.comp_apply, neg_mul, integral_neg]
    rw [him φ hc, ← (Complex.nonneg_iff.1 (hφ φ hc h0)).2, neg_zero]) g
  exact Complex.nonneg_iff.2 ⟨h1, le_antisymm h2 (neg_nonneg.1 h3)⟩

include hD hU hTh in
/-- **The heat kernel of a link is nonnegative.** -/
theorem heatKernel_nonneg [DecidableEq ι] (hinj : Function.Injective D) (hT : IsColourBasis T)
    {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsum : Summable fun k ↦ Real.exp (-(s * ev k))) (u v : G) :
    0 ≤ limitKernel b hfin (fun x ↦ Real.exp (-(s * x))) u v := by
  have hw : ∀ x, 0 ≤ Real.exp (-(s * x)) := fun x ↦ (Real.exp_pos _).le
  have hc := (continuous_limitKernel hb hev hT hfin hw hsum).comp
    (continuous_id.prodMk (continuous_const (y := v)))
  exact nonneg_of_integral_mul_space μ hD hU hinj hc (fun f hf ↦
    (heat_nonneg μ hD hU hTh hev hev0 hs hf v).trans_eq
      (integral_limitKernel_mul hb hev hT hfin hw hsum f v).symm) u

end Haar

end YangMills

end LGT
