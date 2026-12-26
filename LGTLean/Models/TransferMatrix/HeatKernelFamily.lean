/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.HeatEstimates
import LGTLean.Models.YangMills.HeatDensity
import LGTLean.Realization.UnitaryLinkHaar

/-!
# The heat kernel of the electric energy of `SU(N)` is a heat family

Let `p_s(u) = K_s(1, u)` be the kernel of `e^{-s E²}` on `SU(N)`, with the electric energy
`E² = Σ_a E_a²` of a link for a Hermitian colour basis (`LGT.YangMills.heatDensity`). The densities
`p_s` form a heat family (`LGT.TransferMatrix.isHeatFamily_heatDensity`): in particular
`p_s(1) ν(B(√s)) ≤ C` for `s ≤ 1`.

*Proof of the last bound* (`LGT.TransferMatrix.exists_upper_of_modulus`). By the modulus of
continuity `p_s ≥ p_s(1) - C ε² p_{s/2}(1)` on the ball of radius `ε √s`, and `∫ p_s = 1`. So
`Φ(s) = p_s(1) ν(B(ε √s))` satisfies `Φ(s) ≤ 1 + θ Φ(s/2)` with `θ = C ε² A`, where `A` is the
doubling constant. For small `ε` the iteration converges, since `p_s(1)` grows at most like a power
of `1/s`.
-/

open Matrix MeasureTheory Set Filter Topology ManyBody
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

/-- A recursion `Φ(s) ≤ 1 + θ Φ(s/2)` with at most polynomial growth at `0`. -/
theorem le_two_of_half_recursion {Φ : ℝ → ℝ} {θ Z : ℝ} {d : ℕ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hθd : θ * 2 ^ d ≤ 1 / 2) (hZ : 0 ≤ Z) (h : ∀ s, 0 < s → s ≤ 1 → Φ s ≤ 1 + θ * Φ (s / 2))
    (hg : ∀ s, 0 < s → Φ s ≤ Z * (1 + 1 / s) ^ d) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Φ s ≤ 2 := by
  have h1 : ∀ m : ℕ, Φ s ≤ 2 * (1 - θ ^ m) + θ ^ m * Φ (s / 2 ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : s / 2 ^ m ≤ 1 := (div_le_self hs.le (one_le_pow₀ one_le_two)).trans hs1
      have h3 := h (s / 2 ^ m) (by positivity) h2
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hθ m)
      have h5 : s / 2 ^ m / 2 = s / 2 ^ (m + 1) := by rw [pow_succ, div_div]
      rw [h5] at h4
      have h6 : θ ^ (m + 1) = θ ^ m * θ := pow_succ _ _
      have h7 := mul_le_mul_of_nonneg_left hθ1 (pow_nonneg hθ m)
      rw [h6]
      nlinarith
  have h2 : ∀ m : ℕ, Φ s ≤ 2 + Z * (1 + 1 / s) ^ d * (1 / 2) ^ m := fun m ↦ by
    have h3 := hg (s / 2 ^ m) (by positivity)
    have h4 : 1 + 1 / (s / 2 ^ m) ≤ 2 ^ m * (1 + 1 / s) := by
      have h5 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have h6 : 1 / (s / 2 ^ m) = 2 ^ m * (1 / s) := by field_simp
      rw [h6, mul_add, mul_one]
      linarith
    have h5 : (1 + 1 / (s / 2 ^ m)) ^ d ≤ (2 ^ m * (1 + 1 / s)) ^ d :=
      pow_le_pow_left₀ (by positivity) h4 d
    have h6 : θ ^ m * Φ (s / 2 ^ m) ≤ Z * (1 + 1 / s) ^ d * (1 / 2) ^ m := by
      calc _ ≤ θ ^ m * (Z * (2 ^ m * (1 + 1 / s)) ^ d) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h5 hZ)) (pow_nonneg hθ m)
        _ = Z * (1 + 1 / s) ^ d * (θ * 2 ^ d) ^ m := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m d]
            ring
        _ ≤ _ := by gcongr
    have h7 := h1 m
    have h8 := pow_nonneg hθ m
    linarith
  have h3 : Tendsto (fun m : ℕ ↦ 2 + Z * (1 + 1 / s) ^ d * (1 / 2) ^ m) atTop
      (𝓝 (2 + Z * (1 + 1 / s) ^ d * 0)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _)
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto' h3 h2

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- **The bound on the diagonal** from the modulus of continuity: `p_s(1) ν(B(√s)) ≤ C`. -/
theorem exists_upper_of_modulus {p : ℝ → specialUnitaryGroup n ℂ → ℝ}
    (hc : ∀ s, 0 < s → Continuous (p s)) (h0 : ∀ s, 0 < s → ∀ u, 0 ≤ p s u)
    (h1 : ∀ s, 0 < s → ∫ u, p s u ∂ν = 1)
    (hmod : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → ∀ u,
      p s 1 - p s u ≤ C * dist1 u ^ 2 / s * p (s / 2) 1)
    (hg : ∃ (Z : ℝ) (d : ℕ), 0 ≤ Z ∧ ∀ s, 0 < s → p s 1 ≤ Z * (1 + 1 / s) ^ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → p s 1 * ν.real (groupBall (√s)) ≤ C := by
  obtain ⟨C, hC, hm⟩ := hmod
  obtain ⟨Z, d, hZ, hg⟩ := hg
  obtain ⟨A, hA, hd⟩ := exists_groupBall_le (n := n) ν (√2)
  set θ : ℝ := 1 / 2 / 2 ^ d with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 2 := div_le_self (by norm_num) (one_le_pow₀ one_le_two)
  set ε := √(θ / (C * A)) with hε
  have hε2 : ε ^ 2 = θ / (C * A) := Real.sq_sqrt (by positivity)
  have hε0 : 0 < ε := Real.sqrt_pos.2 (by positivity)
  obtain ⟨A', hA', hd'⟩ := exists_groupBall_le (n := n) ν ε⁻¹
  have hle : ∀ r : ℝ, ν.real (groupBall (n := n) r) ≤ 1 := fun r ↦ measureReal_le_one
  have hrec : ∀ s, 0 < s → s ≤ 1 → p s 1 * ν.real (groupBall (n := n) (ε * √s)) ≤
      1 + θ * (p (s / 2) 1 * ν.real (groupBall (n := n) (ε * √(s / 2)))) := fun s hs hs1 ↦ by
    have hh := half_pos hs
    set V := ν.real (groupBall (n := n) (ε * √s)) with hV
    have hms := (isClosed_groupBall (n := n) (ε * √s)).measurableSet
    have hP := h0 _ hh 1
    -- the lower bound on the ball
    have h2 : ∀ u, (groupBall (ε * √s)).indicator
        (fun _ ↦ p s 1 - C * ε ^ 2 * p (s / 2) 1) u ≤ p s u := fun u ↦ by
      by_cases hu : u ∈ groupBall (ε * √s)
      · rw [indicator_of_mem hu]
        have h3 := hm s hs hs1 u
        have h4 : dist1 u ^ 2 ≤ ε ^ 2 * s := by
          calc _ ≤ (ε * √s) ^ 2 := pow_le_pow_left₀ (dist1_nonneg _) hu 2
            _ = _ := by rw [mul_pow, Real.sq_sqrt hs.le]
        have h5 : C * dist1 u ^ 2 / s * p (s / 2) 1 ≤ C * ε ^ 2 * p (s / 2) 1 := by
          refine mul_le_mul_of_nonneg_right ?_ hP
          rw [div_le_iff₀ hs, mul_assoc]
          exact mul_le_mul_of_nonneg_left h4 hC.le
        linarith
      · rw [indicator_of_notMem hu]
        exact h0 s hs u
    have h3 := integral_mono ((integrable_const _).indicator hms)
      (integrable_of_continuous_group ν (hc s hs)) h2
    rw [integral_indicator_const _ hms, h1 s hs, smul_eq_mul, ← hV] at h3
    have h4 : V ≤ A * ν.real (groupBall (n := n) (ε * √(s / 2))) := by
      have h5 := hd (ε * √(s / 2)) (mul_pos hε0 (Real.sqrt_pos.2 hh))
      have h6 : √2 * (ε * √(s / 2)) = ε * √s := by
        rw [mul_left_comm, ← Real.sqrt_mul zero_le_two, mul_div_cancel₀ s two_ne_zero]
      rwa [h6] at h5
    have h5 : C * ε ^ 2 * p (s / 2) 1 * V ≤
        θ * (p (s / 2) 1 * ν.real (groupBall (n := n) (ε * √(s / 2)))) := by
      calc _ ≤ C * ε ^ 2 * p (s / 2) 1 * (A * ν.real (groupBall (n := n) (ε * √(s / 2)))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by
            rw [hε2]
            field_simp
    linarith
  refine ⟨2 * A', by positivity, fun s hs hs1 ↦ ?_⟩
  have h2 := le_two_of_half_recursion (Φ := fun s ↦ p s 1 * ν.real (groupBall (n := n) (ε * √s)))
    (d := d) hθ0.le hθ1 (by rw [hθ, div_mul_cancel₀ _ (by positivity)]) hZ hrec
    (fun s hs ↦ (mul_le_of_le_one_right (h0 s hs 1) (hle _)).trans (hg s hs)) hs hs1
  have h3 := hd' (ε * √s) (mul_pos hε0 (Real.sqrt_pos.2 hs))
  rw [inv_mul_cancel_left₀ hε0.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (h0 s hs 1)
  beta_reduce at h2
  nlinarith

/-! ### The heat kernel -/

open RepFunctions YangMills

/-- The square of the distance from the identity is a representative function. -/
theorem exists_dist1_sq : ∃ f : Space (specialUnitaryHom n),
    ∀ u, f.val u = ((dist1 u ^ 2 : ℝ) : ℂ) := by
  classical
  set h : n → n → Space (specialUnitaryHom n) := fun i j ↦
    coeff _ i j - algebraMap ℂ _ ((1 : Matrix n n ℂ) i j) with hh
  have hv : ∀ i j u, (h i j).val u = ((u : Matrix n n ℂ) - 1) i j := fun i j u ↦ rfl
  refine ⟨∑ q : n × n, (1 : ℂ) • (conj specialUnitaryHom_mem_unitaryGroup (h q.1 q.2) * h q.1 q.2),
    fun u ↦ ?_⟩
  rw [sum_smul_apply]
  have h1 : dist1 u ^ 2 = ∑ q : n × n, ‖((u : Matrix n n ℂ) - 1) q.1 q.2‖ ^ 2 := by
    rw [dist1, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
      Fintype.sum_prod_type]
    simp only [Real.rpow_two]
  rw [h1]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [one_mul]
  change star ((h q.1 q.2).val u) * (h q.1 q.2).val u = _
  rw [hv]
  exact Complex.conj_mul' _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ}

variable (ν) in
/-- **The heat kernel of the electric energy of a link is a heat family**, for `SU(N)`, a Hermitian
colour basis `T`, and an orthonormal basis `b` of eigenfunctions of `E²`, with eigenvalues `ev`. -/
theorem isHeatFamily_heatDensity (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)
    (hb : ∀ f f', haarInner ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup f f' =
      basisInner b f f') (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) : IsHeatFamily ν (heatDensity b hfin) := by
  obtain ⟨Z, hZ, hsumle⟩ := exists_sum_exp_casimir_le_pow ν continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT
  have hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)) := fun s hs ↦
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (hsumle hb hev hev0 hs)
  have hinj : Function.Injective (specialUnitaryHom n) := Subtype.val_injective
  have hc := fun s (hs : 0 < s) ↦ continuous_heatDensity hb hev hT hfin hsum hs
  have h0 := fun s (hs : 0 < s) ↦ heatDensity_nonneg hb hev hT hfin hev0 hsum hTh hinj hs
  have h1 := fun s (hs : 0 < s) ↦ integral_heatDensity hb hev hT hfin hev0 hsum hTh hinj hs
  have hmod : ∃ C : ℝ, 0 < C ∧ ∀ s, 0 < s → s ≤ 1 → ∀ u, heatDensity b hfin s 1 -
      heatDensity b hfin s u ≤ C * dist1 u ^ 2 / s * heatDensity b hfin (s / 2) 1 := by
    obtain ⟨C, hC, h⟩ := exists_heatDensity_sub_le hb hev hT hfin hev0 hsum hTh hinj
    refine ⟨C, hC, fun s hs hs1 u ↦ (h s hs hs1 u).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (h0 _ (half_pos hs) 1)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) hs.le
    exact pow_le_pow_left₀ (@norm_nonneg _
      (Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup) _)
      (l2_opNorm_le_frobenius_norm _) 2
  have hg : ∃ (Z : ℝ) (d : ℕ), 0 ≤ Z ∧ ∀ s, 0 < s →
      heatDensity b hfin s 1 ≤ Z * (1 + 1 / s) ^ d := by
    refine ⟨Z, 2 * Fintype.card n ^ 2, zero_le_one.trans hZ, fun s hs ↦ ?_⟩
    rw [heatDensity_one hb hev hT hfin hsum hs]
    exact Real.tsum_le_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (hsumle hb hev hev0 hs)
  refine ⟨hc, h0, h1, fun s hs ↦ heatDensity_conj hb hev hT hfin hsum hs,
    fun s hs ↦ heatDensity_inv hb hev hT hfin hsum hs,
    fun s t hs ht ↦ heatDensity_add hb hev hT hfin hev0 hsum hTh hinj hs ht,
    fun s hs ↦ heatDensity_le_one hb hev hT hfin hsum hs, ?_, hmod,
    exists_upper_of_modulus hc h0 h1 hmod hg⟩
  obtain ⟨f, hf⟩ := exists_dist1_sq (n := n)
  obtain ⟨C, hC, h⟩ := exists_integral_heatDensity_mul_le hb hev hT hfin hev0 hsum hTh hinj f
    (by rw [hf]; simp [dist1])
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  have h2 := h s hs
  simp only [hf, ← Complex.ofReal_mul] at h2
  rw [integral_complex_ofReal, Complex.norm_real] at h2
  exact (le_abs_self _).trans h2

end LGT.TransferMatrix
