/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.PolarEstimate

/-!
# The derivative of the potential of an orbifold link near its zero set

For a complex `N × N` matrix `Z` let `V(Z) = ‖Z Zᴴ - 1‖² + κ |det Z - 1|²` be the potential of an
orbifold link (`linkPotential κ`, Frobenius norm), `defect Z = Z Zᴴ - 1`, and
`⟨A, B⟩ = Re Tr (Aᴴ B)` (`inn`, all in `LinkPotential.lean`). For `κ > 0` the zero set of `V` is
`SU(N)`. The main theorem gives, for `κ > 0`, a constant `a` depending on `N` and `κ` only, such
that for `‖Z Zᴴ - 1‖ ≤ 1`, up to errors of size `a V(Z)` (times `‖Y‖` in the first line),

* `DV(Z)[Y] ≈ 4 ⟨(Z Zᴴ - 1) Z, Y⟩ + 2 κ (Re (det Z - 1) ⟨Z, Y⟩ + Im (det Z - 1) ⟨i Z, Y⟩)`,
* `DV(Z)[Z] ≈ (8 + 2 κ N) Re (det Z - 1)` and `DV(Z)[i Z] ≈ 2 κ N Im (det Z - 1)`,
* `Tr (Z Zᴴ - 1) ≈ 2 Re (det Z - 1)`.

These relations recover the displacement of `Z` from `SU(N)` from the derivative of `V`
(`LinkCertificate.lean`). The last one is the expansion of `|det Z|² = det (1 + (Z Zᴴ - 1))` to
second order.

## Main results

* `LGT.Orbifold.exists_det_one_add_bound`: `Re det (1 + P) = 1 + Re Tr P + O(‖P‖²)` for `‖P‖ ≤ 1`.
* `LGT.Orbifold.exists_trace_defect_bound`: the trace of the defect to second order.
* `LGT.Orbifold.exists_fderiv_bounds`: the four estimates above.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {m : WithTop ℕ∞}

/-! ### Traces -/

theorem norm_one_sq : ‖(1 : Matrix n n ℂ)‖ ^ 2 = Fintype.card n := by
  rw [← inn_self, inn]; simp

/-- `‖Z‖² = N + Tr (Z Zᴴ - 1)`. -/
theorem inn_self_eq (Z : Matrix n n ℂ) :
    inn Z Z = Fintype.card n + (trace (defect Z)).re := by
  rw [inn, trace_mul_comm, defect, trace_sub, trace_one]; simp

theorem inn_defect_mul (Z A : Matrix n n ℂ) :
    inn (defect Z * Z) (A * Z) =
      (trace (defect Z * A)).re + (trace (defect Z * A * defect Z)).re := by
  rw [inn, conjTranspose_mul, defect_conjTranspose]
  have : trace (Zᴴ * defect Z * (A * Z)) = trace (defect Z * A * (Z * Zᴴ)) := by
    rw [Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  have h2 : Z * Zᴴ = 1 + defect Z := by simp [defect]
  rw [this, h2, Matrix.mul_add, Matrix.mul_one, trace_add, Complex.add_re]

theorem inn_defect_mul_self (Z : Matrix n n ℂ) :
    inn (defect Z * Z) Z = (trace (defect Z)).re + ‖defect Z‖ ^ 2 := by
  have h := inn_defect_mul Z 1
  rw [Matrix.one_mul, Matrix.mul_one] at h
  rw [h, ← inn_self, inn, defect_conjTranspose]

omit [DecidableEq n] in
/-- Traces of Hermitian matrices are real. -/
theorem im_trace_eq_zero {A : Matrix n n ℂ} (hA : Aᴴ = A) : (trace A).im = 0 := by
  have h := trace_conjTranspose A
  rw [hA] at h
  exact Complex.conj_eq_iff_im.1 h.symm

omit [DecidableEq n] in
theorem inn_I_smul (A B : Matrix n n ℂ) : inn A (Complex.I • B) = -(trace (Aᴴ * B)).im := by
  rw [inn, Matrix.mul_smul, trace_smul, smul_eq_mul]; simp

theorem inn_defect_mul_I (Z : Matrix n n ℂ) : inn (defect Z * Z) (Complex.I • Z) = 0 := by
  rw [inn_I_smul, neg_eq_zero]
  have : trace ((defect Z * Z)ᴴ * Z) = trace (Zᴴ * defect Z * Z) := by
    rw [conjTranspose_mul, defect_conjTranspose]
  rw [this]
  exact im_trace_eq_zero (by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, defect_conjTranspose,
      Matrix.mul_assoc])

omit [DecidableEq n] in
theorem inn_self_I (Z : Matrix n n ℂ) : inn Z (Complex.I • Z) = 0 := by
  rw [inn_I_smul, neg_eq_zero]
  exact im_trace_eq_zero (by rw [conjTranspose_mul, conjTranspose_conjTranspose])

theorem inn_I_I (Z : Matrix n n ℂ) : inn (Complex.I • Z) (Complex.I • Z) = inn Z Z := by
  rw [inn_self, inn_self, norm_I_smul]

theorem abs_trace_defect_le (Z : Matrix n n ℂ) :
    |(trace (defect Z)).re| ≤ ‖(1 : Matrix n n ℂ)‖ * ‖defect Z‖ := by
  have h := abs_inn_le (1 : Matrix n n ℂ) (defect Z)
  rwa [inn, conjTranspose_one, Matrix.one_mul] at h

theorem norm_sq_le (Z : Matrix n n ℂ) :
    ‖Z‖ ^ 2 ≤ ‖(1 : Matrix n n ℂ)‖ ^ 2 + ‖(1 : Matrix n n ℂ)‖ * ‖defect Z‖ := by
  rw [← inn_self, inn_self_eq, norm_one_sq]
  linarith [abs_trace_defect_le Z, le_abs_self (trace (defect Z)).re]

/-- If `‖Z Zᴴ - 1‖ ≤ 1`, then `‖Z‖ ≤ ‖1‖ + 1 = √N + 1`. -/
theorem norm_le_of_defect_le_one {Z : Matrix n n ℂ} (hZ : ‖defect Z‖ ≤ 1) :
    ‖Z‖ ≤ ‖(1 : Matrix n n ℂ)‖ + 1 := by
  have h := norm_sq_le Z
  have h1 := norm_nonneg (1 : Matrix n n ℂ)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith

/-- `‖(Z Zᴴ - 1) Z‖² ≥ ‖Z Zᴴ - 1‖² - ‖Z Zᴴ - 1‖³`. -/
theorem norm_defect_mul_sq_ge (Z : Matrix n n ℂ) :
    ‖defect Z‖ ^ 2 - ‖defect Z‖ ^ 3 ≤ ‖defect Z * Z‖ ^ 2 := by
  have h1 : ‖defect Z * Z‖ ^ 2 = ‖defect Z‖ ^ 2 + inn (defect Z * defect Z) (defect Z) := by
    rw [← inn_self, inn_defect_mul, ← inn_self, inn, inn, conjTranspose_mul, defect_conjTranspose]
  have h2 : |inn (defect Z * defect Z) (defect Z)| ≤ ‖defect Z‖ ^ 3 := by
    refine (abs_inn_le _ _).trans ?_
    calc _ ≤ ‖defect Z‖ * ‖defect Z‖ * ‖defect Z‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := by ring
  linarith [(abs_le.1 h2).1]

/-! ### The determinant to second order -/

/-- There is a constant `C`, depending on `N` only, with `|Re det (1 + P) - 1 - Re Tr P| ≤ C ‖P‖²`
for `‖P‖ ≤ 1`. -/
theorem exists_det_one_add_bound (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Matrix n n ℂ, ‖P‖ ≤ 1 →
      |(det (1 + P)).re - 1 - (trace P).re| ≤ C * ‖P‖ ^ 2 := by
  let W : Matrix n n ℂ → ℝ := fun P ↦ ‖P‖ ^ 2
  have hW : ContDiff ℝ 2 W := contDiff_norm_sq_matrix contDiff_id
  let g : Matrix n n ℂ → ℝ := fun P ↦ (det (1 + P)).re
  have hg : ContDiff ℝ 2 g :=
    Complex.reCLM.contDiff.comp (contDiff_det (contDiff_const.add contDiff_id))
  let f : Matrix n n ℂ → ℝ := fun P ↦ Laplace.cutoff W 1 2 P • g P
  have hf : ContDiff ℝ 2 f := (Laplace.contDiff_cutoff (n := 2) hW 1 2).smul hg
  have hc : IsCompact {P : Matrix n n ℂ | W P ≤ 2} := by
    refine (isCompact_closedBall (0 : Matrix n n ℂ) 2).of_isClosed_subset
      (isClosed_le hW.continuous continuous_const) fun P hP ↦ ?_
    have hP' : ‖P‖ ^ 2 ≤ 2 := hP
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg P]
  have hs : HasCompactSupport f := Laplace.hasCompactSupport_cutoff_smul one_lt_two hc _
  obtain ⟨B, hB0, hB⟩ := Laplace.exists_taylor_bound hf hs
  have hfg : ∀ P : Matrix n n ℂ, ‖P‖ ≤ 1 → f P = g P := by
    intro P hP
    have : W P ≤ 1 := pow_le_one₀ (norm_nonneg _) hP
    simp [f, Laplace.cutoff_eq_one one_lt_two this]
  have hd : ∀ P, fderiv ℝ f 0 P = (trace P).re := by
    intro P
    have he : f =ᶠ[nhds 0] g := by
      filter_upwards [Metric.ball_mem_nhds (0 : Matrix n n ℂ) one_pos] with P hP
      exact hfg P (mem_ball_zero_iff.1 hP).le
    rw [he.fderiv_eq]
    have hdet : HasFDerivAt (det : Matrix n n ℂ → ℂ) (fderiv ℝ det (1 + 0)) (1 + 0) :=
      ((contDiff_matrix_det (n := n) (m := 1)).differentiable one_ne_zero _).hasFDerivAt
    have h1 : HasFDerivAt g (Complex.reCLM.comp (fderiv ℝ (det : Matrix n n ℂ → ℂ) (1 + 0))) 0 :=
      Complex.reCLM.hasFDerivAt.comp _ (hdet.comp 0 ((hasFDerivAt_id 0).const_add 1))
    rw [h1.fderiv]
    have h2 := fderiv_det_mul (1 : Matrix n n ℂ) P
    rw [Matrix.one_mul, det_one, one_mul] at h2
    rw [ContinuousLinearMap.comp_apply, add_zero, h2]
    rfl
  refine ⟨B, hB0, fun P hP ↦ ?_⟩
  have h := hB 0 P
  rw [sub_zero, hd, hfg P hP, hfg 0 (by simp)] at h
  simpa [g] using h

/-- There is a constant `C`, depending on `N` only, such that for `‖Z Zᴴ - 1‖ ≤ 1`,
`|Re Tr (Z Zᴴ - 1) - 2 Re (det Z - 1)| ≤ C ‖Z Zᴴ - 1‖² + |det Z - 1|²`. -/
theorem exists_trace_defect_bound (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Matrix n n ℂ, ‖defect Z‖ ≤ 1 →
      |(trace (defect Z)).re - 2 * (Z.det - 1).re| ≤ C * ‖defect Z‖ ^ 2 + ‖Z.det - 1‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_det_one_add_bound n
  refine ⟨C, hC0, fun Z hZ ↦ ?_⟩
  have h := hC _ hZ
  have h1 : (det (1 + defect Z)).re = 1 + 2 * (Z.det - 1).re + ‖Z.det - 1‖ ^ 2 := by
    have : (1 : Matrix n n ℂ) + defect Z = Z * Zᴴ := by simp [defect]
    rw [this, det_mul, det_conjTranspose, ← Complex.normSq_eq_norm_sq, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  rw [h1] at h
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [sq_nonneg ‖Z.det - 1‖, h.1, h.2]

/-! ### The derivative of the potential near its zero set -/

/-- The derivative of the potential:
`DV(Z)[Y] = 4 ⟨(Z Zᴴ - 1) Z, Y⟩ + 2 κ Re ((det Z - 1)‾ · D det(Z)[Y])`. -/
theorem fderiv_linkPotential (κ : ℝ) (Z Y : Matrix n n ℂ) :
    fderiv ℝ (linkPotential κ) Z Y = 4 * inn (defect Z * Z) Y +
      κ * (2 * (star (Z.det - 1) * fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y).re) := by
  have h1 := ((contDiff_norm_defect_sq (n := n) (m := 1)).differentiable one_ne_zero Z).hasFDerivAt
  have h2 := (((contDiff_matrix_det.sub contDiff_const).norm_sq ℝ :
    ContDiff ℝ 1 fun Z : Matrix n n ℂ ↦ ‖Z.det - 1‖ ^ 2).differentiable
    one_ne_zero Z).hasFDerivAt
  have h := (h1.add (h2.const_mul κ)).fderiv
  have h' : fderiv ℝ (linkPotential κ) Z = _ := h
  rw [h', add_apply, smul_apply, fderiv_norm_defect_sq, fderiv_norm_det_sub_one_sq, smul_eq_mul]

omit [DecidableEq n] in
theorem re_star_mul_trace (u : ℂ) (Z Y : Matrix n n ℂ) :
    (star u * trace (Zᴴ * Y)).re = u.re * inn Z Y + u.im * inn (Complex.I • Z) Y := by
  have h : inn (Complex.I • Z) Y = (trace (Zᴴ * Y)).im := by
    rw [inn, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]; simp
  rw [h, inn]
  simp [Complex.mul_re]

/-- The square of the defect is bounded by the potential, for `κ ≥ 0`. -/
theorem defect_sq_le {κ : ℝ} (hκ : 0 ≤ κ) (Z : Matrix n n ℂ) :
    ‖defect Z‖ ^ 2 ≤ linkPotential κ Z := by unfold linkPotential; nlinarith [sq_nonneg ‖Z.det - 1‖]

/-- `|det Z - 1|² ≤ κ⁻¹ V(Z)` for `κ > 0`. -/
theorem det_sub_one_sq_le {κ : ℝ} (hκ : 0 < κ) (Z : Matrix n n ℂ) :
    ‖Z.det - 1‖ ^ 2 ≤ κ⁻¹ * linkPotential κ Z := by
  rw [← div_eq_inv_mul, le_div_iff₀ hκ]
  unfold linkPotential
  nlinarith [sq_nonneg ‖defect Z‖]

/-- **The derivative of the potential near `SU(N)`.** For `κ > 0` there is `a ≥ 0` such that,
whenever `‖Z Zᴴ - 1‖ ≤ 1`: the derivative `DV(Z)[Y]` differs from
`4 ⟨(Z Zᴴ - 1) Z, Y⟩ + 2 κ (Re (det Z - 1) ⟨Z, Y⟩ + Im (det Z - 1) ⟨i Z, Y⟩)` by at most
`a V(Z) ‖Y‖`, and `DV(Z)[Z] - (8 + 2 κ N) Re (det Z - 1)`, `DV(Z)[i Z] - 2 κ N Im (det Z - 1)` and
`Re Tr (Z Zᴴ - 1) - 2 Re (det Z - 1)` are bounded by `a V(Z)`. -/
theorem exists_fderiv_bounds [Nonempty n] {κ : ℝ} (hκ : 0 < κ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ Z : Matrix n n ℂ, ‖defect Z‖ ≤ 1 →
      (∀ Y, |fderiv ℝ (linkPotential κ) Z Y - (4 * inn (defect Z * Z) Y +
        2 * κ * ((Z.det - 1).re * inn Z Y + (Z.det - 1).im * inn (Complex.I • Z) Y))| ≤
          a * linkPotential κ Z * ‖Y‖) ∧
      |fderiv ℝ (linkPotential κ) Z Z - (8 + 2 * κ * Fintype.card n) * (Z.det - 1).re| ≤
        a * linkPotential κ Z ∧
      |fderiv ℝ (linkPotential κ) Z (Complex.I • Z) -
        2 * κ * Fintype.card n * (Z.det - 1).im| ≤ a * linkPotential κ Z ∧
      |(trace (defect Z)).re - 2 * (Z.det - 1).re| ≤ a * linkPotential κ Z := by
  obtain ⟨C, hC0, hC⟩ := exists_trace_defect_bound n
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) (e + 1)).exists_bound_of_continuousOn
    ((contDiff_matrix_det (n := n) (m := 1)).continuous_fderiv
      one_ne_zero).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by positivity)))
  set c := 1 + κ⁻¹ with hc
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hc1 : 0 ≤ c := by positivity
  set a₁ := 2 * κ * ((e + 1 + M) * c) with ha₁
  set a₂ := (C + 1) * c with ha₂
  have h1n : 0 ≤ a₁ := by positivity
  have h2n : 0 ≤ a₂ := by positivity
  refine ⟨a₁ * (e + 2) + 4 * a₂ + 4 + 2 * κ * (e * c), by positivity, fun Z hZ ↦ ?_⟩
  set V := linkPotential κ Z with hV
  have hV0 : 0 ≤ V := linkPotential_nonneg hκ.le Z
  set p := ‖defect Z‖ with hp
  set u := ‖Z.det - 1‖ with hu
  have hp0 : 0 ≤ p := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hpV : p ^ 2 ≤ V := defect_sq_le hκ.le Z
  have huV : u ^ 2 ≤ κ⁻¹ * V := det_sub_one_sq_le hκ Z
  have hup : u * p ≤ c * V := by rw [hc]; nlinarith [sq_nonneg (u - p)]
  have huc : u ^ 2 ≤ c * V := by rw [hc]; nlinarith
  have hpc : p ^ 2 ≤ c * V := by rw [hc]; nlinarith [mul_nonneg hκi.le hV0]
  have hZn : ‖Z‖ ≤ e + 1 := norm_le_of_defect_le_one hZ
  have hr : |(Z.det - 1).re| ≤ u := Complex.abs_re_le_norm _
  have hq : |(Z.det - 1).im| ≤ u := Complex.abs_im_le_norm _
  have key : ∀ Y, |fderiv ℝ (linkPotential κ) Z Y - (4 * inn (defect Z * Z) Y +
        2 * κ * ((Z.det - 1).re * inn Z Y + (Z.det - 1).im * inn (Complex.I • Z) Y))| ≤
          a₁ * V * ‖Y‖ := by
    intro Y
    rw [fderiv_linkPotential, ← re_star_mul_trace]
    have h3 : 4 * inn (defect Z * Z) Y +
        κ * (2 * (star (Z.det - 1) * fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y).re) -
        (4 * inn (defect Z * Z) Y + 2 * κ * (star (Z.det - 1) * trace (Zᴴ * Y)).re) =
        2 * κ * (star (Z.det - 1) *
          (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y - trace (Zᴴ * Y))).re := by
      rw [mul_sub (star (Z.det - 1)), Complex.sub_re]; ring
    rw [h3, abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]
    have h4 : ‖star (Z.det - 1) * (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Y - trace (Zᴴ * Y))‖ ≤
        u * ((u * (e + 1) + M * p) * ‖Y‖) := by
      rw [norm_mul, norm_star]
      refine mul_le_mul_of_nonneg_left ((norm_fderiv_det_sub_le Z Y).trans ?_) hu0
      have := hM Z (mem_closedBall_zero_iff.2 hZn)
      gcongr
    have h5 : u * ((u * (e + 1) + M * p) * ‖Y‖) ≤ (e + 1 + M) * c * V * ‖Y‖ := by
      have : u * (u * (e + 1) + M * p) ≤ (e + 1 + M) * c * V := by
        have i1 : u ^ 2 * (e + 1) ≤ c * V * (e + 1) := by gcongr
        have i2 : M * (u * p) ≤ M * (c * V) := by gcongr
        nlinarith
      calc _ = u * (u * (e + 1) + M * p) * ‖Y‖ := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * κ * ((e + 1 + M) * c * V * ‖Y‖) := by
          gcongr
          exact ((Complex.abs_re_le_norm _).trans h4).trans h5
      _ = _ := by rw [ha₁]; ring
  have hs : |(trace (defect Z)).re - 2 * (Z.det - 1).re| ≤ a₂ * V := by
    refine (hC Z hZ).trans ?_
    calc C * p ^ 2 + u ^ 2 ≤ C * (c * V) + c * V := by gcongr
      _ = _ := by rw [ha₂]; ring
  have hts : |(trace (defect Z)).re| ≤ e * p := abs_trace_defect_le Z
  have hprod : ∀ x : ℝ, |x| ≤ u → |x * (trace (defect Z)).re| ≤ e * c * V := by
    intro x hx
    rw [abs_mul]
    calc _ ≤ u * (e * p) := by gcongr
      _ = e * (u * p) := by ring
      _ ≤ e * (c * V) := by gcongr
      _ = _ := by ring
  have hn1 : 0 ≤ a₁ * V := by positivity
  have hn2 : 0 ≤ a₂ * V := by positivity
  have hn3 : 0 ≤ 2 * κ * (e * c * V) := by positivity
  have hn4 : 0 ≤ a₁ * V * e := by positivity
  refine ⟨fun Y ↦ (key Y).trans ?_, ?_, ?_, hs.trans (by linarith)⟩
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith
  · have h6 := key Z
    rw [inn_defect_mul_self, inn_self_eq, inn_comm (Complex.I • Z), inn_self_I, mul_zero,
      add_zero] at h6
    have h7 := hprod _ hr
    have h8 : a₁ * V * ‖Z‖ ≤ a₁ * V * (e + 1) := by gcongr
    have h9 : 2 * κ * |(Z.det - 1).re * (trace (defect Z)).re| ≤ 2 * κ * (e * c * V) := by gcongr
    rw [abs_le] at h6 hs ⊢
    have h10 := abs_le.1 (le_refl |(Z.det - 1).re * (trace (defect Z)).re|)
    have h11 : 2 * κ * ((Z.det - 1).re * (trace (defect Z)).re) ≤
        2 * κ * |(Z.det - 1).re * (trace (defect Z)).re| := by gcongr; exact h10.2
    have h12 : -(2 * κ * |(Z.det - 1).re * (trace (defect Z)).re|) ≤
        2 * κ * ((Z.det - 1).re * (trace (defect Z)).re) := by
      rw [← mul_neg]; gcongr; exact h10.1
    constructor <;> linarith [h6.1, h6.2, hs.1, hs.2, sq_nonneg p]
  · have h6 := key (Complex.I • Z)
    rw [inn_defect_mul_I, inn_self_I, inn_I_I, inn_self_eq, mul_zero, mul_zero, zero_add,
      zero_add, norm_I_smul] at h6
    have h7 := hprod _ hq
    have h8 : a₁ * V * ‖Z‖ ≤ a₁ * V * (e + 1) := by gcongr
    have h9 : 2 * κ * |(Z.det - 1).im * (trace (defect Z)).re| ≤ 2 * κ * (e * c * V) := by gcongr
    rw [abs_le] at h6 ⊢
    have h10 := abs_le.1 (le_refl |(Z.det - 1).im * (trace (defect Z)).re|)
    have h11 : 2 * κ * ((Z.det - 1).im * (trace (defect Z)).re) ≤
        2 * κ * |(Z.det - 1).im * (trace (defect Z)).re| := by gcongr; exact h10.2
    have h12 : -(2 * κ * |(Z.det - 1).im * (trace (defect Z)).re|) ≤
        2 * κ * ((Z.det - 1).im * (trace (defect Z)).re) := by
      rw [← mul_neg]; gcongr; exact h10.1
    constructor <;> linarith [h6.1, h6.2]

end LGT.Orbifold
