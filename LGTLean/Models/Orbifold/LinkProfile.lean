/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroupGradient

/-!
# The approximate ground state of the scalars of one link

For the potential `V = ‖Z Zᴴ - 1‖² + κ |det Z - 1|²` of a link, the function

  `Φ = α ‖Z Zᴴ - 1‖² + β (Re Tr (Z Zᴴ - 1))² + γ (Im det Z)²`

with constants `α`, `β`, `γ` that depend on `κ` and `N` solves the eikonal equation
`½ |∇Φ|² = V` near `SU(N)` up to an error of third order in the distance
(`LGT.Orbifold.exists_eikonal`). So `exp (-t Φ)` is the ground state of the scalars at large mass,
to leading order.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The constants of the profile. -/
structure IsProfile (n : Type*) [Fintype n] (κ α β γ : ℝ) : Prop where
  α_pos : 0 < α
  β_nonneg : 0 ≤ β
  γ_pos : 0 < γ
  eq_α : 8 * α ^ 2 = 1
  eq_β : 8 * ((Fintype.card n : ℝ) * β ^ 2 + 2 * α * β) = κ / 4
  eq_γ : 2 * (Fintype.card n : ℝ) * γ ^ 2 = κ

theorem exists_isProfile [Nonempty n] {κ : ℝ} (hκ : 0 < κ) : ∃ α β γ : ℝ, IsProfile n κ α β γ := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  set N : ℝ := ((Fintype.card n : ℕ) : ℝ)
  set α := √(1 / 8) with hα
  have h1 : α ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  have hα0 : 0 < α := Real.sqrt_pos.2 (by norm_num)
  set r := √(α ^ 2 + N * κ / 32) with hr
  have h2 : r ^ 2 = α ^ 2 + N * κ / 32 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : α ≤ r := Real.le_sqrt_of_sq_le (by linarith [mul_pos hN hκ])
  refine ⟨α, (r - α) / N, √(κ / (2 * N)), hα0, div_nonneg (by linarith) hN.le,
    Real.sqrt_pos.2 (by positivity), by linarith, ?_, ?_⟩
  · change 8 * (N * ((r - α) / N) ^ 2 + 2 * α * ((r - α) / N)) = κ / 4
    have : N * ((r - α) / N) ^ 2 + 2 * α * ((r - α) / N) = (r ^ 2 - α ^ 2) / N := by
      field_simp; ring
    rw [this, h2]; field_simp; ring
  · change 2 * N * √(κ / (2 * N)) ^ 2 = κ
    rw [Real.sq_sqrt (by positivity)]; field_simp

/-- The profile `Φ` of a link. The trace of `Z Zᴴ - 1` is `‖Z‖² - N`. -/
def linkProfile (α β γ : ℝ) (Z : Matrix n n ℂ) : ℝ :=
  α * ‖defect Z‖ ^ 2 + β * (‖Z‖ ^ 2 - Fintype.card n) ^ 2 + γ * Z.det.im ^ 2

variable {κ α β γ : ℝ}

theorem contDiff_linkProfile {m : WithTop ℕ∞} : ContDiff ℝ m (linkProfile (n := n) α β γ) := by
  have h1 : ContDiff ℝ m fun Z : Matrix n n ℂ ↦ Z.det.im :=
    Complex.imCLM.contDiff.comp (contDiff_det contDiff_id)
  exact ((contDiff_const.mul contDiff_norm_defect_sq).add (contDiff_const.mul
    (((contDiff_norm_sq_matrix contDiff_id).sub contDiff_const).pow 2))).add
      (contDiff_const.mul (h1.pow 2))

theorem linkProfile_nonneg (h : IsProfile n κ α β γ) (Z : Matrix n n ℂ) :
    0 ≤ linkProfile α β γ Z := by
  have := h.α_pos; have := h.β_nonneg; have := h.γ_pos
  unfold linkProfile; positivity

theorem linkProfile_unitary_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hd : U.det = 1)
    (Z : Matrix n n ℂ) : linkProfile α β γ (U * Z) = linkProfile α β γ Z := by
  rw [linkProfile, linkProfile, norm_defect_unitary_mul hU,
    norm_unitary_mul (mul_eq_one_comm.1 hU), det_mul, hd, one_mul]

theorem trace_defect_eq (Z : Matrix n n ℂ) :
    ‖Z‖ ^ 2 - Fintype.card n = (trace (defect Z)).re := by
  rw [← inn_self, inn_self_eq]; ring

theorem hasDerivAt_combination {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ : ℝ} (N : ℝ)
    (h₁ : HasDerivAt f₁ d₁ 0) (h₂ : HasDerivAt f₂ d₂ 0) (h₃ : HasDerivAt f₃ d₃ 0) :
    HasDerivAt (fun s ↦ α * f₁ s + β * (f₂ s - N) ^ 2 + γ * f₃ s ^ 2)
      (α * d₁ + β * (2 * (f₂ 0 - N) * d₂) + γ * (2 * f₃ 0 * d₃)) 0 := by
  refine (((h₁.const_mul α).add (((h₂.sub_const N).pow 2).const_mul β)).add
    ((h₃.pow 2).const_mul γ)).congr_deriv ?_
  simp

theorem fderiv_linkProfile (Z X : Matrix n n ℂ) :
    fderiv ℝ (linkProfile α β γ) Z X = 4 * α * inn (defect Z * Z) X +
      4 * β * (‖Z‖ ^ 2 - Fintype.card n) * inn Z X +
      2 * γ * Z.det.im * (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z X).im := by
  have hline : HasDerivAt (fun s : ℝ ↦ Z + s • X) X 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add Z
    rwa [one_smul] at this
  have h0 : Z + (0 : ℝ) • X = Z := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun s : ℝ ↦ ‖defect (Z + s • X)‖ ^ 2) (4 * inn (defect Z * Z) X) 0 := by
    have h := (((contDiff_norm_defect_sq (n := n) (m := 1)).differentiable one_ne_zero
      (Z + (0 : ℝ) • X)).hasFDerivAt).comp_hasDerivAt 0 hline
    rw [h0, fderiv_norm_defect_sq] at h
    exact h
  have h2 : HasDerivAt (fun s : ℝ ↦ ‖Z + s • X‖ ^ 2) (2 * inn Z X) 0 := by
    have e : ∀ s : ℝ, ‖Z + s • X‖ ^ 2 = ‖Z‖ ^ 2 + s * (2 * inn Z X) + s ^ 2 * ‖X‖ ^ 2 := by
      intro s
      rw [← inn_self, inn_add_right, inn_smul_right, inn_comm _ Z, inn_comm _ X, inn_add_right,
        inn_add_right, inn_smul_right, inn_smul_right, inn_self, inn_self, inn_comm X Z]
      ring
    simp only [e]
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * inn Z X)).const_add (‖Z‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖X‖ ^ 2))
    refine h.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun s : ℝ ↦ (Z + s • X).det.im)
      (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z X).im 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ (Z + s • X).det)
        (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z X) 0 := by
      have h := (((contDiff_matrix_det (n := n) (m := 1)).differentiable one_ne_zero
        (Z + (0 : ℝ) • X)).hasFDerivAt).comp_hasDerivAt 0 hline
      rw [h0] at h
      exact h
    have h' : HasFDerivAt (fun z : ℂ ↦ z.im) Complex.imCLM (Z + (0 : ℝ) • X).det :=
      Complex.imCLM.hasFDerivAt
    exact h'.comp_hasDerivAt (0 : ℝ) h
  have h4 := hasDerivAt_combination (α := α) (β := β) (γ := γ) (Fintype.card n : ℝ) h1 h2 h3
  rw [h0] at h4
  rw [fderiv_eq_of_hasDerivAt contDiff_linkProfile h4]
  ring

/-- The gradient of the profile to leading order. -/
def profileGrad (α β γ : ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (4 * α) • (defect Z * Z) + (4 * β * (‖Z‖ ^ 2 - Fintype.card n)) • Z +
    (2 * γ * Z.det.im) • (Complex.I • Z)

theorem norm_grad_sub_profileGrad_le (hγ : 0 ≤ γ) (Z : Matrix n n ℂ) :
    ‖sharp (fderiv ℝ (linkProfile α β γ) Z) - profileGrad α β γ Z‖ ≤ 2 * γ * |Z.det.im| *
      (‖Z.det - 1‖ * ‖Z‖ + ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ * ‖defect Z‖) := by
  set W := sharp (fderiv ℝ (linkProfile α β γ) Z) - profileGrad α β γ Z with hW
  set b := ‖Z.det - 1‖ * ‖Z‖ + ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ * ‖defect Z‖ with hb
  have hb0 : 0 ≤ b := by positivity
  have h1 : ∀ X, inn W X = 2 * γ * Z.det.im *
      (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z X - trace (Zᴴ * X)).im := by
    intro X
    have e1 : W = sharp (fderiv ℝ (linkProfile α β γ) Z) + (-1 : ℝ) • profileGrad α β γ Z := by
      rw [hW]; module
    have e2 : inn (Complex.I • Z) X = (trace (Zᴴ * X)).im := by
      rw [inn, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]; simp
    rw [e1, inn_comm, inn_add_right, inn_smul_right, inn_comm X, inn_sharp, fderiv_linkProfile,
      profileGrad, inn_add_right, inn_add_right, inn_smul_right, inn_smul_right, inn_smul_right,
      inn_comm X, inn_comm X, inn_comm X, e2, Complex.sub_im]
    ring
  have h2 : ‖W‖ * ‖W‖ ≤ 2 * γ * |Z.det.im| * b * ‖W‖ := by
    rw [← pow_two, ← inn_self, h1]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hγ, mul_assoc _ b]
    gcongr
    exact (Complex.abs_im_le_norm _).trans (norm_fderiv_det_sub_le Z W)
  rcases (norm_nonneg W).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right h2 h

theorem norm_combination_sq (a b c : ℝ) (A Z B : Matrix n n ℂ) :
    ‖a • A + b • Z + c • B‖ ^ 2 = a ^ 2 * ‖A‖ ^ 2 + b ^ 2 * ‖Z‖ ^ 2 + c ^ 2 * ‖B‖ ^ 2 +
      2 * a * b * inn A Z + 2 * a * c * inn A B + 2 * b * c * inn Z B := by
  have hl : ∀ X Y W : Matrix n n ℂ, inn (X + Y) W = inn X W + inn Y W := fun X Y W ↦ by
    rw [inn_comm, inn_add_right, inn_comm W X, inn_comm W Y]
  have hs : ∀ (r : ℝ) (X W : Matrix n n ℂ), inn (r • X) W = r * inn X W := fun r X W ↦ by
    rw [inn_comm, inn_smul_right, inn_comm]
  rw [← inn_self]
  simp only [hl, hs, inn_add_right, inn_smul_right, inn_self]
  rw [inn_comm Z A, inn_comm B A, inn_comm B Z]
  ring

/-- The squared length of the leading gradient. -/
theorem half_norm_profileGrad_sq (h : IsProfile n κ α β γ) (Z : Matrix n n ℂ) :
    1 / 2 * ‖profileGrad α β γ Z‖ ^ 2 =
      ‖defect Z * Z‖ ^ 2 + κ / 4 * (‖Z‖ ^ 2 - Fintype.card n) ^ 2 + κ * Z.det.im ^ 2 +
        (8 * β ^ 2 * (‖Z‖ ^ 2 - Fintype.card n) ^ 3 +
          2 * γ ^ 2 * Z.det.im ^ 2 * (‖Z‖ ^ 2 - Fintype.card n) +
          16 * α * β * (‖Z‖ ^ 2 - Fintype.card n) * ‖defect Z‖ ^ 2) := by
  have e1 : inn (defect Z * Z) Z = (‖Z‖ ^ 2 - Fintype.card n) + ‖defect Z‖ ^ 2 := by
    rw [trace_defect_eq]; exact inn_defect_mul_self Z
  have e4 : inn (defect Z * Z) (Complex.I • Z) = 0 := inn_defect_mul_I Z
  have e5 : inn Z (Complex.I • Z) = 0 := inn_self_I Z
  rw [profileGrad, norm_combination_sq, e1, e4, e5, norm_I_smul]
  set τ := ‖Z‖ ^ 2 - (Fintype.card n : ℝ) with hτ
  have e3 : ‖Z‖ ^ 2 = Fintype.card n + τ := by rw [hτ]; ring
  rw [e3]
  have h1 := h.eq_α
  have h2 := h.eq_β
  have h3 := h.eq_γ
  linear_combination ‖defect Z * Z‖ ^ 2 * h1 + τ ^ 2 * h2 + Z.det.im ^ 2 * h3

/-- Bounds of the parts of the potential by its root. -/
theorem root_bounds (hκ : 0 < κ) (Z : Matrix n n ℂ) :
    ‖defect Z‖ ≤ (1 + √κ⁻¹) * √(linkPotential κ Z) ∧
      ‖Z.det - 1‖ ≤ (1 + √κ⁻¹) * √(linkPotential κ Z) := by
  have hV := linkPotential_nonneg hκ.le Z
  have h1 : ‖defect Z‖ ≤ √(linkPotential κ Z) := Real.le_sqrt_of_sq_le (defect_sq_le hκ.le Z)
  have h2 : ‖Z.det - 1‖ ≤ √κ⁻¹ * √(linkPotential κ Z) := by
    rw [← Real.sqrt_mul (inv_pos.2 hκ).le]
    exact Real.le_sqrt_of_sq_le (det_sub_one_sq_le hκ Z)
  have h3 := Real.sqrt_nonneg (linkPotential κ Z)
  have h4 := Real.sqrt_nonneg κ⁻¹
  constructor <;> nlinarith

/-- **The eikonal equation** `½ |∇Φ|² = V` near `SU(N)`, up to third order in the distance. -/
theorem exists_eikonal [Nonempty n] (hκ : 0 < κ) (h : IsProfile n κ α β γ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ Z : Matrix n n ℂ, linkPotential κ Z ≤ c →
      |1 / 2 * ‖sharp (fderiv ℝ (linkProfile α β γ) Z)‖ ^ 2 - linkPotential κ Z| ≤
        C * √(linkPotential κ Z) ^ 3 := by
  obtain ⟨C₀, hC₀, htr⟩ := exists_trace_defect_bound n
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) (e + 1)).exists_bound_of_continuousOn
    ((contDiff_matrix_det (n := n) (m := 1)).continuous_fderiv one_ne_zero).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by positivity)))
  have hα := h.α_pos
  have hβ := h.β_nonneg
  have hγ := h.γ_pos
  set k := 1 + √κ⁻¹ with hk
  have hk0 : 0 < k := by positivity
  -- the constants in terms of `w = k √V`
  set A₁ := 4 * α * (e + 1) + 4 * β * e * (e + 1) + 2 * γ * (e + 1) with hA₁
  set A₂ := 2 * γ * ((e + 1) + M) with hA₂
  set B := 1 + κ * ((C₀ + 1) * (1 + e)) + (8 * β ^ 2 * e ^ 3 + 2 * γ ^ 2 * e + 16 * α * β * e)
    with hB
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(B + A₂ * (2 * A₁ + A₂)) * k ^ 3, (k⁻¹) ^ 2, by positivity, by positivity,
    fun Z hZ ↦ ?_⟩
  have hV0 := linkPotential_nonneg hκ.le Z
  obtain ⟨hd, hu⟩ := root_bounds hκ Z
  set w := k * √(linkPotential κ Z) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    have : √(linkPotential κ Z) ≤ k⁻¹ := (Real.sqrt_le_sqrt hZ).trans_eq
      (Real.sqrt_sq (by positivity))
    calc w ≤ k * k⁻¹ := by rw [hw]; gcongr
      _ = 1 := mul_inv_cancel₀ hk0.ne'
  set d := ‖defect Z‖ with hddef
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 := hd.trans hw1
  set u := ‖Z.det - 1‖ with hudef
  have hu0 : 0 ≤ u := norm_nonneg _
  set s := Z.det.im with hs
  have hs1 : |s| ≤ w := by
    have := Complex.abs_im_le_norm (Z.det - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    exact this.trans hu
  set τ := ‖Z‖ ^ 2 - (Fintype.card n : ℝ) with hτ
  have hτ1 : |τ| ≤ e * w := by
    rw [hτ, trace_defect_eq]
    exact (abs_trace_defect_le Z).trans (by gcongr)
  have hZn : ‖Z‖ ≤ e + 1 := norm_le_of_defect_le_one hd1
  have hMZ : ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ ≤ M := hM Z (mem_closedBall_zero_iff.2 hZn)
  have hw2 : w ^ 2 ≤ w := by nlinarith
  -- the leading gradient
  set P := profileGrad α β γ Z with hP
  have hPn : ‖P‖ ≤ A₁ * w := by
    have h1 : ‖(4 * α) • (defect Z * Z)‖ ≤ 4 * α * (w * (e + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
      exact (norm_mul_le _ _).trans (by gcongr)
    have h2 : ‖(4 * β * τ) • Z‖ ≤ 4 * β * (e * w) * (e + 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * β)]
      gcongr
    have h3 : ‖(2 * γ * s) • (Complex.I • Z)‖ ≤ 2 * γ * w * (e + 1) := by
      rw [norm_smul, norm_I_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * γ)]
      gcongr
    calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 4 * α * (w * (e + 1)) + 4 * β * (e * w) * (e + 1) + 2 * γ * w * (e + 1) :=
        add_le_add (add_le_add h1 h2) h3
      _ = _ := by rw [hA₁]; ring
  -- the exact gradient
  set Q := sharp (fderiv ℝ (linkProfile α β γ) Z) with hQ
  have hQP : ‖Q - P‖ ≤ A₂ * w ^ 2 := by
    refine (norm_grad_sub_profileGrad_le hγ.le Z).trans ?_
    calc _ ≤ 2 * γ * w * (w * (e + 1) + M * w) := by gcongr
      _ = _ := by rw [hA₂]; ring
  have h1 : |1 / 2 * ‖Q‖ ^ 2 - 1 / 2 * ‖P‖ ^ 2| ≤ A₂ * (2 * A₁ + A₂) * w ^ 3 := by
    have e1 : |‖Q‖ - ‖P‖| ≤ A₂ * w ^ 2 := (abs_norm_sub_norm_le Q P).trans hQP
    have e2 : ‖Q‖ + ‖P‖ ≤ (2 * A₁ + A₂) * w := by
      have := (abs_le.1 e1).2
      nlinarith [mul_le_mul_of_nonneg_left hw2 hA₂0]
    have e3 : 1 / 2 * ‖Q‖ ^ 2 - 1 / 2 * ‖P‖ ^ 2 = 1 / 2 * ((‖Q‖ - ‖P‖) * (‖Q‖ + ‖P‖)) := by ring
    have e4 : 0 ≤ ‖Q‖ + ‖P‖ := by positivity
    rw [e3, abs_mul, abs_mul, abs_of_nonneg e4, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e5 : |‖Q‖ - ‖P‖| * (‖Q‖ + ‖P‖) ≤ A₂ * w ^ 2 * ((2 * A₁ + A₂) * w) := by gcongr
    have e6 : 0 ≤ A₂ * w ^ 2 * ((2 * A₁ + A₂) * w) := by positivity
    calc _ ≤ A₂ * w ^ 2 * ((2 * A₁ + A₂) * w) := by linarith
      _ = _ := by ring
  -- the leading gradient against the potential
  have h2 : |1 / 2 * ‖P‖ ^ 2 - linkPotential κ Z| ≤ B * w ^ 3 := by
    rw [hP, half_norm_profileGrad_sq h Z, ← hτ, ← hs, linkPotential]
    have t1 : |‖defect Z * Z‖ ^ 2 - d ^ 2| ≤ w ^ 3 := by
      have e1 : ‖defect Z * Z‖ ^ 2 = d ^ 2 + inn (defect Z * defect Z) (defect Z) := by
        rw [hddef, ← inn_self, inn_defect_mul, ← inn_self, inn, inn, conjTranspose_mul,
          defect_conjTranspose]
      rw [e1, add_sub_cancel_left]
      refine (abs_inn_le _ _).trans ?_
      calc _ ≤ d * d * d := by gcongr; exact norm_mul_le _ _
        _ ≤ w * w * w := by gcongr
        _ = _ := by ring
    set r := (Z.det - 1).re with hr
    have hr1 : |r| ≤ w := (Complex.abs_re_le_norm _).trans hu
    have hu2 : u ^ 2 = r ^ 2 + s ^ 2 := by
      rw [hudef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [hr, hs, Complex.sub_im, Complex.one_im, sub_zero]; ring
    have t2 : |τ - 2 * r| ≤ (C₀ + 1) * w ^ 2 := by
      have := htr Z hd1
      rw [← trace_defect_eq, ← hτ] at this
      refine this.trans ?_
      calc _ ≤ C₀ * w ^ 2 + w ^ 2 := by gcongr
        _ = _ := by ring
    have t3 : |τ ^ 2 / 4 - r ^ 2| ≤ (C₀ + 1) * (1 + e) * w ^ 3 := by
      have e1 : τ ^ 2 / 4 - r ^ 2 = 1 / 4 * ((τ - 2 * r) * (τ + 2 * r)) := by ring
      have e2 : |τ + 2 * r| ≤ (e + 2) * w := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]; linarith
      rw [e1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      calc _ ≤ 1 / 4 * ((C₀ + 1) * w ^ 2 * ((e + 2) * w)) := by gcongr
        _ = 1 / 4 * (e + 2) * ((C₀ + 1) * w ^ 3) := by ring
        _ ≤ (1 + e) * ((C₀ + 1) * w ^ 3) := by gcongr; linarith
        _ = _ := by ring
    have t4 : |8 * β ^ 2 * τ ^ 3 + 2 * γ ^ 2 * s ^ 2 * τ + 16 * α * β * τ * d ^ 2| ≤
        (8 * β ^ 2 * e ^ 3 + 2 * γ ^ 2 * e + 16 * α * β * e) * w ^ 3 := by
      refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl)).trans ?_)
      simp only [abs_mul, abs_pow, abs_of_pos hα, abs_of_nonneg hβ, abs_of_pos hγ,
        abs_of_nonneg hd0, Nat.abs_ofNat]
      calc _ ≤ 8 * β ^ 2 * (e * w) ^ 3 + 2 * γ ^ 2 * w ^ 2 * (e * w) +
            16 * α * β * (e * w) * w ^ 2 := by gcongr
        _ = _ := by ring
    have hsplit : ‖defect Z * Z‖ ^ 2 + κ / 4 * τ ^ 2 + κ * s ^ 2 +
        (8 * β ^ 2 * τ ^ 3 + 2 * γ ^ 2 * s ^ 2 * τ + 16 * α * β * τ * ‖defect Z‖ ^ 2) -
        (‖defect Z‖ ^ 2 + κ * ‖Z.det - 1‖ ^ 2) =
        (‖defect Z * Z‖ ^ 2 - d ^ 2) + κ * (τ ^ 2 / 4 - r ^ 2) +
          (8 * β ^ 2 * τ ^ 3 + 2 * γ ^ 2 * s ^ 2 * τ + 16 * α * β * τ * d ^ 2) := by
      rw [← hudef, hu2]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl)).trans ?_)
    rw [abs_mul, abs_of_pos hκ]
    calc _ ≤ w ^ 3 + κ * ((C₀ + 1) * (1 + e) * w ^ 3) +
          (8 * β ^ 2 * e ^ 3 + 2 * γ ^ 2 * e + 16 * α * β * e) * w ^ 3 := by gcongr
      _ = _ := by rw [hB]; ring
  calc _ ≤ |1 / 2 * ‖Q‖ ^ 2 - 1 / 2 * ‖P‖ ^ 2| + |1 / 2 * ‖P‖ ^ 2 - linkPotential κ Z| :=
        abs_sub_le _ _ _
    _ ≤ A₂ * (2 * A₁ + A₂) * w ^ 3 + B * w ^ 3 := add_le_add h1 h2
    _ = _ := by rw [hw]; ring

/-! ### Comparison with the potential -/

theorem sq_trace_defect_le (Z : Matrix n n ℂ) :
    (‖Z‖ ^ 2 - Fintype.card n) ^ 2 ≤ ‖(1 : Matrix n n ℂ)‖ ^ 2 * ‖defect Z‖ ^ 2 := by
  rw [trace_defect_eq, ← sq_abs, ← mul_pow]
  gcongr
  exact abs_trace_defect_le Z

theorem im_det_sq_le (Z : Matrix n n ℂ) : Z.det.im ^ 2 ≤ ‖Z.det - 1‖ ^ 2 := by
  have h := Complex.abs_im_le_norm (Z.det - 1)
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
  rw [← sq_abs]
  gcongr

/-- The profile is at most a constant times the potential. -/
theorem linkProfile_le (hκ : 0 < κ) (h : IsProfile n κ α β γ) (Z : Matrix n n ℂ) :
    linkProfile α β γ Z ≤ (α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * linkPotential κ Z := by
  have h1 := defect_sq_le hκ.le Z
  have h2 := (im_det_sq_le Z).trans (det_sub_one_sq_le hκ Z)
  have h3 := sq_trace_defect_le Z
  have := h.α_pos; have := h.β_nonneg; have := h.γ_pos
  calc _ ≤ α * linkPotential κ Z + β * (‖(1 : Matrix n n ℂ)‖ ^ 2 * linkPotential κ Z) +
        γ * (κ⁻¹ * linkPotential κ Z) := by
        unfold linkProfile
        gcongr
        exact h3.trans (by gcongr)
    _ = _ := by ring

/-- Near `SU(N)` the potential is at most a constant times the profile. -/
theorem exists_linkPotential_le (hκ : 0 < κ) (h : IsProfile n κ α β γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ Z : Matrix n n ℂ, linkPotential κ Z ≤ c →
      linkPotential κ Z ≤ C * linkProfile α β γ Z := by
  obtain ⟨C₀, hC₀, htr⟩ := exists_trace_defect_bound n
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hα := h.α_pos
  have hβ := h.β_nonneg
  have hγ := h.γ_pos
  refine ⟨(1 + 2 * κ * (e + C₀) ^ 2) * α⁻¹ + 3 * κ * γ⁻¹, min 1 κ, by positivity,
    lt_min one_pos hκ, fun Z hZ ↦ ?_⟩
  set d := ‖defect Z‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 := by
    have := (defect_sq_le hκ.le Z).trans (hZ.trans (min_le_left _ _))
    nlinarith
  set u := ‖Z.det - 1‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hu1 : u ≤ 1 := by
    have h1 := (det_sub_one_sq_le hκ Z).trans (mul_le_mul_of_nonneg_left
      (hZ.trans (min_le_right _ _)) (inv_pos.2 hκ).le)
    rw [inv_mul_cancel₀ hκ.ne'] at h1
    nlinarith
  set s := Z.det.im with hs
  set r := (Z.det - 1).re with hr
  have hu2 : u ^ 2 = r ^ 2 + s ^ 2 := by
    rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hr, hs, Complex.sub_im, Complex.one_im, sub_zero]; ring
  have hr1 : |r| ≤ 1 := (Complex.abs_re_le_norm _).trans hu1
  have hs1 : |s| ≤ 1 := by
    have := Complex.abs_im_le_norm (Z.det - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    exact this.trans hu1
  have h1 : |r| ≤ (e + C₀) * d + |s| := by
    have h2 := htr Z hd1
    have h3 := abs_trace_defect_le Z
    have h4 : 2 * |r| ≤ |(trace (defect Z)).re| + (C₀ * d ^ 2 + u ^ 2) := by
      have h5 : 2 * r = (trace (defect Z)).re - ((trace (defect Z)).re - 2 * r) := by ring
      calc 2 * |r| = |2 * r| := by rw [abs_mul, abs_two]
        _ ≤ |(trace (defect Z)).re| + |(trace (defect Z)).re - 2 * r| := by
          conv_lhs => rw [h5]
          exact abs_sub _ _
        _ ≤ _ := by gcongr
    have h5 : r ^ 2 ≤ |r| := by rw [← sq_abs]; nlinarith [abs_nonneg r]
    have h6 : s ^ 2 ≤ |s| := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have h7 : C₀ * d ^ 2 ≤ C₀ * d := by gcongr; nlinarith
    linarith
  have h2 : r ^ 2 ≤ 2 * (e + C₀) ^ 2 * d ^ 2 + 2 * s ^ 2 := by
    calc r ^ 2 = |r| ^ 2 := (sq_abs r).symm
      _ ≤ ((e + C₀) * d + |s|) ^ 2 := by gcongr
      _ ≤ 2 * ((e + C₀) * d) ^ 2 + 2 * |s| ^ 2 := by
        nlinarith [sq_nonneg ((e + C₀) * d - |s|)]
      _ = _ := by rw [sq_abs]; ring
  have h3 : d ^ 2 ≤ α⁻¹ * linkProfile α β γ Z := by
    rw [← div_eq_inv_mul, le_div_iff₀ hα, linkProfile]
    nlinarith [mul_nonneg hβ (sq_nonneg (‖Z‖ ^ 2 - (Fintype.card n : ℝ))),
      mul_nonneg hγ.le (sq_nonneg Z.det.im)]
  have h4 : s ^ 2 ≤ γ⁻¹ * linkProfile α β γ Z := by
    rw [← div_eq_inv_mul, le_div_iff₀ hγ, linkProfile]
    nlinarith [mul_nonneg hβ (sq_nonneg (‖Z‖ ^ 2 - (Fintype.card n : ℝ))),
      mul_nonneg hα.le (sq_nonneg ‖defect Z‖)]
  calc linkPotential κ Z = d ^ 2 + κ * (r ^ 2 + s ^ 2) := by rw [linkPotential, ← hu, hu2]
    _ ≤ d ^ 2 + κ * (2 * (e + C₀) ^ 2 * d ^ 2 + 2 * s ^ 2 + s ^ 2) := by gcongr
    _ = (1 + 2 * κ * (e + C₀) ^ 2) * d ^ 2 + 3 * κ * s ^ 2 := by ring
    _ ≤ (1 + 2 * κ * (e + C₀) ^ 2) * (α⁻¹ * linkProfile α β γ Z) +
        3 * κ * (γ⁻¹ * linkProfile α β γ Z) := by gcongr
    _ = _ := by ring

/-- Where the profile is at most one, the links are bounded and the squared gradient is at most a
constant times the profile. -/
theorem exists_norm_grad_sq_le (h : IsProfile n κ α β γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Z : Matrix n n ℂ, linkProfile α β γ Z ≤ 1 → ‖Z‖ ≤ C ∧
      ‖sharp (fderiv ℝ (linkProfile α β γ) Z)‖ ^ 2 ≤ C * linkProfile α β γ Z := by
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hα := h.α_pos
  have hβ := h.β_nonneg
  have hγ := h.γ_pos
  set b := e + 1 + α⁻¹ with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) b).exists_bound_of_continuousOn
    ((contDiff_matrix_det (n := n) (m := 1)).continuous_fderiv one_ne_zero).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hb0.le))
  set C := 2 * (4 * α * b + 4 * β * e * b) ^ 2 * α⁻¹ + 2 * (2 * γ * M) ^ 2 * γ⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨b + C, by positivity, fun Z hZ ↦ ?_⟩
  have hφ0 := linkProfile_nonneg h Z
  set d := ‖defect Z‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have h3 : d ^ 2 ≤ α⁻¹ * linkProfile α β γ Z := by
    rw [← div_eq_inv_mul, le_div_iff₀ hα, linkProfile]
    nlinarith [mul_nonneg hβ (sq_nonneg (‖Z‖ ^ 2 - (Fintype.card n : ℝ))),
      mul_nonneg hγ.le (sq_nonneg Z.det.im)]
  have h4 : Z.det.im ^ 2 ≤ γ⁻¹ * linkProfile α β γ Z := by
    rw [← div_eq_inv_mul, le_div_iff₀ hγ, linkProfile]
    nlinarith [mul_nonneg hβ (sq_nonneg (‖Z‖ ^ 2 - (Fintype.card n : ℝ))),
      mul_nonneg hα.le (sq_nonneg ‖defect Z‖)]
  have hZb : ‖Z‖ ≤ b := by
    refine (sq_le_sq₀ (norm_nonneg _) hb0.le).1 ((norm_sq_le Z).trans ?_)
    have h5 : d ^ 2 ≤ α⁻¹ := h3.trans (mul_le_of_le_one_right (by positivity) hZ)
    have h6 : e * d ≤ e ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (e - d)]
    have hi : 0 < α⁻¹ := by positivity
    have h7 : e * d ≤ 2 * e * (1 + α⁻¹) := by nlinarith [sq_nonneg (d - 1)]
    change e ^ 2 + e * d ≤ b ^ 2
    rw [hb]
    nlinarith
  have hMZ : ‖fderiv ℝ (det : Matrix n n ℂ → ℂ) Z‖ ≤ M := hM Z (mem_closedBall_zero_iff.2 hZb)
  refine ⟨hZb.trans (by linarith), ?_⟩
  set Q := sharp (fderiv ℝ (linkProfile α β γ) Z) with hQ
  have hQn : ‖Q‖ ≤ (4 * α * b + 4 * β * e * b) * d + 2 * γ * M * |Z.det.im| := by
    have h1 : ‖Q‖ * ‖Q‖ ≤
        ((4 * α * b + 4 * β * e * b) * d + 2 * γ * M * |Z.det.im|) * ‖Q‖ := by
      rw [← pow_two, ← inn_self, hQ, inn_sharp, ← hQ, fderiv_linkProfile]
      have t1 : inn (defect Z * Z) Q ≤ d * b * ‖Q‖ := (le_abs_self _).trans
        ((abs_inn_le _ _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr)))
      have t2 : (‖Z‖ ^ 2 - (Fintype.card n : ℝ)) * inn Z Q ≤ e * d * (b * ‖Q‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, trace_defect_eq]
        gcongr
        · exact abs_trace_defect_le Z
        · exact (abs_inn_le _ _).trans (by gcongr)
      have t3 : Z.det.im * (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Q).im ≤
          |Z.det.im| * (M * ‖Q‖) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        gcongr
        exact (Complex.abs_im_le_norm _).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
      calc _ = 4 * α * inn (defect Z * Z) Q +
            4 * β * ((‖Z‖ ^ 2 - (Fintype.card n : ℝ)) * inn Z Q) +
            2 * γ * (Z.det.im * (fderiv ℝ (det : Matrix n n ℂ → ℂ) Z Q).im) := by ring
        _ ≤ 4 * α * (d * b * ‖Q‖) + 4 * β * (e * d * (b * ‖Q‖)) +
            2 * γ * (|Z.det.im| * (M * ‖Q‖)) := by gcongr
        _ = _ := by ring
    rcases (norm_nonneg Q).eq_or_lt with h | h
    · rw [← h]; positivity
    · exact le_of_mul_le_mul_right h1 h
  calc ‖Q‖ ^ 2 ≤ ((4 * α * b + 4 * β * e * b) * d + 2 * γ * M * |Z.det.im|) ^ 2 := by gcongr
    _ ≤ 2 * (4 * α * b + 4 * β * e * b) ^ 2 * d ^ 2 + 2 * (2 * γ * M) ^ 2 * |Z.det.im| ^ 2 := by
      nlinarith [sq_nonneg ((4 * α * b + 4 * β * e * b) * d - 2 * γ * M * |Z.det.im|)]
    _ ≤ 2 * (4 * α * b + 4 * β * e * b) ^ 2 * (α⁻¹ * linkProfile α β γ Z) +
        2 * (2 * γ * M) ^ 2 * (γ⁻¹ * linkProfile α β γ Z) := by
      rw [sq_abs]; gcongr
    _ = C * linkProfile α β γ Z := by rw [hC]; ring
    _ ≤ _ := by gcongr; linarith

end LGT.Orbifold
