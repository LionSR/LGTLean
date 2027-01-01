/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkDerivative

/-!
# The link potential grows quadratically away from the unitary and special unitary groups

For `κ > 0` the zero set of `‖Z Zᴴ - 1‖² + κ |det Z - 1|²` is `SU(N)`, and for `κ = 0` it is `U(N)`.
In both cases the potential satisfies `Laplace.Certificate`: near the zero set the displacement is a
combination of `(Z Zᴴ - 1) Z` and `i (Im det Z) Z`, and both are recovered from the derivative of
the potential in the directions `Y`, `Z` and `i Z`.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {m : WithTop ℕ∞}

/-! ### The certificates -/

/-- The zero set of the potential of a link: the special unitary group when `κ > 0`. -/
theorem linkPotential_eq_zero {κ : ℝ} {U : Matrix n n ℂ} (hU : U ∈ specialUnitaryGroup n ℂ) :
    linkPotential κ U = 0 := by
  obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h1
  simp [linkPotential, defect, h1, h2]

theorem linkPotential_zero_eq_zero {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    linkPotential 0 U = 0 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  simp [linkPotential, defect, hU]

/-- The field `φ ↦ φ♯ / 8 + β φ(Z) Z + ρ φ(i Z) i Z` that recovers the displacement. -/
def recovery (β ρ : ℝ) (Z : Matrix n n ℂ) :
    (Matrix n n ℂ →L[ℝ] ℝ) →L[ℝ] Matrix n n ℂ :=
  (1 / 8 : ℝ) • sharp + β • (ContinuousLinearMap.apply ℝ ℝ Z).smulRight Z +
    ρ • (ContinuousLinearMap.apply ℝ ℝ (Complex.I • Z)).smulRight (Complex.I • Z)

theorem recovery_apply (β ρ : ℝ) (Z : Matrix n n ℂ) (φ : Matrix n n ℂ →L[ℝ] ℝ) :
    recovery β ρ Z φ = (1 / 8 : ℝ) • sharp φ + β • (φ Z • Z) +
      ρ • (φ (Complex.I • Z) • (Complex.I • Z)) := rfl

/-- Multiplication by `i` as a real linear map. -/
def mulIL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ Complex.I • Z
      map_add' := smul_add _
      map_smul' := fun _ _ ↦ smul_comm _ _ _ }

omit [DecidableEq n] in
theorem contDiff_I_smul : ContDiff ℝ m fun Z : Matrix n n ℂ ↦ Complex.I • Z :=
  (mulIL (n := n)).contDiff

omit [DecidableEq n] in
theorem contDiff_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    {g : F → Matrix n n ℂ} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m fun x ↦ f x • g x := hf.smul hg

theorem contDiff_recovery (β ρ : ℝ) : ContDiff ℝ 1 (recovery (n := n) β ρ) := by
  refine contDiff_clm_apply_iff.2 fun φ ↦ ?_
  have h1 : ContDiff ℝ 1 fun Z : Matrix n n ℂ ↦ β • (φ Z • Z) :=
    contDiff_real_smul contDiff_const (contDiff_real_smul φ.contDiff contDiff_id)
  have h2 : ContDiff ℝ 1 fun Z : Matrix n n ℂ ↦
      ρ • (φ (Complex.I • Z) • (Complex.I • Z)) :=
    contDiff_real_smul contDiff_const
      (contDiff_real_smul (φ.contDiff.comp contDiff_I_smul) contDiff_I_smul)
  exact (contDiff_const.add h1).add h2

theorem contDiff_defect_mul : ContDiff ℝ m fun Z : Matrix n n ℂ ↦ defect Z * Z :=
  contDiff_defect.mul contDiff_id

theorem contDiff_im_det : ContDiff ℝ m fun Z : Matrix n n ℂ ↦ Z.det.im :=
  Complex.imCLM.contDiff.comp contDiff_matrix_det

theorem contDiff_displacement : ContDiff ℝ 1 (displacement (n := n)) :=
  (contDiff_real_smul contDiff_const contDiff_defect_mul).add
    (contDiff_real_smul (contDiff_im_det.div_const _) contDiff_I_smul)

set_option maxHeartbeats 450000 in
-- Combining the derivative estimates for the determinant and the defect exceeds the default limit.
/-- Near `SU(N)` the potential is dominated by its derivative along
`(Z Zᴴ - 1) Z + i (Im det Z) Z`. -/
theorem exists_le_fderiv [Nonempty n] {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ Z : Matrix n n ℂ, ‖defect Z‖ ≤ ε → ‖Z.det - 1‖ ≤ ε →
      linkPotential κ Z ≤
        fderiv ℝ (linkPotential κ) Z (defect Z * Z + Z.det.im • (Complex.I • Z)) := by
  obtain ⟨a, ha0, ha⟩ := exists_fderiv_bounds (n := n) hκ
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos (α := n)
  set B := 4 + a * (e + 1) + 2 * κ * (a + 1) + a with hB
  have hB4 : 4 ≤ B := by
    have : 0 ≤ a * (e + 1) := by positivity
    have : 0 ≤ 2 * κ * (a + 1) := by positivity
    linarith
  have hBpos : 0 < B := by linarith
  have hBi : 0 < B⁻¹ := inv_pos.2 hBpos
  have hBi4 : B⁻¹ ≤ 1 / 4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hB4
  have hB1 : B⁻¹ ≤ 1 := by linarith
  refine ⟨B⁻¹, hBi, hBi4, fun Z hp hu ↦ ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := ha Z (hp.trans hB1)
  have h1' := h1 (defect Z * Z)
  set V := linkPotential κ Z with hV
  have hV0 : 0 ≤ V := linkPotential_nonneg hκ.le Z
  have hVdef : V = ‖defect Z‖ ^ 2 + κ * ‖Z.det - 1‖ ^ 2 := rfl
  have hpV : ‖defect Z‖ ^ 2 ≤ V := defect_sq_le hκ.le Z
  set p := ‖defect Z‖ with hpdef
  set u := ‖Z.det - 1‖ with hudef
  have hp0 : 0 ≤ p := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  set r := (Z.det - 1).re with hr
  have hqi : (Z.det - 1).im = Z.det.im := by simp
  rw [hqi] at h1' h3
  set q := Z.det.im with hq
  have hru : |r| ≤ u := Complex.abs_re_le_norm _
  have hqu : |q| ≤ u := by rw [← hqi]; exact Complex.abs_im_le_norm _
  have hrq : u ^ 2 = r ^ 2 + q ^ 2 := by
    rw [hudef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hqi]; ring
  have hPZ : ‖defect Z * Z‖ ≤ p * (e + 1) :=
    (norm_mul_le _ _).trans (by gcongr; exact norm_le_of_defect_le_one (hp.trans hB1))
  have h5 := norm_defect_mul_sq_ge Z
  rw [inn_self, inn_comm Z, inn_defect_mul_self, inn_comm (Complex.I • Z), inn_defect_mul_I,
    mul_zero, add_zero] at h1'
  set τ := (trace (defect Z)).re
  have h6 : fderiv ℝ (linkPotential κ) Z (defect Z * Z + q • (Complex.I • Z)) =
      fderiv ℝ (linkPotential κ) Z (defect Z * Z) +
        q * fderiv ℝ (linkPotential κ) Z (Complex.I • Z) := by
    rw [map_add, map_smul, smul_eq_mul]
  -- lower bounds of the three pieces
  have l1 : 4 * ‖defect Z * Z‖ ^ 2 + 2 * κ * (r * (τ + p ^ 2)) - a * V * (p * (e + 1)) ≤
      fderiv ℝ (linkPotential κ) Z (defect Z * Z) := by
    have := (abs_le.1 h1').1
    have h7 : a * V * ‖defect Z * Z‖ ≤ a * V * (p * (e + 1)) := by gcongr
    linarith
  have l2 : 2 * κ * N * q ^ 2 - u * (a * V) ≤
      q * fderiv ℝ (linkPotential κ) Z (Complex.I • Z) := by
    have h7 : |q * (fderiv ℝ (linkPotential κ) Z (Complex.I • Z) - 2 * κ * N * q)| ≤
        u * (a * V) := by rw [abs_mul]; gcongr
    have := (abs_le.1 h7).1
    nlinarith
  have l3 : 2 * r ^ 2 - u * (a * V) - u * V ≤ r * (τ + p ^ 2) := by
    have h7 : |r * (τ - 2 * r)| ≤ u * (a * V) := by rw [abs_mul]; gcongr
    have h8 : |r * p ^ 2| ≤ u * V := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg p)]; gcongr
    have := (abs_le.1 h7).1
    have := (abs_le.1 h8).1
    nlinarith
  have l3' : 2 * κ * (2 * r ^ 2 - u * (a * V) - u * V) ≤ 2 * κ * (r * (τ + p ^ 2)) := by
    gcongr
  have l4 : 2 * κ * q ^ 2 ≤ 2 * κ * N * q ^ 2 := by
    have : 0 ≤ 2 * κ * q ^ 2 := by positivity
    nlinarith
  have l5 : p ^ 3 ≤ p * V := by
    calc p ^ 3 = p * p ^ 2 := by ring
      _ ≤ _ := by gcongr
  have l6 : 4 * (p * V) + a * V * (p * (e + 1)) + 2 * κ * (u * (a * V) + u * V) +
      u * (a * V) ≤ V := by
    calc _ = (4 * p + a * (e + 1) * p + 2 * κ * (a + 1) * u + a * u) * V := by ring
      _ ≤ (4 * B⁻¹ + a * (e + 1) * B⁻¹ + 2 * κ * (a + 1) * B⁻¹ + a * B⁻¹) * V := by gcongr
      _ = B * B⁻¹ * V := by rw [hB]; ring
      _ = V := by rw [mul_inv_cancel₀ hBpos.ne', one_mul]
  have l7 : V ≤ fderiv ℝ (linkPotential κ) Z (defect Z * Z + q • (Complex.I • Z)) := by
    rw [h6]
    have l8 : 2 * V ≤ 4 * p ^ 2 + 2 * κ * (2 * r ^ 2) + 2 * κ * q ^ 2 := by
      rw [hVdef, hrq]
      have : 0 ≤ κ * r ^ 2 := by positivity
      nlinarith [sq_nonneg p]
    linarith
  exact l7

/-- Near `SU(N)` the displacement is `displacement Z` to second order. -/
theorem exists_near [Nonempty n] {κ : ℝ} (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ Z : Matrix n n ℂ, ‖defect Z‖ ≤ 1 / 4 → ‖Z.det - 1‖ ≤ 1 / 4 →
      ∃ k ∈ (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)),
        ‖Z - k‖ ^ 2 ≤ C₁ * linkPotential κ Z ∧
        ‖Z - k - displacement Z‖ ≤ C₁ * linkPotential κ Z := by
  set e := ‖(1 : Matrix n n ℂ)‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  set cc := 1 + κ⁻¹ with hcc
  set C₁ := 2 * (1 + 16 * e ^ 2) * cc + (2 + 34 * e + 1) * cc with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨C₁, hC₁0, fun Z hp hu ↦ ?_⟩
  obtain ⟨k, hk, h1, h2⟩ := exists_specialUnitary_second_order (hp.trans_lt (by norm_num)) hu
  have hV0 : 0 ≤ linkPotential κ Z := linkPotential_nonneg hκ.le Z
  have hpV : ‖defect Z‖ ^ 2 ≤ cc * linkPotential κ Z := by
    rw [hcc]; nlinarith [defect_sq_le hκ.le Z, mul_nonneg hκi.le hV0]
  have huV : ‖Z.det - 1‖ ^ 2 ≤ cc * linkPotential κ Z := by
    rw [hcc]; nlinarith [det_sub_one_sq_le hκ Z]
  set V := linkPotential κ Z
  set p := ‖defect Z‖
  set u := ‖Z.det - 1‖
  have hp0 : 0 ≤ p := norm_nonneg _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hx : 0 ≤ cc * V := (sq_nonneg _).trans hpV
  refine ⟨k, hk, ?_, h2.trans ?_⟩
  · calc ‖Z - k‖ ^ 2 ≤ (p + 4 * u * e) ^ 2 := by gcongr
      _ ≤ 2 * p ^ 2 + 2 * (16 * e ^ 2) * u ^ 2 := by nlinarith [sq_nonneg (p - 4 * u * e)]
      _ ≤ 2 * (cc * V) + 2 * (16 * e ^ 2) * (cc * V) := by gcongr
      _ ≤ C₁ * V := by
          rw [hC₁]
          have : 0 ≤ (2 + 34 * e + 1) * (cc * V) := by positivity
          linarith
  · have hup : u * p ≤ cc * V := by nlinarith [sq_nonneg (u - p)]
    calc 2 * p ^ 2 + 34 * u ^ 2 * e + u * p
        ≤ 2 * (cc * V) + 34 * (cc * V) * e + cc * V := by gcongr
      _ ≤ C₁ * V := by
          rw [hC₁]
          have : 0 ≤ 2 * (1 + 16 * e ^ 2) * (cc * V) := by positivity
          linarith

/-- The arithmetic of the recovery of the displacement. -/
theorem recovery_arithmetic {κ N a e s V f f₁ f₂ f₃ x y w r q σ β ρ : ℝ} (hκ : 0 < κ) (hN : 1 ≤ N)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hs : 0 ≤ s) (hV : 0 ≤ V) (hf : 0 ≤ f)
    (hβ : β = -(κ / 4) / (8 + 2 * κ * N)) (hρ : ρ = (1 / N - κ / 4) / (2 * κ * N))
    (h1 : |f₁ - (4 * x + 2 * κ * (r * y + q * w))| ≤ a * V * σ) (hσ : σ ≤ s * f)
    (h2 : |f₂ - (8 + 2 * κ * N) * r| ≤ a * V) (h3 : |f₃ - 2 * κ * N * q| ≤ a * V)
    (hy : |y| ≤ f * e) (hw : |w| ≤ f * e) :
    |1 / 2 * x + q / N * w - (1 / 8 * f₁ + β * (y * f₂) + ρ * (w * f₃))| ≤
      (a * s + |β| * e * a + |ρ| * e * a) * f * V := by
  have hβ' : β * (8 + 2 * κ * N) = -(κ / 4) := by
    rw [hβ]; exact div_mul_cancel₀ _ (by positivity)
  have hρ' : ρ * (2 * κ * N) = 1 / N - κ / 4 := by
    rw [hρ]; exact div_mul_cancel₀ _ (by positivity)
  have hid : 1 / 2 * x + q / N * w - (1 / 8 * f₁ + β * (y * f₂) + ρ * (w * f₃)) =
      -(1 / 8 * (f₁ - (4 * x + 2 * κ * (r * y + q * w)))) -
        β * (y * (f₂ - (8 + 2 * κ * N) * r)) - ρ * (w * (f₃ - 2 * κ * N * q)) := by
    linear_combination -(y * r) * hβ' - (w * q) * hρ'
  rw [hid]
  have b1 : |-(1 / 8 * (f₁ - (4 * x + 2 * κ * (r * y + q * w))))| ≤ a * s * (f * V) := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have : a * V * σ ≤ a * V * (s * f) := by gcongr
    have h0 : 0 ≤ a * V * (s * f) := by positivity
    linarith
  have b2 : |β * (y * (f₂ - (8 + 2 * κ * N) * r))| ≤ |β| * e * a * (f * V) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |β| * ((f * e) * (a * V)) := by gcongr
      _ = _ := by ring
  have b3 : |ρ * (w * (f₃ - 2 * κ * N * q))| ≤ |ρ| * e * a * (f * V) := by
    rw [abs_mul, abs_mul]
    calc _ ≤ |ρ| * ((f * e) * (a * V)) := by gcongr
      _ = _ := by ring
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  exact le_of_eq (by ring)

theorem map_recovery (L φ : Matrix n n ℂ →L[ℝ] ℝ) (β ρ : ℝ) (Z : Matrix n n ℂ) :
    L (recovery β ρ Z φ) = 1 / 8 * L (sharp φ) + β * (φ Z * L Z) +
      ρ * (φ (Complex.I • Z) * L (Complex.I • Z)) := by
  rw [recovery_apply, L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_smul, L.map_smul,
    L.map_smul]
  rfl

theorem map_displacement (φ : Matrix n n ℂ →L[ℝ] ℝ) (Z : Matrix n n ℂ) :
    φ (displacement Z) =
      1 / 2 * φ (defect Z * Z) + Z.det.im / Fintype.card n * φ (Complex.I • Z) := by
  rw [displacement, φ.map_add, φ.map_smul, φ.map_smul]
  rfl

theorem abs_apply_le (φ : Matrix n n ℂ →L[ℝ] ℝ) {Z : Matrix n n ℂ} {e : ℝ} (hZ : ‖Z‖ ≤ e) :
    |φ Z| ≤ ‖φ‖ * e :=
  (φ.le_opNorm Z).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))

theorem norm_sharp_le (φ : Matrix n n ℂ →L[ℝ] ℝ) : ‖sharp φ‖ ≤ ‖φ‖ := by
  have h1 : ‖sharp φ‖ ^ 2 ≤ ‖φ‖ * ‖sharp φ‖ := by
    rw [← inn_self, inn_sharp]
    exact (le_abs_self _).trans (abs_apply_le φ le_rfl)
  rcases (norm_nonneg (sharp φ)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [pow_two] at h1) h

/-- Near `SU(N)` the displacement is recovered from the derivative of the potential. -/
theorem exists_newton [Nonempty n] {κ : ℝ} (hκ : 0 < κ) :
    ∃ β ρ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ Z : Matrix n n ℂ, ‖defect Z‖ ≤ 1 → ∀ φ : Matrix n n ℂ →L[ℝ] ℝ,
      |φ (displacement Z) - fderiv ℝ (linkPotential κ) Z (recovery β ρ Z φ)| ≤
        C₂ * ‖φ‖ * linkPotential κ Z := by
  obtain ⟨a, ha0, ha⟩ := exists_fderiv_bounds (n := n) hκ
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ‖(1 : Matrix n n ℂ)‖ + 1 := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact add_nonneg (norm_nonneg _) zero_le_one
  obtain ⟨β, hβ⟩ : ∃ β, β = -(κ / 4) / (8 + 2 * κ * (Fintype.card n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 / (Fintype.card n : ℝ) - κ / 4) / (2 * κ * Fintype.card n) :=
    ⟨_, rfl⟩
  refine ⟨β, ρ, a * 1 + |β| * e * a + |ρ| * e * a, by positivity, fun Z hp1 φ ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := ha Z hp1
  have h1' := h1 (sharp φ)
  have hsY : ∀ Y, inn Y (sharp φ) = φ Y := fun Y ↦ by rw [inn_comm, inn_sharp]
  have hqi : (Z.det - 1).im = Z.det.im := by
    rw [Complex.sub_im, Complex.one_im, sub_zero]
  rw [hsY, hsY, hsY, hqi] at h1'
  rw [hqi] at h3
  have hZn : ‖Z‖ ≤ e := by rw [he]; exact norm_le_of_defect_le_one hp1
  have hIn : ‖Complex.I • Z‖ ≤ e := by rw [norm_I_smul]; exact hZn
  have hσ : ‖sharp φ‖ ≤ 1 * ‖φ‖ := by rw [one_mul]; exact norm_sharp_le φ
  rw [map_displacement, map_recovery]
  exact recovery_arithmetic hκ hN1 ha0 he0 zero_le_one (linkPotential_nonneg hκ.le Z)
    (norm_nonneg _) hβ hρ h1' hσ h2 h3 (abs_apply_le φ hZn) (abs_apply_le φ hIn)

/-- For `κ > 0` the link potential grows quadratically away from `SU(N)`, and the approximate
displacement in the certificate is `displacement`. -/
theorem exists_certificate_specialUnitary [Nonempty n] {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : Laplace.Certificate (linkPotential (n := n) κ) (specialUnitaryGroup n ℂ : Set _),
      c.Q = displacement := by
  obtain ⟨ε, hε, hε4, h1⟩ := exists_le_fderiv (n := n) hκ
  obtain ⟨C₁, hC₁, h2⟩ := exists_near (n := n) hκ
  obtain ⟨β, ρ, C₂, hC₂, h3⟩ := exists_newton (n := n) hκ
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hm : 0 < min 1 κ := lt_min one_pos hκ
  set δ := ε ^ 2 * min 1 κ with hδ
  have hsmall : ∀ Z : Matrix n n ℂ, linkPotential κ Z ≤ δ →
      ‖defect Z‖ ≤ ε ∧ ‖Z.det - 1‖ ≤ ε := by
    intro Z hZ
    constructor
    · refine (sq_le_sq₀ (norm_nonneg _) hε.le).1 ?_
      calc _ ≤ δ := (defect_sq_le hκ.le Z).trans hZ
        _ ≤ ε ^ 2 * 1 := by rw [hδ]; gcongr; exact min_le_left _ _
        _ = _ := mul_one _
    · refine (sq_le_sq₀ (norm_nonneg _) hε.le).1 ?_
      calc _ ≤ κ⁻¹ * δ := (det_sub_one_sq_le hκ Z).trans (by gcongr)
        _ ≤ κ⁻¹ * (ε ^ 2 * κ) := by rw [hδ]; gcongr; exact min_le_right _ _
        _ = _ := by field_simp
  have hV : ∀ Z : Matrix n n ℂ, 0 ≤ linkPotential κ Z := linkPotential_nonneg hκ.le
  exact ⟨{
    Q := displacement
    X := fun Z ↦ defect Z * Z + Z.det.im • (Complex.I • Z)
    A := recovery β ρ
    δ := δ
    C := 1 + C₁ + C₂
    δ_pos := by positivity
    C_nonneg := by positivity
    contDiff_Q := contDiff_displacement
    contDiff_X := contDiff_defect_mul.add (contDiff_real_smul contDiff_im_det contDiff_I_smul)
    contDiff_A := contDiff_recovery β ρ
    le_fderiv := fun Z hZ ↦ by
      have h := h1 Z (hsmall Z hZ).1 (hsmall Z hZ).2
      nlinarith [hV Z]
    near := fun Z hZ ↦ by
      obtain ⟨k, hk, i1, i2⟩ := h2 Z ((hsmall Z hZ).1.trans hε4) ((hsmall Z hZ).2.trans hε4)
      have : C₁ * linkPotential κ Z ≤ (1 + C₁ + C₂) * linkPotential κ Z :=
        mul_le_mul_of_nonneg_right (by linarith) (hV Z)
      exact ⟨k, hk, i1.trans this, i2.trans this⟩
    newton := fun Z hZ φ ↦ by
      refine (h3 Z ((hsmall Z hZ).1.trans (hε4.trans (by norm_num))) φ).trans ?_
      have := hV Z
      gcongr
      linarith }, rfl⟩

/-- For `κ = 0` the link potential grows quadratically away from `U(N)`. -/
theorem exists_certificate_unitary :
    ∃ c : Laplace.Certificate (linkPotential (n := n) 0) (unitaryGroup n ℂ : Set _),
      c.Q = fun Z ↦ (1 / 2 : ℝ) • (defect Z * Z) := by
  have hV : ∀ Z : Matrix n n ℂ, linkPotential 0 Z = ‖defect Z‖ ^ 2 := fun Z ↦ by
    simp [linkPotential]
  have hd : ∀ Z Y : Matrix n n ℂ,
      fderiv ℝ (linkPotential 0) Z Y = 4 * inn (defect Z * Z) Y := fun Z Y ↦ by
    rw [fderiv_linkPotential, zero_mul, add_zero]
  have hsmall : ∀ Z : Matrix n n ℂ, linkPotential 0 Z ≤ 1 / 4 → ‖defect Z‖ ≤ 1 / 2 := by
    intro Z hZ
    rw [hV] at hZ
    nlinarith [norm_nonneg (defect Z)]
  refine ⟨{
    Q := fun Z ↦ (1 / 2 : ℝ) • (defect Z * Z)
    X := fun Z ↦ defect Z * Z
    A := recovery 0 0
    δ := 1 / 4
    C := 2
    δ_pos := by norm_num
    C_nonneg := by norm_num
    contDiff_Q := contDiff_real_smul contDiff_const contDiff_defect_mul
    contDiff_X := contDiff_defect_mul
    contDiff_A := contDiff_recovery 0 0
    le_fderiv := fun Z hZ ↦ ?_
    near := fun Z hZ ↦ ?_
    newton := fun Z hZ φ ↦ ?_ }, rfl⟩
  · have h1 := hsmall Z hZ
    have h2 := norm_defect_mul_sq_ge Z
    rw [hV, hd, inn_self]
    nlinarith [sq_nonneg ‖defect Z‖, norm_nonneg (defect Z)]
  · have h1 := hsmall Z hZ
    obtain ⟨U, -, h3, h4, h5, -⟩ := exists_unitary_second_order (Z := Z) (by linarith)
    refine ⟨U, mem_unitaryGroup_iff.2 h3, ?_, ?_⟩
    · rw [hV]
      have : ‖Z - U‖ ^ 2 ≤ ‖defect Z‖ ^ 2 := by gcongr
      nlinarith [sq_nonneg ‖defect Z‖]
    · rw [hV]; exact h5
  · have : φ ((1 / 2 : ℝ) • (defect Z * Z)) -
        fderiv ℝ (linkPotential 0) Z (recovery 0 0 Z φ) = 0 := by
      rw [hd, recovery_apply, zero_smul, zero_smul, add_zero, add_zero, inn_smul_right,
        inn_comm, inn_sharp, map_smul, smul_eq_mul]
      ring
    rw [this, abs_zero]
    have := linkPotential_nonneg le_rfl Z
    positivity

end LGT.Orbifold
