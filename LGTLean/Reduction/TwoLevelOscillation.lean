/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoLevelSurvival

/-!
# The oscillation between two levels, for all times

Let `H` be a real symmetric matrix with nonpositive elements outside the diagonal, and let `S` and
`B` be two sites that are not coupled directly and whose diagonal elements are lower than all
others, up to a perturbation that is bounded as a form. Let `φ` and `φ'` be the two lowest
eigenvectors, with the energies `E ≤ E'`.

* `LGT.TwoLevel.outside_le`: **the weights outside are of the second order**, whatever the
  difference of the two diagonal elements is, by the sum of the two lowest eigenvalues.
* `LGT.TwoLevel.detuning_sub_le`: the detuning of the two levels is the difference of the diagonal
  elements up to the second order.
* `LGT.TwoLevel.abs_transition_sub_le`, `LGT.TwoLevel.abs_return_sub_le`: **the formula of Rabi**
  for all times. The time does not enter the error, since the evolution between two sites is that of
  the two eigenvectors up to the weight of the sites outside them (`LGT.TwoLevel.norm_exp_sub_le`).
* `LGT.TwoLevel.splitting_le`: **an upper bound of the splitting** by the flow of the ground state
  through the middle between `S` and `B`.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix WithLp

noncomputable section

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X] {H : Matrix X X ℝ}

/-! ### The evolution in two eigenvectors -/

section Evolution

open scoped Matrix.Norms.L2Operator

/-- The elements of the evolution are at most one. -/
theorem norm_exp_le_one [DecidableEq X] (hH : H.IsSymm) (S B : X) (T : ℝ) :
    ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) B S‖ ≤ 1 := by
  have hAh : (H.map Complex.ofReal).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [map_apply, map_apply, hH.apply, Complex.star_def, Complex.conj_ofReal]
  have h1 := PeriodicAverage.exp_smul_I_smul_mem_unitary hAh (-T)
  have h2 : NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) =
      NormedSpace.exp ((-T) • (Complex.I • H.map Complex.ofReal)) := by
    congr 1
    rw [Complex.coe_smul, neg_smul, smul_neg, neg_smul]
  rw [h2]
  exact entry_norm_bound_of_unitary h1 B S

end Evolution

/-! ### The two levels -/

/-- **Two levels**: the ground state `φ` and the next eigenvector `φ'` of `H`, with the energies
`E ≤ E'`, for a matrix whose form is at least that of the diagonal `W` minus `κ`, where `W` agrees
with the diagonal of `H` at the two sites `S`, `B` and exceeds both by `g` elsewhere. -/
structure IsTwoLevel (H : Matrix X X ℝ) (S B : X) (κ g E E' : ℝ) (φ φ' : X → ℝ) : Prop where
  ground : IsGroundState H E φ
  pos_string : 0 < φ S
  nonneg_broken : 0 ≤ φ B
  normalized : φ' ⬝ᵥ φ' = 1
  orthogonal : φ ⬝ᵥ φ' = 0
  eigen : H *ᵥ φ' = E' • φ'
  le : E ≤ E'
  next : ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y
  ne : S ≠ B
  uncoupled : H S B = 0
  gap_pos : 0 < g
  form : ∃ W : X → ℝ, (∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) ∧
    W S = H S S ∧ W B = H B B ∧ ∀ x, x ≠ S → x ≠ B → max (H S S) (H B B) + g ≤ W x

/-- The weight of the two sites outside the two eigenvectors. -/
def outside (S B : X) (φ φ' : X → ℝ) : ℝ := (1 - φ S ^ 2 - φ' S ^ 2) + (1 - φ B ^ 2 - φ' B ^ 2)

/-- The frequency of the transitions. -/
def coupling (S B : X) (E E' : ℝ) (φ : X → ℝ) : ℝ :=
  (E' - E) * (φ S * φ B) / (φ S ^ 2 + φ B ^ 2)

/-- The detuning of the two levels. -/
def detuning (S B : X) (E E' : ℝ) (φ : X → ℝ) : ℝ :=
  (E' - E) * (φ S ^ 2 - φ B ^ 2) / (φ S ^ 2 + φ B ^ 2)

section Sites

variable [DecidableEq X]

theorem sum_sq_le_one {y : X → ℝ} (hy : y ⬝ᵥ y = 1) {S B : X} (hne : S ≠ B) :
    y S ^ 2 + y B ^ 2 ≤ 1 := by
  rw [← hy, dotProduct, ← add_sum_erase _ _ (mem_univ S),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
  have : 0 ≤ ∑ x ∈ (univ.erase S).erase B, y x * y x := sum_nonneg fun x _ ↦ mul_self_nonneg _
  nlinarith

/-- The part of a site outside two orthonormal vectors has the length `1 - φ_S² - φ'_S²`, and the
inner product of two such parts is `-(φ_S φ_B + φ'_S φ'_B)`. -/
theorem outside_bounds {φ φ' : X → ℝ} (hφ0 : φ ⬝ᵥ φ = 1) (hφ1 : φ' ⬝ᵥ φ' = 1)
    (horth : φ ⬝ᵥ φ' = 0) {S B : X} (hne : S ≠ B) :
    0 ≤ 1 - φ S ^ 2 - φ' S ^ 2 ∧ 0 ≤ 1 - φ B ^ 2 - φ' B ^ 2 ∧
      2 * |φ S * φ B + φ' S * φ' B| ≤ outside S B φ φ' := by
  have horth' : φ' ⬝ᵥ φ = 0 := by rw [dotProduct_comm]; exact horth
  let ρ : X → X → ℝ := fun z ↦ Pi.single z 1 - φ z • φ - φ' z • φ'
  have ho : ∀ z, φ ⬝ᵥ ρ z = 0 ∧ φ' ⬝ᵥ ρ z = 0 := fun z ↦ by
    constructor <;>
    · simp only [ρ, dotProduct_sub, dotProduct_single, dotProduct_smul, hφ0, hφ1,
        horth, horth', smul_eq_mul]
      ring
  have hin : ∀ y z, ρ y ⬝ᵥ ρ z = (if y = z then 1 else 0) - φ y * φ z - φ' y * φ' z :=
    fun y z ↦ by
      have h1 : ρ y ⬝ᵥ ρ z = (Pi.single y 1 - φ y • φ - φ' y • φ') ⬝ᵥ ρ z := rfl
      rw [h1, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, (ho z).1,
        (ho z).2, single_dotProduct]
      simp only [ρ, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      ring
  have hnn : ∀ y : X → ℝ, 0 ≤ y ⬝ᵥ y := fun y ↦ sum_nonneg fun z _ ↦ mul_self_nonneg _
  have h1 := hnn (ρ S)
  have h2 := hnn (ρ B)
  have h3 := hnn (ρ S + ρ B)
  have h4 := hnn (ρ S - ρ B)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, hin, hne, hne.symm,
    ite_true, ite_false] at h1 h2 h3 h4
  refine ⟨by linarith, by linarith, ?_⟩
  rw [outside, show ∀ t : ℝ, 2 * |t| = |2 * t| from fun t ↦ by rw [abs_mul, abs_two], abs_le]
  constructor <;> linarith

namespace IsTwoLevel

variable {S B : X} {κ g E E' : ℝ} {φ φ' : X → ℝ} (h : IsTwoLevel H S B κ g E E' φ φ')
include h

theorem outside_nonneg : 0 ≤ outside S B φ φ' := by
  obtain ⟨h1, h2, -⟩ := outside_bounds h.ground.normalized h.normalized h.orthogonal h.ne
  exact add_nonneg h1 h2

/-- The weight of the ground state outside the two sites. -/
theorem one_sub_le_outside : 1 - φ S ^ 2 - φ B ^ 2 ≤ outside S B φ φ' := by
  have := sum_sq_le_one h.normalized h.ne
  rw [outside]
  linarith

theorem weight_pos : 0 < φ S ^ 2 + φ B ^ 2 :=
  add_pos_of_pos_of_nonneg (pow_pos h.pos_string 2) (sq_nonneg _)

/-- The two lowest energies are together at most the two diagonal elements. -/
theorem add_le (hH : H.IsSymm) : E + E' ≤ H S S + H B B := by
  have hw := h.weight_pos
  have hBS : H B S = 0 := by rw [hH.apply]; exact h.uncoupled
  have hform : ∀ c d : ℝ, (c • Pi.single S 1 + d • Pi.single B 1 : X → ℝ) ⬝ᵥ
      H *ᵥ (c • Pi.single S 1 + d • Pi.single B 1) = c ^ 2 * H S S + d ^ 2 * H B B := fun c d ↦ by
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct,
      Matrix.col_apply, h.uncoupled, hBS, smul_eq_mul]
    ring
  have hself : ∀ c d : ℝ, (c • Pi.single S 1 + d • Pi.single B 1 : X → ℝ) ⬝ᵥ
      (c • Pi.single S 1 + d • Pi.single B 1) = c ^ 2 + d ^ 2 := fun c d ↦ by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct,
      Pi.single_eq_same, Pi.single_eq_of_ne h.ne, Pi.single_eq_of_ne h.ne.symm, smul_eq_mul]
    ring
  have h1 := h.ground.le (φ S • Pi.single S 1 + φ B • Pi.single B 1)
  have h2 := h.next (φ B • Pi.single S 1 + (-φ S) • Pi.single B 1) (by
    simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul]
    ring)
  rw [hform, hself] at h1 h2
  nlinarith

/-- **The weight outside the two levels is of the second order**, whatever the difference of the
two diagonal elements is. -/
theorem outside_le (hH : H.IsSymm) :
    g * outside S B φ φ' ≤ 2 * κ ∧ H S S + H B B - 2 * κ ≤ E + E' := by
  obtain ⟨W, hform, hWS, hWB, hW⟩ := h.form
  have h1 := weight_le h.ne hform hWS hWB hW h.ground.normalized
  have h2 := weight_le h.ne hform hWS hWB hW h.normalized
  rw [h.ground.eigen, dotProduct_smul, h.ground.normalized, smul_eq_mul, mul_one] at h1
  rw [h.eigen, dotProduct_smul, h.normalized, smul_eq_mul, mul_one] at h2
  obtain ⟨h3, h4, -⟩ := outside_bounds h.ground.normalized h.normalized h.orthogonal h.ne
  have h5 := mul_nonneg (sub_nonneg.2 (le_max_left (H S S) (H B B))) h3
  have h6 := mul_nonneg (sub_nonneg.2 (le_max_right (H S S) (H B B))) h4
  have h7 := h.add_le hH
  have h8 : H S S + H B B + g * outside S B φ φ' - 2 * κ ≤ E + E' := by
    rw [outside]
    linarith
  exact ⟨by linarith, by linarith [mul_nonneg h.gap_pos.le h.outside_nonneg]⟩

/-- **The detuning** is the difference of the two diagonal elements up to the second order. -/
theorem detuning_sub_le (hH : H.IsSymm) (hκ : 4 * κ ≤ g) (hD : |H B B - H S S| ≤ g / 2) :
    |detuning S B E E' φ - (H B B - H S S)| ≤ 6 * κ := by
  obtain ⟨h1, h2⟩ := h.outside_le hH
  have hT : ∀ z, E' - φ z ^ 2 * (E' - E) ≤ H z z := fun z ↦ by
    have h3 := h.next (Pi.single z 1 - φ z • φ) (by
      rw [dotProduct_sub, dotProduct_smul, h.ground.normalized, dotProduct_single, smul_eq_mul]
      ring)
    have h4 : (Pi.single z 1 - φ z • φ) ⬝ᵥ (Pi.single z 1 - φ z • φ) = 1 - φ z ^ 2 := by
      rw [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, h.ground.normalized, single_dotProduct, single_dotProduct,
        dotProduct_single, Pi.single_eq_same]
      simp only [smul_eq_mul]
      ring
    have h5 : (Pi.single z 1 - φ z • φ) ⬝ᵥ H *ᵥ (Pi.single z 1 - φ z • φ) =
        H z z - φ z ^ 2 * E := by
      have h6 : Pi.single z 1 ⬝ᵥ H *ᵥ φ = E * φ z := by
        rw [h.ground.eigen, single_dotProduct]
        simp
      rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_mulVec_symm hH φ,
        h6, h.ground.eigen, dotProduct_smul, h.ground.normalized, mulVec_single_one,
        single_dotProduct]
      simp only [Matrix.col_apply, smul_eq_mul]
      ring
    rw [h4, h5] at h3
    linarith
  have hS := hT S
  have hB := hT B
  have hw := h.weight_pos
  have hw1 := sum_sq_le_one h.ground.normalized h.ne
  have he := h.one_sub_le_outside
  have he0 := h.outside_nonneg
  have hg := h.gap_pos
  have hG : 0 ≤ E' - E := sub_nonneg.2 h.le
  have hκ0 : 0 ≤ κ := by nlinarith
  set x := φ S ^ 2 with hx
  set y := φ B ^ 2 with hy
  set e := outside S B φ φ'
  set δ := detuning S B E E' φ with hδ
  have hδe : δ * (x + y) = (E' - E) * (x - y) := by
    rw [hδ, detuning, ← hx, ← hy, div_mul_cancel₀ _ hw.ne']
  have h3 : |(E' - E) * (x - y) - (H B B - H S S)| ≤ 2 * κ := by
    have h4 : 0 ≤ (E' - E) * (1 - x - y) := mul_nonneg hG (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  rw [← hδe] at h3
  have h4 : g * (1 - (x + y)) ≤ 2 * κ := by nlinarith
  have h5 : 1 / 2 ≤ x + y := by nlinarith
  -- the bound of the detuning itself
  have h6 : |δ| * (x + y) ≤ g := by
    have h7 : |δ * (x + y)| ≤ g / 2 + 2 * κ := by
      have := abs_sub_abs_le_abs_sub (δ * (x + y)) (H B B - H S S)
      linarith
    rw [abs_mul, abs_of_pos hw] at h7
    linarith
  have h8 : |δ| ≤ 2 * g := by nlinarith [abs_nonneg δ]
  have h9 : |δ - δ * (x + y)| ≤ 4 * κ := by
    rw [show δ - δ * (x + y) = δ * (1 - (x + y)) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - (x + y))]
    calc _ ≤ 2 * g * (1 - (x + y)) := mul_le_mul_of_nonneg_right h8 (by linarith)
      _ ≤ _ := by linarith
  calc |δ - (H B B - H S S)| = |(δ - δ * (x + y)) + (δ * (x + y) - (H B B - H S S))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The frequency of the oscillation is half the splitting. -/
theorem sq_add_sq : coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4 =
    ((E' - E) / 2) ^ 2 := by
  have hw := h.weight_pos.ne'
  rw [coupling, detuning]
  field_simp
  ring

theorem sqrt_sq_add_sq : √(coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) =
    (E' - E) / 2 := by
  rw [h.sq_add_sq, Real.sqrt_sq (by linarith [h.le])]

/-- The factor of the formula of Rabi and the weights of the ground state. -/
theorem rabi_factor (T : ℝ) :
    4 * φ S ^ 2 * φ B ^ 2 / (φ S ^ 2 + φ B ^ 2) ^ 2 * Real.sin ((E' - E) / 2 * T) ^ 2 =
      coupling S B E E' φ ^ 2 / (coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) *
        Real.sin (√(coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) * T) ^ 2 := by
  rw [h.sqrt_sq_add_sq, h.sq_add_sq]
  have hw := h.weight_pos.ne'
  by_cases hG : E' - E = 0
  · simp [hG]
  · congr 1
    rw [coupling]
    field_simp
    ring

omit h in
/-- The absolute value of a sum of two phases. -/
theorem normSq_phases (T E E' p : ℝ) :
    ‖Complex.exp (-(T * E : ℝ) * Complex.I) * (p : ℝ) +
      Complex.exp (-(T * E' : ℝ) * Complex.I) * ((1 - p : ℝ) : ℂ)‖ ^ 2 =
        1 - 4 * p * (1 - p) * Real.sin ((E' - E) / 2 * T) ^ 2 := by
  have h1 : Real.cos (T * E' - T * E) = 1 - 2 * Real.sin ((E' - E) / 2 * T) ^ 2 := by
    rw [show T * E' - T * E = 2 * ((E' - E) / 2 * T) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.ofReal_neg, ← Complex.ofReal_neg]
  simp only [Complex.add_re, Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  rw [Real.cos_sub] at h1
  linear_combination (2 * p * (1 - p)) * h1 + p ^ 2 * Real.sin_sq_add_cos_sq (T * E) +
    (1 - p) ^ 2 * Real.sin_sq_add_cos_sq (T * E')

omit h in
theorem norm_sub_phases (T E E' p : ℝ) :
    ‖Complex.exp (-(T * E : ℝ) * Complex.I) * (p : ℝ) -
      Complex.exp (-(T * E' : ℝ) * Complex.I) * (p : ℝ)‖ ^ 2 =
        4 * p ^ 2 * Real.sin ((E' - E) / 2 * T) ^ 2 := by
  have h1 : Real.cos (T * E' - T * E) = 1 - 2 * Real.sin ((E' - E) / 2 * T) ^ 2 := by
    rw [show T * E' - T * E = 2 * ((E' - E) / 2 * T) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.ofReal_neg, ← Complex.ofReal_neg]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  rw [Real.cos_sub] at h1
  linear_combination (-2 * p ^ 2) * h1 + p ^ 2 * Real.sin_sq_add_cos_sq (T * E) +
    p ^ 2 * Real.sin_sq_add_cos_sq (T * E')

omit h in
/-- Two numbers between zero and one that are close have close squares. -/
theorem abs_sq_sub_sq_le {u v d : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ^ 2 ≤ 1)
    (hd : |u - v| ≤ d) : |u ^ 2 - v ^ 2| ≤ 2 * d := by
  have hv2 : v ≤ 1 := by nlinarith
  rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ u + v)]
  nlinarith [abs_nonneg (u - v)]

/-- **The formula of Rabi for the transition**, for all times. -/
theorem abs_transition_sub_le (hH : H.IsSymm) (T : ℝ) :
    |‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) B S‖ ^ 2 -
      coupling S B E E' φ ^ 2 / (coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) *
        Real.sin (√(coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) * T) ^ 2| ≤
      4 * outside S B φ φ' := by
  obtain ⟨-, -, h1⟩ := outside_bounds h.ground.normalized h.normalized h.orthogonal h.ne
  have h2 := norm_exp_sub_le hH h.ground.normalized h.normalized h.orthogonal h.ground.eigen
    h.eigen S B T
  have h3 := norm_exp_le_one hH S B T
  have he := h.one_sub_le_outside
  have hw := h.weight_pos
  have hw1 := sum_sq_le_one h.ground.normalized h.ne
  rw [← h.rabi_factor]
  change _ ≤ outside S B φ φ' / 2 at h2
  set e := outside S B φ φ'
  set s := Real.sin ((E' - E) / 2 * T) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := Real.sin_sq_le_one _
  set u := NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) B S
  set e₀ := Complex.exp (-(T * E : ℝ) * Complex.I)
  set e₁ := Complex.exp (-(T * E' : ℝ) * Complex.I) with he₁
  have hn1 : ‖e₁‖ = 1 := by rw [he₁, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  set v := e₀ * (φ S * φ B : ℝ) - e₁ * (φ S * φ B : ℝ) with hv
  have hv2 : ‖v‖ ^ 2 = 4 * (φ S * φ B) ^ 2 * s := norm_sub_phases T E E' _
  have h4 : ‖u - v‖ ≤ e := by
    have h5 : u - v = (u - (e₀ * (φ B * φ S : ℝ) + e₁ * (φ' B * φ' S : ℝ))) +
        e₁ * (φ S * φ B + φ' S * φ' B : ℝ) := by
      rw [hv]
      push_cast
      ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have h6 : 4 * (φ S * φ B) ^ 2 ≤ (φ S ^ 2 + φ B ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (φ S ^ 2 - φ B ^ 2)]
  have h7 := abs_sq_sub_sq_le (norm_nonneg u) h3 (norm_nonneg v) (by
    rw [hv2]
    nlinarith [sq_nonneg (φ S * φ B)]) ((abs_norm_sub_norm_le u v).trans h4)
  rw [hv2] at h7
  -- the normalization of the weights
  set p := 4 * φ S ^ 2 * φ B ^ 2 / (φ S ^ 2 + φ B ^ 2) ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    linarith
  have hpe : 4 * (φ S * φ B) ^ 2 = p * (φ S ^ 2 + φ B ^ 2) ^ 2 := by
    rw [hp]
    field_simp
  have h8 : |4 * (φ S * φ B) ^ 2 * s - p * s| ≤ 2 * e := by
    have h9 : 1 - (φ S ^ 2 + φ B ^ 2) ^ 2 ≤ 2 * e := by nlinarith
    have h10 : 0 ≤ 1 - (φ S ^ 2 + φ B ^ 2) ^ 2 := by nlinarith
    have h11 : p * s ≤ 1 := mul_le_one₀ hp1 hs0 hs1
    have h12 : 0 ≤ p * s := mul_nonneg hp0 hs0
    rw [hpe, abs_le]
    constructor <;> nlinarith
  calc _ = |(‖u‖ ^ 2 - 4 * (φ S * φ B) ^ 2 * s) + (4 * (φ S * φ B) ^ 2 * s - p * s)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The formula of Rabi for the return**, for all times. -/
theorem abs_return_sub_le (hH : H.IsSymm) (T : ℝ) :
    |‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ ^ 2 -
      (1 - coupling S B E E' φ ^ 2 / (coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) *
        Real.sin (√(coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) * T) ^ 2)| ≤
      8 * outside S B φ φ' := by
  obtain ⟨g1, g2, -⟩ := outside_bounds h.ground.normalized h.normalized h.orthogonal h.ne
  have h2 := norm_exp_sub_le hH h.ground.normalized h.normalized h.orthogonal h.ground.eigen
    h.eigen S S T
  have h3 := norm_exp_le_one hH S S T
  have he := h.one_sub_le_outside
  have hw := h.weight_pos
  have hw1 := sum_sq_le_one h.ground.normalized h.ne
  have hρ : 1 - φ S ^ 2 - φ' S ^ 2 ≤ outside S B φ φ' := by rw [outside]; linarith
  rw [← h.rabi_factor]
  set e := outside S B φ φ'
  set s := Real.sin ((E' - E) / 2 * T) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := Real.sin_sq_le_one _
  set u := NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S
  set e₀ := Complex.exp (-(T * E : ℝ) * Complex.I)
  set e₁ := Complex.exp (-(T * E' : ℝ) * Complex.I) with he₁
  have hn1 : ‖e₁‖ = 1 := by rw [he₁, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  set v := e₀ * (φ S ^ 2 : ℝ) + e₁ * (1 - φ S ^ 2 : ℝ) with hv
  have hv2 : ‖v‖ ^ 2 = 1 - 4 * φ S ^ 2 * (1 - φ S ^ 2) * s := normSq_phases T E E' _
  have h4 : ‖u - v‖ ≤ 2 * e := by
    have h5 : u - v = (u - (e₀ * (φ S * φ S : ℝ) + e₁ * (φ' S * φ' S : ℝ))) +
        e₁ * (-(1 - φ S ^ 2 - φ' S ^ 2) : ℝ) := by
      rw [hv]
      push_cast
      ring
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hn1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg g1]
    linarith
  have hx1 : φ S ^ 2 ≤ 1 := by nlinarith [sq_nonneg (φ B)]
  have h7 := abs_sq_sub_sq_le (norm_nonneg u) h3 (norm_nonneg v) (by
    rw [hv2]
    have : 0 ≤ 4 * φ S ^ 2 * (1 - φ S ^ 2) * s :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hs0
    linarith) ((abs_norm_sub_norm_le u v).trans h4)
  rw [hv2] at h7
  set p := 4 * φ S ^ 2 * φ B ^ 2 / (φ S ^ 2 + φ B ^ 2) ^ 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity)]
    nlinarith [sq_nonneg (φ S ^ 2 - φ B ^ 2)]
  have hpe : 4 * φ S ^ 2 * φ B ^ 2 = p * (φ S ^ 2 + φ B ^ 2) ^ 2 := by
    rw [hp]
    field_simp
  have h8 : |4 * φ S ^ 2 * (1 - φ S ^ 2) - p| ≤ 4 * e := by
    have h9 : 1 - (φ S ^ 2 + φ B ^ 2) ^ 2 ≤ 2 * e := by nlinarith
    have h10 : 0 ≤ 1 - (φ S ^ 2 + φ B ^ 2) ^ 2 := by nlinarith
    have h11 : 4 * φ S ^ 2 * (1 - φ S ^ 2) = 4 * φ S ^ 2 * φ B ^ 2 +
        4 * φ S ^ 2 * (1 - φ S ^ 2 - φ B ^ 2) := by ring
    have h12 : φ S ^ 2 * (1 - φ S ^ 2 - φ B ^ 2) ≤ 1 * e :=
      mul_le_mul hx1 he (by linarith) zero_le_one
    have h13 : 0 ≤ φ S ^ 2 * (1 - φ S ^ 2 - φ B ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [h11, hpe, abs_le]
    constructor <;> nlinarith
  calc _ = |(‖u‖ ^ 2 - (1 - 4 * φ S ^ 2 * (1 - φ S ^ 2) * s)) -
        (4 * φ S ^ 2 * (1 - φ S ^ 2) - p) * s| := by ring_nf
    _ ≤ |‖u‖ ^ 2 - (1 - 4 * φ S ^ 2 * (1 - φ S ^ 2) * s)| +
        |(4 * φ S ^ 2 * (1 - φ S ^ 2) - p) * s| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hs0]
      nlinarith [abs_nonneg (4 * φ S ^ 2 * (1 - φ S ^ 2) - p)]

end IsTwoLevel

end Sites

/-! ### The upper bound of the splitting -/

/-- **The form of a multiple of the ground state** as a sum of squares. -/
theorem form_mul_eq_sum (hH : H.IsSymm) {E : ℝ} {φ : X → ℝ} (hφ : H *ᵥ φ = E • φ) (f : X → ℝ) :
    2 * ((fun x ↦ f x * φ x) ⬝ᵥ H *ᵥ (fun x ↦ f x * φ x) -
      E * ((fun x ↦ f x * φ x) ⬝ᵥ fun x ↦ f x * φ x)) =
        ∑ x, ∑ y, -H x y * (φ x * φ y) * (f x - f y) ^ 2 := by
  have h1 : ∀ x, ∑ y, H x y * φ y = E * φ x := fun x ↦ congrFun hφ x
  have h3 : ∑ x, ∑ y, H x y * (φ x * φ y) * f x ^ 2 =
      E * ((fun x ↦ f x * φ x) ⬝ᵥ fun x ↦ f x * φ x) := by
    rw [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    calc _ = f x ^ 2 * φ x * ∑ y, H x y * φ y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ = _ := by rw [h1]; ring
  have h4 : ∑ x, ∑ y, H x y * (φ x * φ y) * f y ^ 2 =
      E * ((fun x ↦ f x * φ x) ⬝ᵥ fun x ↦ f x * φ x) := by
    rw [sum_comm, ← h3]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hH.apply x y]; ring
  have h5 : (fun x ↦ f x * φ x) ⬝ᵥ H *ᵥ (fun x ↦ f x * φ x) =
      ∑ x, ∑ y, H x y * (φ x * φ y) * (f x * f y) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring
  rw [mul_sub, h5, two_mul (E * _)]
  nth_rw 1 [← h3]
  rw [← h4, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ ↦ by ring

/-- The weight in the estimate of the ground state: it grows by the factor `r` with each step away
from both ends. -/
def growth (r : ℝ) (k j : ℕ) : ℝ := r ^ min j (k - j)

/-- **The ground state decays away from the two sites.** Let `F` change by at most one with each
hop. The hops in the ground state with the weights `growth r k F` are at least the energies. -/
theorem sum_growth_le (hH : H.IsSymm) (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {E : ℝ} {φ : X → ℝ}
    (hφ : H *ᵥ φ = E • φ) (h0 : ∀ x, 0 ≤ φ x) {F : X → ℕ} {k : ℕ}
    (hF : ∀ x y, H x y ≠ 0 → F x ≤ F y + 1) {r : ℝ} (hr : 1 ≤ r) [DecidableEq X] :
    ∑ x, (H x x - E) * (growth r k (F x) * φ x) ^ 2 ≤
      (1 + r / 2) * ∑ x, ∑ y, (if x = y then 0 else -H x y) *
        ((growth r k (F x) * φ x) * (growth r k (F y) * φ y)) := by
  have hr0 : 0 < r := by linarith
  have h1 := form_mul_eq_sum hH hφ fun x ↦ growth r k (F x)
  have h2 : ∑ x, ∑ y, -H x y * (φ x * φ y) * (growth r k (F x) - growth r k (F y)) ^ 2 ≤
      r * ∑ x, ∑ y, (if x = y then 0 else -H x y) *
        ((growth r k (F x) * φ x) * (growth r k (F y) * φ y)) := by
    simp only [mul_sum]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [hxy]
    rw [ite_eq_right hxy]
    by_cases hz : H x y = 0
    · simp [hz]
    have h3 : 0 ≤ -H x y * (φ x * φ y) :=
      mul_nonneg (neg_nonneg.2 (hneg x y hxy)) (mul_nonneg (h0 x) (h0 y))
    have h4 : (growth r k (F x) - growth r k (F y)) ^ 2 ≤
        r * (growth r k (F x) * growth r k (F y)) := by
      have h5 := hF x y hz
      have h6 := hF y x (by rwa [hH.apply])
      have hp : ∀ j : ℕ, 0 < r ^ j := fun j ↦ pow_pos hr0 j
      have key : ∀ i j : ℕ, i ≤ j + 1 → j ≤ i + 1 → (r ^ i - r ^ j) ^ 2 ≤ r * (r ^ i * r ^ j) :=
        fun i j hij hji ↦ by
          rcases (by omega : i = j ∨ i = j + 1 ∨ j = i + 1) with rfl | rfl | rfl
          · rw [sub_self, zero_pow two_ne_zero]
            exact mul_nonneg hr0.le (mul_nonneg (hp i).le (hp i).le)
          · rw [pow_succ r j]
            nlinarith [mul_nonneg (sq_nonneg (r ^ j)) (by linarith : 0 ≤ 2 * r - 1)]
          · rw [pow_succ r i]
            nlinarith [mul_nonneg (sq_nonneg (r ^ i)) (by linarith : 0 ≤ 2 * r - 1)]
      exact key _ _ (by omega) (by omega)
    calc _ ≤ -H x y * (φ x * φ y) * (r * (growth r k (F x) * growth r k (F y))) :=
          mul_le_mul_of_nonneg_left h4 h3
      _ = _ := by ring
  have h3 : (fun x ↦ growth r k (F x) * φ x) ⬝ᵥ H *ᵥ (fun x ↦ growth r k (F x) * φ x) -
      E * ((fun x ↦ growth r k (F x) * φ x) ⬝ᵥ fun x ↦ growth r k (F x) * φ x) =
        ∑ x, (H x x - E) * (growth r k (F x) * φ x) ^ 2 -
          ∑ x, ∑ y, (if x = y then 0 else -H x y) *
            ((growth r k (F x) * φ x) * (growth r k (F y) * φ y)) := by
    simp only [dotProduct, mulVec, mul_sum]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have h4 : ∑ y, (growth r k (F x) * φ x * (H x y * (growth r k (F y) * φ y)) +
        (if x = y then 0 else -H x y) * ((growth r k (F x) * φ x) * (growth r k (F y) * φ y))) =
          H x x * (growth r k (F x) * φ x) ^ 2 := by
      rw [sum_eq_single x (fun y _ hy ↦ by rw [ite_eq_right hy.symm]; ring) fun h ↦
        absurd (mem_univ _) h, ite_eq_left rfl]
      ring
    rw [sum_add_distrib] at h4
    linarith
  rw [h3] at h1
  linarith

/-- **An upper bound of the splitting**: the sign of the distance to the middle times the ground
state is a trial state for the next level, and its energy is the flow through the middle. -/
theorem splitting_le [DecidableEq X] (hH : H.IsSymm) (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {E E' : ℝ}
    {φ : X → ℝ} (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 ≤ φ x)
    (hnext : ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hle : E ≤ E') {S B : X}
    (hne : S ≠ B) (heq : φ S = φ B) {F : X → ℕ} {m : ℕ} (hFS : F S = 2 * m + 1) (hFB : F B = 0)
    (hF : ∀ x y, H x y ≠ 0 → F x ≤ F y + 1) {r : ℝ} (hr : 1 ≤ r) :
    (E' - E) * (1 - (1 - 2 * φ S ^ 2) ^ 2) ≤
      2 * (∑ x, ∑ y, (if x = y then 0 else -H x y) * ((growth r (2 * m + 1) (F x) * φ x) *
        (growth r (2 * m + 1) (F y) * φ y))) / r ^ (2 * m) := by
  have hr0 : 0 < r := by linarith
  set f : X → ℝ := fun x ↦ if m < F x then 1 else -1 with hf
  have hf2 : ∀ x, f x ^ 2 = 1 := fun x ↦ by simp only [hf]; split_ifs <;> norm_num
  set ψ : X → ℝ := fun x ↦ f x * φ x with hψ
  have hψψ : ψ ⬝ᵥ ψ = 1 := by
    rw [← hφ.normalized]
    exact sum_congr rfl fun x _ ↦ by
      rw [hψ]
      calc f x * φ x * (f x * φ x) = f x ^ 2 * (φ x * φ x) := by ring
        _ = _ := by rw [hf2, one_mul]
  set o := φ ⬝ᵥ ψ with ho
  have hform := form_mul_eq_sum hH hφ.eigen f
  change 2 * (ψ ⬝ᵥ H *ᵥ ψ - E * (ψ ⬝ᵥ ψ)) = _ at hform
  rw [hψψ, mul_one] at hform
  -- the trial state
  have h1 : (E' - E) * (1 - o ^ 2) ≤ ψ ⬝ᵥ H *ᵥ ψ - E := by
    have h2 := hnext (ψ + (-o) • φ) (by
      rw [dotProduct_add, dotProduct_smul, hφ.normalized, smul_eq_mul, ← ho]
      ring)
    have h3 : φ ⬝ᵥ H *ᵥ ψ = E * o := by
      rw [dotProduct_mulVec_symm hH, hφ.eigen, dotProduct_smul, dotProduct_comm ψ, smul_eq_mul]
    have h4 : φ ⬝ᵥ H *ᵥ φ = E := by
      rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one]
    rw [form_add hH, self_add, hψψ, hφ.normalized, ← ho, h3, h4] at h2
    linarith
  have h2 : o ^ 2 ≤ (1 - 2 * φ S ^ 2) ^ 2 := by
    have h3 : |o| ≤ 1 - 2 * φ S ^ 2 := by
      have h4 : o = ∑ x ∈ (univ.erase S).erase B, φ x * (f x * φ x) := by
        have hS : f S = 1 := ite_eq_left (by omega)
        have hB : f B = -1 := ite_eq_right (by omega)
        rw [ho, dotProduct, ← add_sum_erase _ _ (mem_univ S),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
        simp only [hψ, hS, hB, ← heq]
        ring
      have h5 : ∑ x ∈ (univ.erase S).erase B, φ x * φ x = 1 - 2 * φ S ^ 2 := by
        rw [← hφ.normalized, dotProduct, ← add_sum_erase _ _ (mem_univ S),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩), ← heq]
        ring
      rw [h4, ← h5]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
      have h6 : |f x| = 1 := by simp only [hf]; split_ifs <;> simp
      rw [abs_mul, abs_mul, h6, one_mul, abs_mul_abs_self]
    rw [← sq_abs o]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h3 : (E' - E) * (1 - (1 - 2 * φ S ^ 2) ^ 2) ≤ (E' - E) * (1 - o ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  -- the flow through the middle
  have h4 : ∑ x, ∑ y, -H x y * (φ x * φ y) * (f x - f y) ^ 2 ≤
      4 * (∑ x, ∑ y, (if x = y then 0 else -H x y) * ((growth r (2 * m + 1) (F x) * φ x) *
        (growth r (2 * m + 1) (F y) * φ y))) / r ^ (2 * m) := by
    rw [le_div_iff₀ (pow_pos hr0 _)]
    simp only [mul_sum, sum_mul]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [hxy]
    rw [ite_eq_right hxy]
    have h5 : 0 ≤ -H x y * (φ x * φ y) :=
      mul_nonneg (neg_nonneg.2 (hneg x y hxy)) (mul_nonneg (h0 x) (h0 y))
    have hg : ∀ j, 0 ≤ growth r (2 * m + 1) j := fun j ↦ (pow_pos hr0 _).le
    by_cases hz : H x y = 0
    · simp [hz]
    have h6 := hF x y hz
    have h7 := hF y x (by rwa [hH.apply])
    by_cases hc : (m < F x ↔ m < F y)
    · have h8 : f x = f y := by simp only [hf, hc]
      rw [h8, sub_self]
      have := mul_nonneg h5 (mul_nonneg (hg (F x)) (hg (F y)))
      nlinarith
    · have h8 : (f x - f y) ^ 2 = 4 := by
        simp only [hf]
        split_ifs with g1 g2 g2
        · exact absurd (iff_of_true g1 g2) hc
        · norm_num
        · norm_num
        · exact absurd (iff_of_false g1 g2) hc
      have h9 : growth r (2 * m + 1) (F x) * growth r (2 * m + 1) (F y) = r ^ (2 * m) := by
        have g1 : min (F x) (2 * m + 1 - F x) = m := by
          by_cases h : m < F x <;> by_cases h' : m < F y <;> simp only [h, h', iff_true, iff_false,
            not_true_eq_false, not_false_eq_true] at hc <;> omega
        have g2 : min (F y) (2 * m + 1 - F y) = m := by
          by_cases h : m < F x <;> by_cases h' : m < F y <;> simp only [h, h', iff_true, iff_false,
            not_true_eq_false, not_false_eq_true] at hc <;> omega
        rw [growth, growth, g1, g2, ← pow_add, two_mul]
      rw [h8, ← h9]
      exact le_of_eq (by ring)
  have h5 : 2 * (∑ x, ∑ y, (if x = y then 0 else -H x y) * ((growth r (2 * m + 1) (F x) * φ x) *
      (growth r (2 * m + 1) (F y) * φ y))) / r ^ (2 * m) =
        (4 * (∑ x, ∑ y, (if x = y then 0 else -H x y) * ((growth r (2 * m + 1) (F x) * φ x) *
          (growth r (2 * m + 1) (F y) * φ y))) / r ^ (2 * m)) / 2 := by ring
  rw [h5]
  linarith

end TwoLevel

end LGT
