/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoLevelResonance

/-!
# Sites that keep their weight for all times

* `LGT.TwoLevel.survival_ge`: if a site has the weight `x²` in a normalized eigenvector of a real
  symmetric matrix `H`, then `|⟨S, e^{-itH} S⟩| ≥ 2 x² - 1` for all times `t`.
* `LGT.TwoLevel.lowest_survival_ge`, `LGT.TwoLevel.next_survival_ge`: this for a site that has the
  lowest diagonal element, or the lowest but one, up to a form-bounded perturbation.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ} (hH : H.IsSymm)
include hH

/-- **A site close to an eigenvector stays for all times.** -/
theorem survival_ge {E : ℝ} {φ : X → ℝ} (hφ0 : φ ⬝ᵥ φ = 1) (hφE : H *ᵥ φ = E • φ) (S : X)
    (T : ℝ) : 2 * φ S ^ 2 - 1 ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  set x := φ S with hx
  set A : Matrix X X ℂ := H.map Complex.ofReal with hA
  set U := NormedSpace.exp ((-T) • (Complex.I • A)) with hU
  have hUeq : NormedSpace.exp ((T : ℂ) • (-Complex.I • A)) = U := by
    rw [hU]
    congr 1
    rw [Complex.coe_smul, neg_smul, smul_neg, neg_smul]
  rw [hUeq]
  let c' : (X → ℝ) → X → ℂ := fun y z ↦ (y z : ℂ)
  have hAh : A.IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [hA, map_apply, map_apply, hH.apply, Complex.star_def, Complex.conj_ofReal]
  have hUt : Uᵀ = U := by
    rw [hU, ← Matrix.exp_transpose, transpose_smul, transpose_smul, hA, ← transpose_map, hH.eq]
  have hUu : U ∈ unitary (Matrix X X ℂ) :=
    PeriodicAverage.exp_smul_I_smul_mem_unitary hAh (-T)
  obtain ⟨e₀, he₀, hU0⟩ : ∃ e₀ : ℂ, ‖e₀‖ = 1 ∧ U *ᵥ c' φ = e₀ • c' φ := by
    refine ⟨Complex.exp (-(T * E : ℝ) * Complex.I), ?_,
      ManyBody.exp_mulVec_of_eigenvector hAh ?_ T⟩
    · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    · funext z
      have h1 := congrFun hφE z
      simp only [c', hA, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      exact_mod_cast h1
  have hdot : ∀ y z, c' y ⬝ᵥ c' z = ((y ⬝ᵥ z : ℝ) : ℂ) := fun y z ↦ by
    simp only [c', dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  set ρ : X → ℝ := Pi.single S 1 - x • φ with hρ
  have ho : φ ⬝ᵥ ρ = 0 := by
    simp only [hρ, dotProduct_sub, dotProduct_single, dotProduct_smul, hφ0, smul_eq_mul]
    ring
  have hn : ρ ⬝ᵥ ρ = 1 - x ^ 2 := by
    nth_rw 1 [hρ]
    rw [sub_dotProduct, smul_dotProduct, ho, single_dotProduct, hρ]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  have hsplit : c' (Pi.single S 1) = (x : ℂ) • c' φ + c' ρ := by
    funext z
    simp only [c', hρ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have horthU : c' φ ⬝ᵥ U *ᵥ c' ρ = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUt, hU0, smul_dotProduct, hdot, ho,
      Complex.ofReal_zero, smul_zero]
  have hentry : U S S = c' (Pi.single S 1) ⬝ᵥ U *ᵥ c' (Pi.single S 1) := by
    have h1 : c' (Pi.single S 1) = Pi.single S 1 := funext fun y ↦ by
      by_cases h : y = S
      · subst h; simp [c']
      · simp [c', h]
    rw [h1, mulVec_single_one, single_dotProduct, one_mul]
    rfl
  have hamp : U S S = e₀ * ((x ^ 2 : ℝ) : ℂ) + c' ρ ⬝ᵥ U *ᵥ c' ρ := by
    have h1 : c' (Pi.single S 1) ⬝ᵥ c' φ = x := by
      rw [hdot, single_dotProduct, one_mul]
    have h2 : c' (Pi.single S 1) ⬝ᵥ U *ᵥ c' ρ = c' ρ ⬝ᵥ U *ᵥ c' ρ := by
      rw [hsplit, add_dotProduct, smul_dotProduct, horthU, smul_zero, zero_add]
    rw [hentry]
    nth_rw 2 [hsplit]
    rw [mulVec_add, mulVec_smul, hU0, dotProduct_add, h2, dotProduct_smul, dotProduct_smul, h1]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hrest : ‖c' ρ ⬝ᵥ U *ᵥ c' ρ‖ ≤ 1 - x ^ 2 := by
    have h1 : star (c' ρ) = c' ρ := funext fun z ↦ Complex.conj_ofReal _
    have h2 := ManyBody.norm_star_dotProduct_le (c' ρ) (U *ᵥ c' ρ)
    rw [h1, ManyBody.norm_toLp_mulVec_of_mem_unitary hUu, ← sq] at h2
    refine h2.trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq, ← hn, dotProduct]
    refine sum_congr rfl fun z _ ↦ ?_
    change ‖(ρ z : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have hlow : x ^ 2 ≤ ‖U S S‖ + ‖c' ρ ⬝ᵥ U *ᵥ c' ρ‖ := by
    calc x ^ 2 = ‖e₀ * ((x ^ 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, he₀, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x)]
      _ = ‖U S S - c' ρ ⬝ᵥ U *ᵥ c' ρ‖ := by rw [hamp, add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  linarith

omit hH in
theorem form_single (x : X) : Pi.single x (1 : ℝ) ⬝ᵥ H *ᵥ Pi.single x 1 = H x x := by
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

omit hH in
/-- The weight outside one site. -/
theorem one_site_le {W : X → ℝ} {κ Δ : ℝ} {S : X}
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hWS : W S = H S S)
    (hW : ∀ x, x ≠ S → H S S + Δ ≤ W x) {φ : X → ℝ} (hφ : φ ⬝ᵥ φ = 1) :
    H S S + Δ * (1 - φ S ^ 2) - κ ≤ φ ⬝ᵥ H *ᵥ φ := by
  refine le_trans ?_ (hform φ)
  have h1 : ∑ x, φ x ^ 2 = 1 := by
    rw [← hφ]
    exact sum_congr rfl fun x _ ↦ sq _
  rw [← add_sum_erase _ _ (mem_univ S)] at h1
  rw [← add_sum_erase _ _ (mem_univ S), hφ, hWS, mul_one]
  have h2 : (H S S + Δ) * ∑ x ∈ univ.erase S, φ x ^ 2 ≤ ∑ x ∈ univ.erase S, W x * φ x ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_right (hW x (ne_of_mem_erase hx)) (sq_nonneg _)
  rw [show ∑ x ∈ univ.erase S, φ x ^ 2 = 1 - φ S ^ 2 by linarith] at h2
  linarith

/-- **The site with the lowest diagonal element** stays for all times: if the form of `H` is at
least the diagonal form of `W` minus `κ`, and `W` exceeds `H_SS = W_S` by `Δ` elsewhere, then
`|⟨S, e^{-itH} S⟩| ≥ 1 - 2 κ / Δ`. -/
theorem lowest_survival_ge (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {W : X → ℝ} {κ Δ : ℝ} (hΔ : 0 < Δ)
    {S : X} (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y)
    (hWS : W S = H S S) (hW : ∀ x, x ≠ S → H S S + Δ ≤ W x) (T : ℝ) : 1 - 2 * (κ / Δ) ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  have : Nonempty X := ⟨S⟩
  obtain ⟨E, φ, hφ, -⟩ := exists_isGroundState hH hneg
  have h1 := one_site_le hform hWS hW hφ.normalized
  have h2 := hφ.le (Pi.single S 1)
  rw [form_single, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h2
  rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one] at h1
  have h3 : 1 - φ S ^ 2 ≤ κ / Δ := by
    rw [le_div_iff₀ hΔ]
    linarith
  linarith [survival_ge hH hφ.normalized hφ.eigen S T]

/-- **The site with the lowest diagonal element but one** stays for all times: if `H_BB` is lower
than `H_SS` by `δ` and all others are higher than `H_SS` by `g`, up to the form bound `κ`, then
`|⟨S, e^{-itH} S⟩| ≥ 1 - 2 (κ / δ + 2 κ / g)`. -/
theorem next_survival_ge (hneg : ∀ x y, x ≠ y → H x y ≤ 0) {W : X → ℝ} {κ δ g : ℝ} (hκ : 0 ≤ κ)
    (hδ : 0 < δ) (hg : 0 < g) {S B : X} (hSB : S ≠ B)
    (hform : ∀ y : X → ℝ, ∑ x, W x * y x ^ 2 - κ * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hWS : W S = H S S)
    (hWB : W B = H B B) (hBS : H S S = H B B + δ) (h0 : H S B = 0)
    (hW : ∀ x, x ≠ S → x ≠ B → H S S + g ≤ W x) (T : ℝ) : 1 - 2 * (κ / δ + 2 * κ / g) ≤
      ‖NormedSpace.exp ((T : ℂ) • (-Complex.I • H.map Complex.ofReal)) S S‖ := by
  have : Nonempty X := ⟨S⟩
  rcases le_or_gt 1 (κ / δ) with hκδ | hκδ
  · have h1 : 0 ≤ 2 * κ / g := by positivity
    exact le_trans (by linarith) (norm_nonneg _)
  obtain ⟨E, φ, hφ, -⟩ := exists_isGroundState hH hneg
  -- the ground state is close to `B`
  have h1 := one_site_le (Δ := δ) hform hWB (fun x hx ↦ by
    by_cases hxS : x = S
    · rw [hxS, hWS, hBS]
    · linarith [hW x hxS hx]) hφ.normalized
  have h2 := hφ.le (Pi.single B 1)
  rw [form_single, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at h2
  rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one] at h1
  have h3 : 1 - φ B ^ 2 ≤ κ / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  -- a trial vector orthogonal to it
  set v : X → ℝ := φ B • Pi.single S 1 - φ S • Pi.single B 1 with hv
  have hφv : φ ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    simp only [smul_eq_mul]
    ring
  have hvv : v ⬝ᵥ v = φ B ^ 2 + φ S ^ 2 := by
    rw [hv, sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
    simp [hSB, hSB.symm]
    ring
  have hvv0 : 0 < v ⬝ᵥ v := by
    rw [hvv]
    have h4 : 0 < φ B ^ 2 := by linarith
    linarith [sq_nonneg (φ S)]
  have hvH : v ⬝ᵥ H *ᵥ v = φ B ^ 2 * H S S + φ S ^ 2 * H B B := by
    have h4 : H B S = 0 := by rw [hH.apply]; exact h0
    rw [hv, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one,
      sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct]
    simp [Matrix.col_apply, h0, h4]
    ring
  obtain ⟨E', φ', -, hφ1, horth, heig, hmin⟩ := exists_next_eigenvector hH hφ
    ⟨(√(v ⬝ᵥ v))⁻¹ • v, by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hvv0.le, inv_mul_cancel₀ hvv0.ne'], by
      rw [dotProduct_smul, hφv, smul_zero]⟩
  have hE' : E' ≤ H S S := by
    have h4 := hmin v hφv
    rw [hvH] at h4
    refine le_of_mul_le_mul_right (h4.trans ?_) hvv0
    rw [hvv]
    have h5 : φ S ^ 2 * H B B ≤ φ S ^ 2 * H S S :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  -- its weight at `B` is small
  have h4 : φ' B ^ 2 ≤ κ / δ := by
    refine le_trans ?_ h3
    have h5 : 0 ≤ (Pi.single B 1 - φ B • φ - φ' B • φ') ⬝ᵥ
        (Pi.single B 1 - φ B • φ - φ' B • φ') := sum_nonneg fun x _ ↦ mul_self_nonneg _
    have horth' : φ' ⬝ᵥ φ = 0 := by rw [dotProduct_comm]; exact horth
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hφ.normalized, hφ1, horth, horth', dotProduct_single, single_dotProduct, Pi.sub_apply,
      Pi.smul_apply, Pi.single_eq_same] at h5
    nlinarith
  have h5 := weight_le hSB hform hWS hWB (g := g) (fun x hx hx' ↦ by
    rw [max_eq_left (by linarith)]
    exact hW x hx hx') hφ1
  rw [heig, dotProduct_smul, hφ1, smul_eq_mul, mul_one, max_eq_left (by linarith)] at h5
  have h6 : 1 - φ' S ^ 2 - φ' B ^ 2 ≤ 2 * κ / g := by
    rw [le_div_iff₀ hg]
    have h7 : δ * φ' B ^ 2 ≤ κ := by
      rw [le_div_iff₀ hδ] at h4
      linarith
    nlinarith
  linarith [survival_ge hH hφ1 heig S T]

end TwoLevel

end LGT
