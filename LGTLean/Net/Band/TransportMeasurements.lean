/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportPropagation
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Transporting indistinguishability

A unitary which approximately maps one band into another pulls back a
local erasure estimate. This uses only the norm errors for vectors and
for the conjugated observables. For the spectral-flow setting compare
Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842, Section 4.
-/

open Matrix ManyBody SpectralFilter Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n]
  {U A B : Matrix n n ℂ} {W W' : Submodule ℂ (EuclideanSpace ℂ n)}
  {ε ε' η : ℝ} {x y : EuclideanSpace ℂ n}

theorem norm_toEuclideanLin_of_unitary (hU : U ∈ unitary (Matrix n n ℂ))
    (x : EuclideanSpace ℂ n) : ‖toEuclideanLin U x‖ = ‖x‖ := by
  have hn := CStarRing.norm_le_one_of_mem_unitary hU
  apply le_antisymm (norm_toEuclideanLin_le_of_contraction hn _)
  have he := norm_toEuclideanLin_le_of_contraction
    (U := star U) (by rwa [norm_star]) (toEuclideanLin U x)
  rw [← toEuclideanLin_mul_apply, Unitary.star_mul_self_of_mem hU] at he
  simpa using he

theorem inner_unitary_conjugate (hU : U ∈ unitary (Matrix n n ℂ))
    (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪toEuclideanLin U x, toEuclideanLin (U * A * star U) (toEuclideanLin U x)⟫_ℂ =
      ⟪x, toEuclideanLin A x⟫_ℂ := by
  rw [← toEuclideanLin_mul_apply, mul_assoc (U * A), Unitary.star_mul_self_of_mem hU,
    mul_one, toEuclideanLin_mul_apply]
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.star_eq_conjTranspose, ← toEuclideanLin_mul_apply,
    Unitary.star_mul_self_of_mem hU]
  simp

/-- A relative transfer error gives an absolute error for unit vectors.
It costs at most a factor two to renormalize. -/
theorem Transfers.exists_unit (h : Transfers U W W' ε) (hU : U ∈ unitary (Matrix n n ℂ))
    (he : ε < 1) (hx : x ∈ W) (hn : ‖x‖ = 1) :
    ∃ z ∈ W', ‖z‖ = 1 ∧ ‖toEuclideanLin U x - z‖ ≤ 2 * ε := by
  obtain ⟨y, hy, hym, hxy⟩ := h x hx
  have hu := (norm_toEuclideanLin_of_unitary hU x).trans hn
  rw [hn, mul_one] at hxy
  rw [hn] at hym
  have hd := norm_sub_norm_le (toEuclideanLin U x) y
  rw [hu] at hd
  have hp : 0 < ‖y‖ := by linarith
  let z := (‖y‖ : ℂ)⁻¹ • y
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, inv_mul_cancel₀ hp.ne']
  have hzy : (‖y‖ : ℂ) • z = y := smul_inv_smul₀ (by exact_mod_cast hp.ne') y
  have hdist : ‖y - z‖ = 1 - ‖y‖ := by
    rw [show y - z = ((‖y‖ : ℂ) - 1) • z by rw [sub_smul, hzy, one_smul],
      norm_smul, hz, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hym)]
    ring
  exact ⟨z, W'.smul_mem _ hy, hz,
    (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by linarith)⟩

private theorem abs_sub_mean_le
    (hA : ‖A‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |(⟪x, toEuclideanLin A x⟫_ℂ).re - (⟪y, toEuclideanLin A y⟫_ℂ).re| ≤ 2 * ‖x - y‖ := by
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [show ⟪x, toEuclideanLin A x⟫_ℂ - ⟪y, toEuclideanLin A y⟫_ℂ =
      ⟪x - y, toEuclideanLin A x⟫_ℂ + ⟪y, toEuclideanLin A (x - y)⟫_ℂ by
        rw [inner_sub_left, map_sub, inner_sub_right]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  rw [two_mul, hy, one_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _)
    ((norm_toEuclideanLin_le_of_contraction hA _).trans hx.le))
    (norm_toEuclideanLin_le_of_contraction hA _)

private theorem abs_sub_mean_op_le (hx : ‖x‖ = 1) (A B : Matrix n n ℂ) :
    |(⟪x, toEuclideanLin A x⟫_ℂ).re - (⟪x, toEuclideanLin B x⟫_ℂ).re| ≤ ‖A - B‖ := by
  rw [← Complex.sub_re, ← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
  apply (Complex.abs_re_le_norm _).trans
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hx, one_mul]
  exact (Entropy.norm_toEuclideanLin_le _ x).trans (by rw [hx, mul_one])

/-- Pull a bound on distinguishability back through a unitary with errors
`ε` in the band and `ε'` in the localization of observables. -/
theorem Transfers.distinguishability
    (h : Transfers U W W' ε) (hU : U ∈ unitary (Matrix n n ℂ)) (he : ε < 1)
    {S S' : StarSubalgebra ℂ (Matrix n n ℂ)}
    (hloc : ∀ A ∈ S, A.IsHermitian → ‖A‖ ≤ 1 →
      ∃ B ∈ S', B.IsHermitian ∧ ‖B‖ ≤ 1 ∧ ‖U * A * star U - B‖ ≤ ε')
    (hS : HasDistinguishabilityLE W' S' η) :
    HasDistinguishabilityLE W S (η + ε' + 4 * ε) := by
  intro A hAS hA hn x hx hx₁ y hy hy₁
  obtain ⟨B, hBS, hB, hBn, hop⟩ := hloc A hAS hA hn
  obtain ⟨u, hu, hu₁, hux⟩ := h.exists_unit hU he hx hx₁
  obtain ⟨z, hz, hz₁, hzy⟩ := h.exists_unit hU he hy hy₁
  have hxn := (norm_toEuclideanLin_of_unitary hU _).trans hx₁
  have hyn := (norm_toEuclideanLin_of_unitary hU _).trans hy₁
  have hx' := (abs_sub_mean_op_le hxn _ _).trans hop
  have hy' := (abs_sub_mean_op_le hyn _ _).trans hop
  rw [inner_unitary_conjugate hU] at hx' hy'
  have hu' := abs_sub_mean_le hBn hxn hu₁
  have hz' := abs_sub_mean_le hBn hyn hz₁
  linarith only [(abs_le.mp hx').2, (abs_le.mp hy').1, (abs_le.mp hu').2, (abs_le.mp hz').1,
    hS B hBS hB hBn u hu hu₁ z hz hz₁, hux, hzy]

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

/-- Distinguishability after a finite number of local transports. The weights
are at least one near the test and at most `ρ` beyond the buffer. -/
theorem distinguishability_le_of_transfers {N : ℕ}
    {W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Config σ))}
    {S : V → Finset V} {ω : V → ℝ} {J b ρ : ℝ} {X Y : Finset V}
    (hε : 0 ≤ ε) (hsmall : N * ε < 1) (hS : ∀ i, i ∈ S i) (hω : ∀ i, 0 ≤ ω i)
    (hX : ∀ i, ¬Disjoint (S i) X → 1 ≤ ω i)
    (hρ : 0 ≤ ρ) (hY : ∀ i ∉ Y, ω i ≤ ρ)
    (hJ : ∀ i, ∑ j ∈ near S i, b * ω j ≤ J * ω i)
    (hstep : ∀ j < N, ∃ D : V → Mat, (∀ i, (D i).IsHermitian) ∧
      (∀ i, D i ∈ supportedOperators σ (S i)) ∧ (∀ i, ‖D i‖ ≤ b) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (W j) (W (j + 1)) ε)
    (hvis : HasDistinguishabilityLE (W N) (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (W 0) (supportedOperators σ X)
      (η + 2 * Fintype.card V * (Real.exp (2 * J * N) * ρ) + 4 * (N * ε)) := by
  obtain ⟨U, hU, htr, hprop⟩ := exists_transfer_product hε hω hJ hstep
  refine htr.distinguishability hU hsmall ?_ hvis
  intro A hA hAh hAn
  let B := U * A * star U
  have hB : B.IsHermitian := by
    unfold B
    rw [Matrix.star_eq_conjTranspose, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hAh.eq, mul_assoc]
  have hBn : ‖B‖ ≤ 1 := by
    rw [show B = U * A * star U from rfl, CStarRing.norm_mul_mem_unitary _
      (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]
    exact hAn
  refine ⟨regionExpectation Y B, regionExpectation_mem_supportedOperators _ _,
    isHermitian_regionExpectation hB, (norm_regionExpectation_le _).trans hBn, ?_⟩
  have hinit := initial_commutantDist_le hω hX hA hAn
  exact norm_sub_regionExpectation_le_of_commutantDist hS (hprop A hinit)
    (by positivity) (fun i hi ↦ mul_le_mul_of_nonneg_left (hY i hi) (Real.exp_pos _).le)

end Sites

end LGT
