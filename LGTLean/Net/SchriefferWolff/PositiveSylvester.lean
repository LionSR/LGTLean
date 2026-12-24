/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ResolventBimodule
import LGTLean.Net.SchriefferWolff.Sylvester
import LGTLean.Net.WeakLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# The equation `A S + S A = A Y` for a positive operator

Let `A ≥ 0` be a bounded operator on a Hilbert space and `Y`, `Y'` bounded operators with
`A Y = Y' A`. Then `A S + S A = A Y` has a bounded solution with

`4 ‖S‖² ≤ ‖Y‖ ‖Y'‖`

(`ManyBody.exists_mul_add_mul_eq_of_nonneg`), although `A` need not be invertible, and the solution
is unique if `A` is injective (`ManyBody.mul_eq_zero_of_anticommute`). In an eigenbasis of `A` with
the eigenvalues `α_j`, the solution is `S_jk = α_j Y_jk / (α_j + α_k)`. The factor
`α_j / (α_j + α_k)` is not a Schur multiplier with a bound independent of the spectrum of `A`, and
no bound in terms of `‖Y‖` alone holds; the geometric mean of `Y_jk` and
`Y'_jk = α_j Y_jk / α_k` has the factor `√(α_j α_k) / (α_j + α_k)`, whose norm as a Schur multiplier
is at most `1 / 2`.

The last statement is, for an invertible `A = a²`, the arithmetic–geometric mean inequality
`2 ‖S‖ ≤ ‖a S a⁻¹ + a⁻¹ S a‖` (`ManyBody.two_mul_norm_le_of_conj`). The proof here is by the
numerical range: if `P = a S a⁻¹` and `Q = a⁻¹ S a`, then `P Q* = a S S* a⁻¹` has `‖S‖²` in its
spectrum, while `2 (P Q* + Q P*) ≤ (P + Q) (P + Q)* ≤ ‖P + Q‖²`.

The file states no gauge theory and belongs in QICLean.

*Source.* G. Corach, H. Porta and L. Recht, *An operator inequality*, Linear Algebra Appl. 142
(1990) 153–158, for the inequality; R. Bhatia and C. Davis, *More matrix forms of the
arithmetic–geometric mean inequality*, SIAM J. Matrix Anal. Appl. 14 (1993) 132–136. The statement
for `A Y = Y' A` with a non-invertible `A` is not taken from a source.

## Main results

* `ManyBody.two_mul_norm_le_of_conj` — the arithmetic–geometric mean inequality.
* `ManyBody.norm_sq_le_of_conj` — `‖Z‖² ≤ ‖a Z a⁻¹‖ ‖a⁻¹ Z a‖`.
* `ManyBody.exists_mul_add_mul_eq_of_nonneg` — the solution of the equation.
* `ManyBody.exists_anticommutatorInverse` — for an injective `A`, the solution as a bounded linear
  map of the bimodule of `A`.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace ManyBody

section CStar

variable {𝓑 : Type*} [CStarAlgebra 𝓑]

private theorem star_unit_inv {a : 𝓑ˣ} (ha : IsSelfAdjoint (a : 𝓑)) :
    star (↑a⁻¹ : 𝓑) = ↑a⁻¹ := by
  have h1 : star a = a := Units.ext ha
  rw [← Units.coe_star, star_inv, h1]

private theorem isUnit_conj_iff (a : 𝓑ˣ) (x : 𝓑) : IsUnit (a * x * ↑a⁻¹) ↔ IsUnit x := by
  rw [Units.isUnit_mul_units, Units.isUnit_units_mul]

/-- `‖Z‖² ≤ ‖a Z a⁻¹‖ ‖a⁻¹ Z a‖` for a self-adjoint invertible `a`. -/
theorem norm_sq_le_of_conj {a : 𝓑ˣ} (ha : IsSelfAdjoint (a : 𝓑)) (Z : 𝓑) :
    ‖Z‖ ^ 2 ≤ ‖(a : 𝓑) * Z * ↑a⁻¹‖ * ‖(↑a⁻¹ : 𝓑) * Z * a‖ := by
  have hai := star_unit_inv ha
  have h3 : star Z * Z = a * (star (a * Z * ↑a⁻¹) * (↑a⁻¹ * Z * a)) * ↑a⁻¹ := by
    rw [star_mul, star_mul, hai, show star (a : 𝓑) = a from ha]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have h4 : spectralRadius ℂ (star Z * Z) =
      spectralRadius ℂ (star (a * Z * ↑a⁻¹) * (↑a⁻¹ * Z * a)) := by
    rw [spectralRadius, spectralRadius, h3, quasispectrum_eq_spectrum_union_zero,
      quasispectrum_eq_spectrum_union_zero, spectrum.units_conjugate]
  have h5 : ‖star Z * Z‖ₑ ≤ ‖star (a * Z * ↑a⁻¹) * (↑a⁻¹ * Z * a)‖ₑ := by
    have h6 : spectralRadius ℂ (star Z * Z) = ‖star Z * Z‖ₑ :=
      IsSelfAdjoint.spectralRadius_eq_nnNorm (.star_mul_self Z)
    rw [← h6, h4]
    exact spectralRadius_le_eNorm ℂ _
  rw [sq, ← CStarRing.norm_star_mul_self, ← norm_star ((a : 𝓑) * Z * ↑a⁻¹)]
  exact (eNorm_le_iff_norm_le.mp h5).trans (norm_mul_le _ _)

variable [PartialOrder 𝓑] [StarOrderedRing 𝓑]

/-- An element with real part at least `ε > 0` is invertible. -/
theorem isUnit_of_algebraMap_le_add_star {C : 𝓑} {ε : ℝ} (hε : 0 < ε)
    (h : algebraMap ℝ 𝓑 ε ≤ C + star C) : IsUnit C := by
  set t : ℝ := ε / (‖C‖ ^ 2 + 1) with ht
  have ht0 : 0 < t := by positivity
  set r : ℝ := 1 - t * ε + t ^ 2 * ‖C‖ ^ 2 with hr
  have hr1 : r < 1 := by
    have h1 : t * (‖C‖ ^ 2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have h2 : star (1 - t • C) * (1 - t • C) ≤ algebraMap ℝ 𝓑 (max r 0) := by
    have h3 : star (1 - t • C) * (1 - t • C) = 1 - t • (C + star C) + t ^ 2 • (star C * C) := by
      rw [star_sub, star_one, star_smul, star_trivial t, sub_mul, mul_sub, mul_sub,
        smul_mul_smul_comm, one_mul, mul_one, one_mul, smul_add, sq]
      abel
    have h4 : star C * C ≤ algebraMap ℝ 𝓑 (‖C‖ ^ 2) := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      exact IsSelfAdjoint.le_algebraMap_norm_self _ (.star_mul_self C)
    calc star (1 - t • C) * (1 - t • C)
        ≤ 1 - t • algebraMap ℝ 𝓑 ε + t ^ 2 • algebraMap ℝ 𝓑 (‖C‖ ^ 2) := by
          rw [h3]
          gcongr
      _ = algebraMap ℝ 𝓑 r := by
          rw [hr, map_add, map_sub, map_one, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
      _ ≤ _ := algebraMap_mono 𝓑 (le_max_left _ _)
  have h5 : ‖1 - t • C‖ < 1 := by
    have h6 := (CStarAlgebra.norm_le_iff_le_algebraMap _ (le_max_right r 0)
      (star_mul_self_nonneg _)).mpr h2
    rw [CStarRing.norm_star_mul_self] at h6
    have h7 : max r 0 < 1 := max_lt hr1 one_pos
    nlinarith [norm_nonneg (1 - t • C)]
  have h6 := isUnit_one_sub_of_norm_lt_one h5
  rw [sub_sub_cancel] at h6
  exact (isUnit_smul_iff (Units.mk0 t ht0.ne') C).mp h6

/-- **The arithmetic–geometric mean inequality for operators** (Corach, Porta and Recht):
`2 ‖S‖ ≤ ‖a S a⁻¹ + a⁻¹ S a‖` for a self-adjoint invertible `a`. -/
theorem two_mul_norm_le_of_conj {a : 𝓑ˣ} (ha : IsSelfAdjoint (a : 𝓑)) (S : 𝓑) :
    2 * ‖S‖ ≤ ‖(a : 𝓑) * S * ↑a⁻¹ + ↑a⁻¹ * S * a‖ := by
  nontriviality 𝓑
  have hai := star_unit_inv ha
  set P : 𝓑 := a * S * ↑a⁻¹ with hP
  set Q : 𝓑 := ↑a⁻¹ * S * a with hQ
  have hB : P * star Q = a * (S * star S) * ↑a⁻¹ := by
    rw [hP, hQ, star_mul, star_mul, hai, show star (a : 𝓑) = a from ha]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  by_contra! hlt
  have hpos : 0 < 4 * ‖S‖ ^ 2 - ‖P + Q‖ ^ 2 := by nlinarith [norm_nonneg (P + Q), norm_nonneg S]
  have h1 : (2 : ℝ) • (P * star Q + star (P * star Q)) ≤ algebraMap ℝ 𝓑 (‖P + Q‖ ^ 2) := by
    have h2 : (P + Q) * star (P + Q) =
        (2 : ℝ) • (P * star Q + star (P * star Q)) + (P - Q) * star (P - Q) := by
      rw [star_mul P, star_star, star_add, star_sub, two_smul]
      noncomm_ring
    have h3 : (P + Q) * star (P + Q) ≤ algebraMap ℝ 𝓑 (‖P + Q‖ ^ 2) := by
      rw [sq, ← CStarRing.norm_self_mul_star]
      exact IsSelfAdjoint.le_algebraMap_norm_self _ (.mul_star_self (P + Q))
    refine le_trans ?_ h3
    rw [h2]
    exact le_add_of_nonneg_right (mul_star_self_nonneg _)
  have h2 : ‖S‖ ^ 2 ∈ spectrum ℝ (S * star S) := by
    rw [sq, ← CStarRing.norm_self_mul_star]
    exact CStarAlgebra.norm_mem_spectrum_of_nonneg _ (mul_star_self_nonneg S)
  refine h2 ((isUnit_conj_iff a _).mp ?_)
  have h3 : (a : 𝓑) * (algebraMap ℝ 𝓑 (‖S‖ ^ 2) - S * star S) * ↑a⁻¹ =
      algebraMap ℝ 𝓑 (‖S‖ ^ 2) - P * star Q := by
    rw [hB, mul_sub, sub_mul, ← Algebra.commutes, mul_assoc _ (a : 𝓑), a.mul_inv, mul_one]
  rw [h3]
  refine isUnit_of_algebraMap_le_add_star (ε := (4 * ‖S‖ ^ 2 - ‖P + Q‖ ^ 2) / 2) (by positivity) ?_
  have h4 : algebraMap ℝ 𝓑 (‖S‖ ^ 2) - P * star Q + star (algebraMap ℝ 𝓑 (‖S‖ ^ 2) - P * star Q) =
      algebraMap ℝ 𝓑 (2 * ‖S‖ ^ 2) -
        (2⁻¹ : ℝ) • (2 : ℝ) • (P * star Q + star (P * star Q)) := by
    rw [star_sub, ← algebraMap_star_comm, star_trivial (‖S‖ ^ 2), inv_smul_smul₀ two_ne_zero,
      two_mul, map_add]
    abel
  rw [h4, show (4 * ‖S‖ ^ 2 - ‖P + Q‖ ^ 2) / 2 = 2 * ‖S‖ ^ 2 - 2⁻¹ * ‖P + Q‖ ^ 2 by ring, map_sub,
    map_mul (algebraMap ℝ 𝓑) 2⁻¹, ← Algebra.smul_def]
  gcongr

/-- **The bound for the solution of `A S + S A = A Y = Y' A`** with an invertible `A ≥ 0`:
`2 ‖S‖ ≤ (‖Y‖ ‖Y'‖)^{1/2}`. -/
theorem four_mul_norm_sq_le {A S Y Y' : 𝓑} (hA : 0 ≤ A) (hu : IsUnit A) (hY : A * Y = Y' * A)
    (hS : A * S + S * A = A * Y) : 4 * ‖S‖ ^ 2 ≤ ‖Y'‖ * ‖Y‖ := by
  obtain ⟨a, ha⟩ := (CFC.isUnit_sqrt_iff A).mpr hu
  have hsa : IsSelfAdjoint (a : 𝓑) := ha ▸ (CFC.sqrt_nonneg A).isSelfAdjoint
  have haa : (a : 𝓑) * a = A := by rw [ha]; exact CFC.sqrt_mul_sqrt_self A
  set Z : 𝓑 := a * S * ↑a⁻¹ + ↑a⁻¹ * S * a with hZ
  have h1 : (a : 𝓑) * Z * a = A * Y := by
    rw [← hS, hZ, ← haa]
    simp only [mul_add, add_mul, mul_assoc, Units.inv_mul, mul_one, Units.mul_inv_cancel_left]
  have h2 : (↑a⁻¹ : 𝓑) * Z * a = Y := by
    have h3 : (a : 𝓑) * (a * (↑a⁻¹ * Z * a)) = a * (a * Y) := by
      rw [mul_assoc (↑a⁻¹ : 𝓑), a.mul_inv_cancel_left, ← mul_assoc, h1, ← haa, mul_assoc]
    exact (a.mul_right_inj.mp (a.mul_right_inj.mp h3))
  have h3 : (a : 𝓑) * Z * ↑a⁻¹ = Y' := by
    have h4 : a * Z * ↑a⁻¹ * a * a = Y' * a * a := by
      rw [a.inv_mul_cancel_right, h1, hY, ← haa, mul_assoc]
    exact (a.mul_left_inj.mp (a.mul_left_inj.mp h4))
  have h4 := two_mul_norm_le_of_conj hsa S
  have h5 := norm_sq_le_of_conj hsa Z
  rw [h2, h3] at h5
  nlinarith [norm_nonneg S, norm_nonneg Z]

/-- An element that anticommutes with a positive element `A` is annihilated by it. -/
theorem mul_eq_zero_of_anticommute {A S : 𝓑} (hA : 0 ≤ A) (h : A * S + S * A = 0) :
    A * S = 0 := by
  have h1 : A * S = -(S * A) := eq_neg_of_add_eq_zero_left h
  have h2 : Commute (A * A) S := by
    rw [Commute, SemiconjBy, mul_assoc, h1, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
  have h3 : Commute A S := by
    have h4 : Commute (CFC.sqrt (A * A)) S := h2.cfcₙ_nnreal _
    rwa [CFC.sqrt_mul_self A] at h4
  rw [← h3.eq, ← two_mul] at h
  have h5 := congrArg (fun x : 𝓑 ↦ (2⁻¹ : ℂ) • x) h
  simpa only [smul_zero, two_mul, ← two_smul ℂ, inv_smul_smul₀ (two_ne_zero (α := ℂ))] using h5

/-- `A S + S A = M` has a solution for a positive invertible `A`. -/
theorem exists_mul_add_mul_eq {A : 𝓑} (hA : 0 ≤ A) (hu : IsUnit A) (M : 𝓑) :
    ∃ S, A * S + S * A = M := by
  have hd : Disjoint (spectrum ℂ A) (spectrum ℂ (-A)) := by
    refine Set.disjoint_left.mpr fun z h1 h2 ↦ ?_
    rw [← spectrum.neg_eq, Set.mem_neg] at h2
    have h3 : z = 0 := le_antisymm (neg_nonneg.mp (spectrum_nonneg_of_nonneg hA h2))
      (spectrum_nonneg_of_nonneg hA h1)
    exact (spectrum.zero_notMem_iff ℂ).mpr hu (h3 ▸ h1)
  obtain ⟨F, h1, -⟩ := exists_sylvester_inverse hd
  exact ⟨F M, by simpa only [mul_neg, sub_neg_eq_add] using h1 M⟩

end CStar

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- `‖A x‖ ≤ ‖(A + ε) x‖` for `A ≥ 0` and `ε ≥ 0`. -/
private theorem norm_apply_le_add {A : E →L[ℂ] E} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    ‖A x‖ ≤ ‖A x + (ε : ℂ) • x‖ := by
  have h1 : 0 ≤ RCLike.re ⟪A x, x⟫_ℂ :=
    ((ContinuousLinearMap.nonneg_iff_isPositive).mp hA).2 x
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right,
    show RCLike.re ((ε : ℂ) * ⟪A x, x⟫_ℂ) = ε * RCLike.re ⟪A x, x⟫_ℂ from Complex.re_ofReal_mul _ _]
  nlinarith [mul_nonneg hε h1, sq_nonneg ‖(ε : ℂ) • x‖]

/-- **The equation `A S + S A = A Y`** for a positive operator `A` that need not be invertible, with
`A Y = Y' A`: there is a bounded solution with `4 ‖S‖² ≤ ‖Y'‖ ‖Y‖`. -/
theorem exists_mul_add_mul_eq_of_nonneg {A Y Y' : E →L[ℂ] E} (hA : 0 ≤ A) (hY : A * Y = Y' * A) :
    ∃ S, A * S + S * A = A * Y ∧ 4 * ‖S‖ ^ 2 ≤ ‖Y'‖ * ‖Y‖ := by
  have key : ∀ n : ℕ, ∃ S : E →L[ℂ] E, 4 * ‖S‖ ^ 2 ≤ ‖Y'‖ * ‖Y‖ ∧
      A * S + S * A + (2 * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) • S = A * Y := fun n ↦ by
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set B : E →L[ℂ] E := A + (ε : ℂ) • 1 with hB
    have hε1 : algebraMap ℝ (E →L[ℂ] E) ε = (ε : ℂ) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    have hB0 : 0 ≤ B := by
      rw [hB, ← hε1]
      exact add_nonneg hA (algebraMap_nonneg _ hε0.le)
    have hBu : IsUnit B := by
      refine isUnit_of_algebraMap_le_add_star hε0 ?_
      have h1 : star B = B := hB0.isSelfAdjoint
      rw [h1, hB, hε1]
      have h2 : (0 : E →L[ℂ] E) ≤ (ε : ℂ) • 1 := hε1 ▸ algebraMap_nonneg _ hε0.le
      calc (ε : ℂ) • (1 : E →L[ℂ] E) = 0 + (0 + (ε : ℂ) • 1) := by rw [zero_add, zero_add]
        _ ≤ _ := add_le_add (add_nonneg hA h2) (add_le_add hA le_rfl)
    obtain ⟨u, hu⟩ := hBu
    have hcomm : (↑u⁻¹ : E →L[ℂ] E) * A = A * ↑u⁻¹ := by
      have h1 : Commute (u : E →L[ℂ] E) A := by
        rw [hu, hB]
        exact (Commute.refl A).add_left ((Commute.one_left A).smul_left _)
      exact h1.units_inv_left.eq
    have hn : ‖A * (↑u⁻¹ : E →L[ℂ] E)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have h1 := norm_apply_le_add hA hε0.le ((↑u⁻¹ : E →L[ℂ] E) x)
      have h2 : A ((↑u⁻¹ : E →L[ℂ] E) x) + (ε : ℂ) • (↑u⁻¹ : E →L[ℂ] E) x = x := by
        have h3 := congrArg (fun C : E →L[ℂ] E ↦ C x) u.mul_inv
        rw [hu] at h3
        exact h3
      rw [h2] at h1
      rwa [one_mul]
    obtain ⟨S, hS⟩ := exists_mul_add_mul_eq hB0 ⟨u, hu⟩ (A * Y)
    have h1 : B * (↑u⁻¹ * (A * Y)) = A * Y := by rw [← hu, u.mul_inv_cancel_left]
    have h2 : A * Y * ↑u⁻¹ * B = A * Y := by rw [← hu, u.inv_mul_cancel_right]
    refine ⟨S, (four_mul_norm_sq_le hB0 ⟨u, hu⟩ (h1.trans h2.symm) (hS.trans h1.symm)).trans ?_, ?_⟩
    · refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
      · rw [hY, mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
      · rw [← mul_assoc, hcomm]
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
    · rw [← hS, hB, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, two_mul,
        add_smul]
      abel
  choose S hn hS using key
  have hC : ∀ n, ‖S n‖ ≤ √(‖Y'‖ * ‖Y‖) / 2 := fun n ↦ by
    rw [le_div_iff₀ two_pos]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hn n]
  obtain ⟨S₀, h0, hlim⟩ := exists_weakLimit (hyperfilter ℕ) hC
  refine ⟨S₀, ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_, ?_⟩
  · have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
      ((ContinuousLinearMap.nonneg_iff_isPositive).mp hA).1
    have h1 : ∀ n, ⟪S n x, A y⟫_ℂ + ⟪S n (A x), y⟫_ℂ +
        (2 * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * ⟪S n x, y⟫_ℂ = ⟪(A * Y) x, y⟫_ℂ := fun n ↦ by
      rw [← hS n]
      change _ = ⟪A (S n x) + S n (A x) + (2 * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) • S n x, y⟫_ℂ
      rw [inner_add_left, inner_add_left, inner_smul_left, hAs, map_mul, Complex.conj_ofReal,
        Complex.conj_ofNat]
    have h2 : Tendsto (fun n : ℕ ↦ (2 * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))) (hyperfilter ℕ) (𝓝 0) := by
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h4 := (h3.const_mul (2 : ℂ)).mono_left Nat.hyperfilter_le_atTop
      simpa using! h4
    have h3 := ((hlim x (A y)).add (hlim (A x) y)).add (h2.mul (hlim x y))
    simp only [h1, zero_mul, add_zero] at h3
    have h4 := tendsto_nhds_unique tendsto_const_nhds h3
    change ⟪A (S₀ x) + S₀ (A x), y⟫_ℂ = _
    rw [inner_add_left, hAs, h4]
  · have h1 : (2 * ‖S₀‖) ^ 2 ≤ √(‖Y'‖ * ‖Y‖) ^ 2 := by
      gcongr
      linarith
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith

/-- The solution of `A S + S A = M` is unique for an injective `A ≥ 0`. -/
theorem eq_of_mul_add_mul_eq {A S S' : E →L[ℂ] E} (hA : 0 ≤ A) (hi : Function.Injective A)
    (h : A * S + S * A = A * S' + S' * A) : S = S' := by
  have h1 : A * (S - S') + (S - S') * A = 0 := by
    rw [mul_sub, sub_mul, sub_add_sub_comm, h, sub_self]
  have h2 := mul_eq_zero_of_anticommute hA h1
  refine ContinuousLinearMap.ext fun x ↦ sub_eq_zero.mp (hi ?_)
  rw [map_zero]
  exact congrArg (fun B : E →L[ℂ] E ↦ B x) h2

/-- **The inverse of `S ↦ D S + S D`** for `D = A⁻¹`, `A ≥ 0` injective, on the operators bounded
relative to `D`: a bounded linear map `X ↦ S` of the bimodule of `A` to the bounded operators with
`A S + S A = A Y` for the pair `(Y, Y')` of `X`, `2 ‖S‖ ≤ ‖X‖`, and self-adjoint values on the
symmetric elements. -/
theorem exists_anticommutatorInverse {A : E →L[ℂ] E} (hA : 0 ≤ A) (hi : Function.Injective A) :
    ∃ L₀ : relativeBimodule A →L[ℂ] (E →L[ℂ] E),
      (∀ X, A * L₀ X + L₀ X * A = A * X.val.1) ∧ (∀ X, ‖L₀ X‖ ≤ 1 / 2 * ‖X‖) ∧
      ∀ X ∈ symmetricRelative A, star (L₀ X) = L₀ X := by
  have hex : ∀ X : relativeBimodule A, ∃ S, A * S + S * A = A * X.val.1 ∧
      ‖S‖ ≤ 1 / 2 * ‖X‖ := fun X ↦ by
    obtain ⟨S, h1, h2⟩ := exists_mul_add_mul_eq_of_nonneg hA X.property
    refine ⟨S, h1, ?_⟩
    have h5 : ‖X.val.2‖ * ‖X.val.1‖ ≤ ‖X‖ * ‖X‖ :=
      mul_le_mul (norm_snd_le X.val) (norm_fst_le X.val) (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg S, norm_nonneg X]
  choose L hL hLn using hex
  refine ⟨LinearMap.mkContinuous
    { toFun := L
      map_add' := fun X Y ↦ eq_of_mul_add_mul_eq hA hi ?_
      map_smul' := fun a X ↦ eq_of_mul_add_mul_eq hA hi ?_ } (1 / 2) hLn, hL, hLn, fun X hX ↦ ?_⟩
  · rw [hL, mul_add, add_mul, add_add_add_comm, hL, hL, ← mul_add]
    rfl
  · rw [hL, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, hL, ← mul_smul_comm]
    rfl
  · change star (L X) = L X
    refine eq_of_mul_add_mul_eq hA hi ?_
    have h1 := congrArg star (hL X)
    rw [star_add, star_mul, star_mul, star_mul, hA.isSelfAdjoint.star_eq,
      show star X.val.1 = X.val.2 from hX, ← show A * X.val.1 = X.val.2 * A from X.property] at h1
    rw [add_comm, h1, hL]

end Hilbert

end ManyBody
