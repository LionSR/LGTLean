/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectivePair
import LGTLean.Reduction.FiniteTerm
import LGTLean.Reduction.FluxStageForm

/-!
# The effective terms in the presence of excitations

The bound of `LGTLean/Reduction/FluxStageForm.lean` contains the terms `P_X F_X P_X`, which act also
on states that have energy, but none inside `X`. This file compares them with the energies `Φ(z)` of
the configurations `z` without energy.

Let `X̄ ⊇ X` be a larger set for every `X`, and let `z(y)` be a configuration for every
configuration `y`, such that on the states considered (for example the gauge-invariant ones)

* `y` agrees with `z(y)` on `X` if `y` has no energy inside `X̄`,
* `F_X` has no elements between two different configurations without energy inside `X̄`.

Then `∑_X ⟨χ, P_X F_X P_X χ⟩` differs from `∑_y |χ(y)|² Φ(z(y))`, `Φ(z) = ∑_X ⟨z, F_X z⟩`, by at
most `2 A` times the energy of `χ`, if `∑_{X : I_b ⊆ X̄} ‖P_X F_X P_X‖ ≤ A J` for every energy `b`
(`LGT.PatternGap.abs_sum_inner_patternPart_sub_le`).

With the bound of the quadratic form this gives the energies on a closed subspace that the local
operators preserve (`LGT.PatternGap.exists_effective_energy`): there is a unitary operator `U` such
that
`⟨ψ, H ψ⟩ ≥ (1 - 100 a - 2 A) D + ∑_y |χ(y)|² Φ(z(y)) - ε ‖ψ‖²` for `χ = U ψ` of the energy `D`,
and `⟨ψ, H ψ⟩ ≤ Φ(z) + ε` for the image `ψ = U^* |z⟩` of a configuration without energy, with an
error `ε` of the fifth order for every site.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ f : Finset 𝔼 → ℝ} {c a δ A : ℝ}

/-- **The size of the effective terms between the states without energy.** -/
theorem exists_norm_patternPart_effectiveTerms_le (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0) (hT₀ : T ∅ = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 ≤ a) (hδ : 0 < δ) (ha : a ≤ δ / 400) (hc : 4 * δ ≤ c) :
    ∃ f : Finset 𝔼 → ℝ, (∀ X, 0 ≤ f X) ∧
      (∀ X, ‖patternPart h I X (effectiveTerms I hJ hh T X)‖ ≤ f X * J) ∧
      HasWeight (c - 4 * δ) f (6 * a + 2 * 10 ^ 9 * (a / δ) ^ 4 * a) := by
  obtain ⟨-, T', L, τ', k, ℓ, hs, -, hL, hℓ0, hLn, hℓw, -, -⟩ :=
    exists_effective_fourth h𝒞 hJ hh hT hTs hTP hT₀ hτw ha0 hδ ha hc
  refine ⟨fun X ↦ τ' X + ℓ X, fun X ↦ add_nonneg (hs.bounded.nonneg X) (hℓ0 X), fun X ↦ ?_,
    hs.weight.add hℓw⟩
  rw [eq_sub_of_add_eq (hL X).symm, add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_patternPart_le hJ.le (hs.bounded.column X)) (hLn X))

omit [Fintype 𝔼] [Fintype B] in
/-- An operator without elements between the configurations of the support of a state acts on it as
its diagonal. -/
theorem re_inner_eq_tsum_of_diagonal {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ψ : ConfigL2 𝔼 κ}
    (hO : ∀ x y, ψ x ≠ 0 → ψ y ≠ 0 → x ≠ y → O (ketL2 y) x = 0) :
    HasSum (fun y ↦ (O (ketL2 y) y).re * ‖ψ y‖ ^ 2) (⟪ψ, O ψ⟫_ℂ).re := by
  have h1 : ∀ x, ψ x ≠ 0 → O ψ x = ψ x * O (ketL2 x) x := fun x hx ↦ by
    refine (hasSum_apply_ketL2 O ψ x).unique ?_
    refine hasSum_single x fun y hyx ↦ ?_
    by_cases hy : ψ y = 0
    · rw [hy, zero_mul]
    · rw [hO x y hx hy (Ne.symm hyx), mul_zero]
  refine (Complex.hasSum_re (lp.summable_inner ψ (O ψ)).hasSum).congr_fun fun y ↦ ?_
  rw [RCLike.inner_apply]
  by_cases hy : ψ y = 0
  · rw [hy]; simp
  · rw [h1 y hy]
    have h2 : ψ y * O (ketL2 y) y * (starRingEnd ℂ) (ψ y) =
        ((‖ψ y‖ ^ 2 : ℝ) : ℂ) * O (ketL2 y) y := by
      push_cast
      rw [← Complex.mul_conj']
      ring
    rw [h2, Complex.re_ofReal_mul, mul_comm]

/-- **One term.** -/
theorem abs_inner_patternPart_sub_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J)
    {X X' : Finset 𝔼} (hX : X ⊆ X') {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : IsAdmissible h I X O) {r : ℝ} (hr0 : 0 ≤ r) (hOr : ‖patternPart h I X O‖ ≤ r * J)
    {z : (𝔼 → κ) → 𝔼 → κ} (hz : ∀ y b, h b (z y) = 0) {χ : ConfigL2 𝔼 κ}
    (hloc : ∀ y, χ y ≠ 0 → energyLabel h I X' y = 0 → O (ketL2 y) y = O (ketL2 (z y)) (z y))
    (hoff : ∀ x y, χ x ≠ 0 → χ y ≠ 0 → energyLabel h I X' x = 0 → energyLabel h I X' y = 0 →
      x ≠ y → O (ketL2 y) x = 0)
    (hχ : Summable fun x ↦ labelEnergy (energyLabel h I X' x) * ‖χ x‖ ^ 2) :
    Summable (fun y ↦ (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2) ∧
    |(⟪χ, patternPart h I X O χ⟫_ℂ).re - ∑' y, (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2| ≤
      2 * (r * ∑' x, labelEnergy (energyLabel h I X' x) * ‖χ x‖ ^ 2) := by
  classical
  set P := patternPart h I X O with hP
  set Q := patternCut h I X' with hQ
  have hPQ : P * Q = Q * P := commute_patternPart_patternCut hX hO
  have hrJ : 0 ≤ r * J := mul_nonneg hr0 hJ.le
  -- the values on the states without energy
  have hval : ∀ y, |(O (ketL2 (z y)) (z y)).re| ≤ r * J := fun y ↦ by
    have h0 := patternCut_ketL2_of_forall (I := I) (hz y) X
    have h1 : O (ketL2 (z y)) (z y) = P (ketL2 (z y)) (z y) := by
      change _ = patternCut h I X (O (patternCut h I X (ketL2 (z y)))) (z y)
      rw [h0, patternCut, labelCut_apply,
        ite_eq_left (energyLabel_eq_zero_of_forall (I := I) (hz y) X)]
    rw [h1]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h2 : ‖(ketL2 (z y) : ConfigL2 𝔼 κ)‖ = 1 := LocalCutoff.norm_ketL2_eq_one _
    calc ‖P (ketL2 (z y)) (z y)‖ ≤ ‖P (ketL2 (z y))‖ := lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖P‖ * 1 := by rw [← h2]; exact P.le_opNorm _
      _ ≤ r * J := by rw [mul_one]; exact hOr
  have hχ2 := (FluxTail.hasSum_norm_sq χ).summable
  have hsum : Summable fun y ↦ (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2 := by
    refine Summable.of_norm_bounded (hχ2.mul_left (r * J)) fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖χ y‖)]
    exact mul_le_mul_of_nonneg_right (hval y) (sq_nonneg _)
  refine ⟨hsum, ?_⟩
  have hQa : ∀ y, Q χ y = if energyLabel h I X' y = 0 then χ y else 0 := fun y ↦ by
    rw [hQ, patternCut, labelCut_apply]
  set D := ∑' x, labelEnergy (energyLabel h I X' x) * ‖χ x‖ ^ 2 with hD
  have hD1 : J * ‖χ - Q χ‖ ^ 2 ≤ D := mul_sq_norm_sub_patternCut_le hh X' hχ
  -- the splitting
  have hsplit : ⟪χ, P χ⟫_ℂ = ⟪Q χ, P (Q χ)⟫_ℂ + ⟪χ - Q χ, P (χ - Q χ)⟫_ℂ := by
    have h1 : P (Q χ) = Q (P χ) := DFunLike.congr_fun hPQ χ
    have h2 : ∀ φ ψ : ConfigL2 𝔼 κ, ⟪Q φ, ψ⟫_ℂ = ⟪φ, Q ψ⟫_ℂ := fun φ ψ ↦ by
      have h3 := (ContinuousLinearMap.adjoint_inner_right Q φ ψ).symm
      rwa [show ContinuousLinearMap.adjoint Q = Q from star_patternCut] at h3
    have h4 : ∀ ψ, Q (Q ψ) = Q ψ := fun ψ ↦ DFunLike.congr_fun patternCut_mul_self ψ
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h2, h4]
    ring
  -- the part without energy
  have h1 : HasSum (fun y ↦ if energyLabel h I X' y = 0 then
      (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2 else 0) (⟪Q χ, P (Q χ)⟫_ℂ).re := by
    have hQ0 : ∀ y, Q χ y ≠ 0 → χ y ≠ 0 ∧ energyLabel h I X' y = 0 := fun y hy ↦ by
      rw [hQa] at hy
      split_ifs at hy with h0
      exacts [⟨hy, h0⟩, absurd rfl hy]
    have hXX : ∀ y, energyLabel h I X' y = 0 → energyLabel h I X y = 0 := fun y hy ↦ by
      rw [← restrictLabel_comp hX, Function.comp, hy]
      funext b; simp [restrictLabel]
    have hPO : ∀ x y, energyLabel h I X' x = 0 → energyLabel h I X' y = 0 →
        P (ketL2 y) x = O (ketL2 y) x := fun x y hx hy ↦ by
      change patternCut h I X (O (patternCut h I X (ketL2 y))) x = _
      rw [patternCut_ketL2, ite_eq_left (hXX y hy), patternCut, labelCut_apply,
        ite_eq_left (hXX x hx)]
    have h2 := re_inner_eq_tsum_of_diagonal (O := P) (ψ := Q χ) fun x y hx hy hxy ↦ by
      obtain ⟨hx1, hx2⟩ := hQ0 x hx
      obtain ⟨hy1, hy2⟩ := hQ0 y hy
      rw [hPO x y hx2 hy2]
      exact hoff x y hx1 hy1 hx2 hy2 hxy
    refine h2.congr_fun fun y ↦ ?_
    rw [hQa]
    split_ifs with h0
    · by_cases hy : χ y = 0
      · rw [hy]; simp
      · rw [hPO y y h0 h0, hloc y hy h0]
    · simp
  -- the two errors
  have h2 : |(⟪χ - Q χ, P (χ - Q χ)⟫_ℂ).re| ≤ r * D := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖χ - Q χ‖ * ‖P (χ - Q χ)‖ ≤ ‖χ - Q χ‖ * (r * J * ‖χ - Q χ‖) :=
          mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hOr (norm_nonneg _))) (norm_nonneg _)
      _ = r * (J * ‖χ - Q χ‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 hr0
  have h3 : |(⟪Q χ, P (Q χ)⟫_ℂ).re - ∑' y, (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2| ≤ r * D := by
    rw [← h1.tsum_eq, ← h1.summable.tsum_sub hsum, hD, ← tsum_mul_left]
    have hs := h1.summable.sub hsum
    refine (Real.norm_eq_abs _).symm.trans_le
      (tsum_of_norm_bounded (hχ.mul_left r).hasSum fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    rcases labelEnergy_zero_or_le (I := I) (X := X') hh y with h0 | h0
    · rw [ite_eq_left h0, sub_self, abs_zero]
      exact mul_nonneg hr0 (mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
    · split_ifs with h4
      · rw [sub_self, abs_zero]
        exact mul_nonneg hr0 (mul_nonneg (labelEnergy_nonneg _) (sq_nonneg _))
      · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖χ y‖), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((hval y).trans (mul_le_mul_of_nonneg_left h0 hr0))
          (sq_nonneg _)
  rw [hsplit, Complex.add_re]
  calc _ = |((⟪Q χ, P (Q χ)⟫_ℂ).re - ∑' y, (O (ketL2 (z y)) (z y)).re * ‖χ y‖ ^ 2) +
        (⟪χ - Q χ, P (χ - Q χ)⟫_ℂ).re| := by congr 1; ring
    _ ≤ r * D + r * D := (abs_add_le _ _).trans (add_le_add h3 h2)
    _ = _ := by ring

/-- The energies inside the larger sets. -/
theorem sum_mul_labelEnergy_le_of_forall (hpos : ∀ b x, 0 ≤ h b x) {N : Finset 𝔼 → Finset 𝔼}
    (hA : ∀ b, ∑ X with I b ⊆ N X, f X ≤ A) {χ : ConfigL2 𝔼 κ}
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    ∑ X, f X * ∑' x, labelEnergy (energyLabel h I (N X) x) * ‖χ x‖ ^ 2 ≤
      A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
  have hs := fun X ↦ (summable_labelEnergy (I := I) hpos hχ (N X)).mul_left (f X)
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun X _ ↦ hs X]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (summable_sum fun X _ ↦ hs X) (hχ.mul_left A)
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [labelEnergy_energyLabel hpos, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  calc ∑ X, f X * (if I b ⊆ N X then h b x else 0) = (∑ X with I b ⊆ N X, f X) * h b x := by
        rw [Finset.sum_filter, Finset.sum_mul]
        exact Finset.sum_congr rfl fun X _ ↦ by split_ifs <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA b) (hpos b x)

/-- **The effective terms on states with excitations**: they are the energies of the configurations
`z(y)` without energy, up to a multiple of the energy. -/
theorem abs_sum_inner_patternPart_sub_le (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hJ : 0 < J)
    {F : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hF : ∀ X, IsAdmissible h I X (F X))
    {N : Finset 𝔼 → Finset 𝔼} (hN : ∀ X, X ⊆ N X) (hf0 : ∀ X, 0 ≤ f X)
    (hf : ∀ X, ‖patternPart h I X (F X)‖ ≤ f X * J) (hA : ∀ b, ∑ X with I b ⊆ N X, f X ≤ A)
    {z : (𝔼 → κ) → 𝔼 → κ} (hz : ∀ y b, h b (z y) = 0) {χ : ConfigL2 𝔼 κ}
    (hloc : ∀ X y, χ y ≠ 0 → energyLabel h I (N X) y = 0 →
      F X (ketL2 y) y = F X (ketL2 (z y)) (z y))
    (hoff : ∀ X x y, χ x ≠ 0 → χ y ≠ 0 → energyLabel h I (N X) x = 0 →
      energyLabel h I (N X) y = 0 → x ≠ y → F X (ketL2 y) x = 0)
    (hχ : Summable fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) :
    |(⟪χ, (∑ X, patternPart h I X (F X)) χ⟫_ℂ).re -
        ∑' y, (∑ X, (F X (ketL2 (z y)) (z y)).re) * ‖χ y‖ ^ 2| ≤
      2 * A * ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have key := fun X ↦ abs_inner_patternPart_sub_le hh hJ (hN X) (hF X) (hf0 X) (hf X) hz (hloc X)
    (hoff X) (summable_labelEnergy hpos hχ (N X))
  rw [tsum_congr fun y ↦ Finset.sum_mul _ _ _, _root_.sum_apply, inner_sum, Complex.re_sum,
    Summable.tsum_finsetSum fun X _ ↦ (key X).1,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun X _ ↦ (key X).2).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_mul_labelEnergy_le_of_forall hpos hA hχ) zero_le_two

/-- **The energies to the fourth order** on a closed subspace `K` that the local operators preserve,
with an error of the fifth order for every site. The number `Φ(z)` is the expectation of the
effective terms in the configuration `z`. -/
theorem exists_effective_energy (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0) (hT₀ : T ∅ = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 < a) (hδ : 0 < δ) (ha : a ≤ δ / 400) (hc : 4 * δ ≤ c)
    {N : Finset 𝔼 → Finset 𝔼} (hN : ∀ X, X ⊆ N X)
    (hA : ∀ f : Finset 𝔼 → ℝ, (∀ X, 0 ≤ f X) →
      HasWeight (c - 4 * δ) f (6 * a + 2 * 10 ^ 9 * (a / δ) ^ 4 * a) →
        ∀ b, ∑ X with I b ⊆ N X, f X ≤ A)
    {K : Submodule ℂ (ConfigL2 𝔼 κ)} (hK : IsClosed (K : Set (ConfigL2 𝔼 κ)))
    (hK𝒞 : ∀ X, ∀ O ∈ 𝒞 X, ∀ ψ ∈ K, O ψ ∈ K)
    {z : (𝔼 → κ) → 𝔼 → κ} (hz : ∀ y b, h b (z y) = 0)
    (hloc : ∀ X, ∀ O ∈ 𝒞 X, ∀ χ ∈ K, ∀ y, χ y ≠ 0 → energyLabel h I (N X) y = 0 →
      O (ketL2 y) y = O (ketL2 (z y)) (z y))
    (hoff : ∀ X, ∀ χ ∈ K, ∀ x y, χ x ≠ 0 → χ y ≠ 0 → energyLabel h I (N X) x = 0 →
      energyLabel h I (N X) y = 0 → x ≠ y → effectiveTerms I hJ hh T X (ketL2 y) x = 0) :
    ∃ U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), (∀ ψ ∈ K, U ψ ∈ K) ∧
      (∀ ψ ∈ K, star U ψ ∈ K) ∧
      (∀ ψ ∈ K, ∀ φ : ConfigL2 𝔼 κ, (∀ x, φ x = ((∑ b, h b x : ℝ) : ℂ) * ψ x) →
        (Summable fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
        (1 - 100 * a - 2 * A) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
          ∑' y, (∑ X, (effectiveTerms I hJ hh T X (ketL2 (z y)) (z y)).re) * ‖U ψ y‖ ^ 2 -
          3 * 10 ^ 9 * (a / δ) ^ 4 * a * J * Fintype.card 𝔼 * ‖ψ‖ ^ 2 ≤
            (⟪ψ, φ + (∑ X, T X) ψ⟫_ℂ).re) ∧
      ∀ y, (∀ b, h b y = 0) → ∃ φ : ConfigL2 𝔼 κ,
        (∀ x, φ x = ((∑ b, h b x : ℝ) : ℂ) * (star U (ketL2 y)) x) ∧
        (⟪star U (ketL2 y), φ + (∑ X, T X) (star U (ketL2 y))⟫_ℂ).re ≤
          ∑ X, (effectiveTerms I hJ hh T X (ketL2 y) y).re +
            3 * 10 ^ 9 * (a / δ) ^ 4 * a * J * Fintype.card 𝔼 := by
  classical
  have hmem := effectiveTerms_mem h𝒞 hJ hh hT.mem
  obtain ⟨U, hU, hUF, hUd, hUE⟩ :=
    exists_effective_form h𝒞 hJ hh hI hT hTs hTP hT₀ hτw ha0 hδ ha hc
  obtain ⟨f, hf0, hf, hfw⟩ :=
    exists_norm_patternPart_effectiveTerms_le h𝒞 hJ hh hT hTs hTP hT₀ hτw ha0.le hδ ha hc
  obtain ⟨hU1, hU2⟩ := hUF K hK hK𝒞
  refine ⟨U, hU, hU1, hU2, fun ψ hψ φ hφ ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hs, h1⟩ := hUE ψ φ hφ
    refine ⟨hs, ?_⟩
    have h2 := abs_sum_inner_patternPart_sub_le hh hJ (F := effectiveTerms I hJ hh T)
      (fun X ↦ h𝒞.admissible X _ (hmem X)) hN hf0 hf (hA f hf0 hfw) hz
      (fun X y ↦ hloc X _ (hmem X) _ (hU1 ψ hψ) y) (fun X x y ↦ hoff X _ (hU1 ψ hψ) x y) hs
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.1]
  · obtain ⟨φ, hφ⟩ := hUd (ketL2 y) 0 fun x ↦ by
      rw [ketL2_apply]
      by_cases hx : x = y
      · subst hx; simp [hy]
      · simp [hx]
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨-, h1⟩ := hUE _ φ hφ
    have h2 : U (star U (ketL2 y)) = ketL2 y :=
      DFunLike.congr_fun (Unitary.mem_iff.1 hU).2 (ketL2 y)
    have h3 : ‖star U (ketL2 y)‖ = 1 := by
      have h4 : ⟪star U (ketL2 y), star U (ketL2 y)⟫_ℂ = ⟪ketL2 y, ketL2 y⟫_ℂ := by
        rw [inner_star_left, star_star, h2]
      rw [@norm_eq_sqrt_re_inner ℂ, h4, ← @norm_eq_sqrt_re_inner ℂ,
        LocalCutoff.norm_ketL2_eq_one]
    have h4 : ∑' x, (∑ b, h b x) * ‖(ketL2 y : ConfigL2 𝔼 κ) x‖ ^ 2 = 0 := by
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero
      rw [ketL2_apply]
      by_cases hx : x = y
      · subst hx; simp [hy]
      · simp [hx]
    have h5 : (⟪ketL2 y, (∑ X, patternPart h I X (effectiveTerms I hJ hh T X)) (ketL2 y)⟫_ℂ).re =
        ∑ X, (effectiveTerms I hJ hh T X (ketL2 y) y).re := by
      rw [_root_.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [inner_ketL2]
      change (patternCut h I X (effectiveTerms I hJ hh T X (patternCut h I X (ketL2 y))) y).re = _
      rw [patternCut_ketL2_of_forall hy, patternCut, labelCut_apply,
        ite_eq_left (energyLabel_eq_zero_of_forall hy X)]
    rw [h2, h3, h4, h5, mul_zero, zero_add, sub_zero, one_pow, mul_one, abs_le] at h1
    linarith [h1.2]

end PatternGap

end LGT

end
