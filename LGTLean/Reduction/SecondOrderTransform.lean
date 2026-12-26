/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternGap
import LGTLean.Reduction.SecondOrderIdentity

/-!
# The transformed interaction above one pattern, to the second order

`LGT.PatternGap.exists_transform_second` is the transformation of
`LGT.PatternGap.exists_transform_family` above one pattern `p`, with the transformed interaction to
the second order: `V'_X = N(V_X) + N₁_X + Y_X`, where `N(V_X)` is the normal part of `V_X`
(`LGT.PatternGap.normalPart`), `N₁` is the explicit family `LGT.PatternGap.secondPart`, and `Y` has
the size `C a³`. All bounds are uniform in the number of sites.

The first step is `LGT.PatternGap.IsStage.exists_next_second`. After it the terms that create energy
have the size `a²`, and the other steps change the interaction by terms of the size `a · a²`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u : ℝ}

/-- A family of local terms above one pattern as a stage, with a small loss of the weight. -/
theorem IsBoundedFamily.isStage (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) {p : 𝔼 → κ}
    (hp : ∀ b, h b p = 0) (hn₀ : Fintype.card 𝔼 < n₀) {a κ₀ m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) (hw : HasWeight κ₀ v a)
    (ha : 0 ≤ a) :
    IsStage h I J 𝒞 (κ₀ - m / 4) (16 / m * a) a (fun X ↦ normalPart h I p X (V X))
      (fun X ↦ creatorPart h I X (V X)) (fun X ↦ 2 * v X) v := by
  obtain ⟨hNb, hNs, hNP⟩ := h𝒞.normalPart_family hJ hp hn₀ hV hVs
  exact
    { bounded := hNb
      isSelfAdjoint := hNs
      mul_pattern := hNP
      weight := by
        have h1 := (hw.const_mul (r := 2) (by norm_num)).one_add_card_mul (δ := m / 4)
          (fun X ↦ mul_nonneg zero_le_two (hV.nonneg X)) (by positivity) (by linarith)
          (by positivity)
        refine fun e' ↦ (h1 e').trans (le_of_eq ?_)
        field_simp; ring
      creator_mem := fun X ↦ h𝒞.creatorPart_mem (hV.mem X)
      creator_mul := fun X ↦ creatorPart_mul_patternCut
      mul_creator := fun X ↦ patternCut_mul_creatorPart
      creator_nonneg := hV.nonneg
      creator_column := fun X ↦ hasColumn_creatorPart hJ.le (hV.column X)
      creator_weight := hw.mono hV.nonneg (by linarith) le_rfl }

/-- Two transformations after each other, with the constants and the remainders. -/
theorem _root_.LGT.IsEquivalent.trans_remainder {X : Type*} {d : X → ℝ}
    {U₁ U₂ T N R₁ M R₂ M' L : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {e₀ E₁ E₂ P : ℝ}
    (hT : (e₀ : ℂ) • (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) + N = T)
    (hU₁ : IsEquivalent d U₁ N ((E₁ : ℂ) • 1 + R₁ + M))
    (hU₂ : IsEquivalent d U₂ M ((E₂ : ℂ) • 1 + R₂ + (M' + L)))
    (hR₁ : ‖R₁‖ ≤ P) (hR₂ : ‖R₂‖ ≤ P) (hL : ‖L‖ ≤ P) :
    ∃ W : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), ‖W‖ ≤ 3 * P ∧
      IsEquivalent d (U₂ * U₁) T (((e₀ + E₁ + E₂ : ℝ) : ℂ) • 1 + W + M') := by
  have hUn₂ := norm_le_one_of_mem_unitary hU₂.mem_unitary
  have hU := (hU₁.trans (hU₂.add ((E₁ : ℂ) • 1 + R₁))).add
    ((e₀ : ℂ) • (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
  rw [hT] at hU
  have hUU := (Unitary.mem_iff.1 (mul_mem hU₂.mem_unitary hU₁.mem_unitary)).2
  have hU₂U := (Unitary.mem_iff.1 hU₂.mem_unitary).2
  have hAA : U₂ * U₁ * ((e₀ : ℂ) • (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) * star (U₂ * U₁) +
      (U₂ * ((E₁ : ℂ) • 1 + R₁) * star U₂ + ((E₂ : ℂ) • 1 + R₂ + (M' + L))) =
      ((e₀ + E₁ + E₂ : ℝ) : ℂ) • 1 + (U₂ * R₁ * star U₂ + R₂ + L) + M' := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hUU, mul_add, add_mul, mul_smul_comm, mul_one,
      smul_mul_assoc, hU₂U]
    push_cast
    rw [add_smul, add_smul]
    abel
  rw [hAA] at hU
  refine ⟨_, ?_, hU⟩
  have h1 : ‖U₂ * R₁ * star U₂‖ ≤ P := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    calc ‖U₂ * R₁‖ * ‖U₂‖ ≤ ‖U₂ * R₁‖ := mul_le_of_le_one_right (norm_nonneg _) hUn₂
      _ ≤ ‖U₂‖ * ‖R₁‖ := norm_mul_le _ _
      _ ≤ ‖R₁‖ := mul_le_of_le_one_left (norm_nonneg _) hUn₂
      _ ≤ P := hR₁
  refine (norm_add₃_le).trans ?_
  linarith

/-- The value of a self-adjoint operator is real. -/
theorem coe_re_inner_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (ψ : E) :
    ((⟪ψ, T ψ⟫_ℂ).re : ℂ) = ⟪ψ, T ψ⟫_ℂ := by
  refine Complex.conj_eq_iff_re.1 ?_
  rw [inner_conj_symm]
  conv_lhs => rw [← hT.star_eq, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- The sizes in the proof of `LGT.PatternGap.exists_transform_second`: the constant `10⁹ / δ⁸` is
enough for all of them. -/
private theorem second_sizes {a δ : ℝ} (hδ0 : 0 < δ) (hδ3 : 48 * δ ≤ 1) (ha0 : 0 ≤ a)
    (ha : 10 ^ 9 / δ ^ 8 * a ≤ 1 / 4) :
    a ≤ a / δ / 3 ∧ a / δ / 3 ≤ 1 / 4 ∧ a ≤ δ / 300 ∧ 2 * (4800 * a ^ 2 / δ ^ 2) ≤ 1 ∧
      1 * (4800 * a ^ 2 / δ ^ 2) ≤ δ ^ 2 / 153600 ∧ 2 * a ≤ 10 ^ 9 / δ ^ 8 * a ∧
      a / δ / 3 + 100 * a / δ ^ 2 + 200 * (4800 * a ^ 2 / δ ^ 2) / δ ^ 2 ≤ 10 ^ 9 / δ ^ 8 * a ∧
      152 * (a / δ / 3 * a / δ) ≤ 10 ^ 9 / δ ^ 8 * a ^ 2 ∧
      262 * a / δ + 1048 * (4800 * a ^ 2 / δ ^ 2) / δ ^ 2 * (1 + 262 * a / δ) ≤
        10 ^ 9 / δ ^ 8 * a ∧
      112 * ((a / δ / 3 + 100 * a / δ ^ 2 + 200 * (4800 * a ^ 2 / δ ^ 2) / δ ^ 2) *
        (4800 * a ^ 2 / δ ^ 2 / δ)) + 19200 * 1 * ((4800 * a ^ 2 / δ ^ 2) ^ 2 / δ ^ 2) ≤
        10 ^ 9 / δ ^ 8 * a ^ 3 - 110000 * ((a / δ / 3) ^ 2 * a / δ ^ 2) := by
  have hδ1 : δ ≤ 1 := by linarith
  set C : ℝ := 10 ^ 9 / δ ^ 8 with hC
  have hCy : ∀ (k : ℕ) (r y : ℝ), k ≤ 8 → 0 ≤ r → r ≤ 10 ^ 9 → 0 ≤ y → r * (y / δ ^ k) ≤ C * y := by
    intro k r y hk hr0 hr hy
    have h1 : δ ^ 8 ≤ δ ^ k := pow_le_pow_of_le_one hδ0.le hδ1 hk
    calc r * (y / δ ^ k) ≤ 10 ^ 9 * (y / δ ^ 8) := by gcongr
      _ = C * y := by rw [hC]; ring
  have hx := hCy 4 (10 ^ 9) a (by norm_num) (by norm_num) le_rfl ha0
  -- the small number `x = a / δ⁴`
  obtain ⟨x, hx0, rfl⟩ : ∃ x, 0 ≤ x ∧ a = x * δ ^ 4 := ⟨a / δ ^ 4, by positivity, by field_simp⟩
  rw [mul_div_assoc, div_self (by positivity), mul_one] at hx
  have hxs : x ≤ 1 / 10 ^ 8 := by linarith
  have hd : ∀ k : ℕ, 0 < δ ^ k := fun k ↦ by positivity
  have hd1 : ∀ k : ℕ, δ ^ k ≤ 1 := fun k ↦ pow_le_one₀ hδ0.le hδ1
  have hxd : ∀ k : ℕ, x * δ ^ k ≤ x := fun k ↦ mul_le_of_le_one_right hx0 (hd1 k)
  have hxd0 : ∀ k : ℕ, 0 ≤ x * δ ^ k := fun k ↦ mul_nonneg hx0 (hd k).le
  have hmono : ∀ {j k : ℕ}, k ≤ j → x * δ ^ j ≤ x * δ ^ k := fun hjk ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1 hjk) hx0
  have e1 : x * δ ^ 4 / δ / 3 = x * δ ^ 3 / 3 := by field_simp
  have e2 : 4800 * (x * δ ^ 4) ^ 2 / δ ^ 2 = 4800 * x * (x * δ ^ 6) := by field_simp
  have e3 : 100 * (x * δ ^ 4) / δ ^ 2 = 100 * (x * δ ^ 2) := by field_simp
  have e4 : 200 * (4800 * x * (x * δ ^ 6)) / δ ^ 2 = 960000 * x * (x * δ ^ 4) := by
    field_simp; ring
  have e5 : 262 * (x * δ ^ 4) / δ = 262 * (x * δ ^ 3) := by field_simp
  have e6 : 1048 * (4800 * x * (x * δ ^ 6)) / δ ^ 2 = 5030400 * x * (x * δ ^ 4) := by
    field_simp; ring
  rw [e1, e2, e3, e4, e5, e6]
  have hA : x * δ ^ 3 / 3 + 100 * (x * δ ^ 2) + 960000 * x * (x * δ ^ 4) ≤ 102 * (x * δ ^ 2) := by
    have h1 : 960000 * x * (x * δ ^ 4) ≤ 1 * (x * δ ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (hxd0 4)
    linarith [hmono (show 2 ≤ 3 by norm_num), hmono (show 2 ≤ 4 by norm_num), hxd0 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : x * δ ^ 4 = δ * (x * δ ^ 3) := by ring
    rw [this]
    nlinarith [hxd0 3]
  · linarith [hxd 3]
  · have : x * δ ^ 4 = x * δ ^ 3 * δ := by ring
    rw [this]
    nlinarith [hxd 3]
  · have h1 : 4800 * x * (x * δ ^ 6) ≤ 1 * (x * δ ^ 6) :=
      mul_le_mul_of_nonneg_right (by linarith) (hxd0 6)
    linarith [hxd 6]
  · have h1 : 1 * (4800 * x * (x * δ ^ 6)) = 4800 * x * (x * δ ^ 4) * δ ^ 2 := by ring
    rw [h1, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hd 2).le
    have h2 : 4800 * x * (x * δ ^ 4) ≤ 1 * (x * δ ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (hxd0 4)
    norm_num
    linarith [hxd 4]
  · have := hCy 0 2 (x * δ ^ 4) (by norm_num) (by norm_num) (by norm_num) (hxd0 4)
    rwa [pow_zero, div_one] at this
  · refine hA.trans (le_trans (le_of_eq ?_)
      (hCy 2 102 (x * δ ^ 4) (by norm_num) (by norm_num) (by norm_num) (hxd0 4)))
    field_simp
  · refine le_trans (le_of_eq ?_) (hCy 2 (152 / 3) ((x * δ ^ 4) ^ 2) (by norm_num) (by norm_num)
      (by norm_num) (by positivity))
    field_simp
  · refine le_trans ?_ (hCy 1 264 (x * δ ^ 4) (by norm_num) (by norm_num) (by norm_num) (hxd0 4))
    have h1 : 264 * (x * δ ^ 4 / δ ^ 1) = 264 * (x * δ ^ 3) := by field_simp
    have h2 : 5030400 * x * (x * δ ^ 4) ≤ 1 * (x * δ ^ 3) :=
      mul_le_mul (by linarith) (hmono (by norm_num)) (hxd0 4) zero_le_one
    have h3 := mul_le_mul h2 (by linarith [hxd 3] : 1 + 262 * (x * δ ^ 3) ≤ 2)
      (by linarith [hxd0 3]) (by linarith [hxd0 3])
    rw [h1]
    linarith
  · have h0 := hCy 5 (6 * 10 ^ 7) ((x * δ ^ 4) ^ 3) (by norm_num) (by norm_num) (by norm_num)
      (by positivity)
    have h1 : (x * δ ^ 4) ^ 3 / δ ^ 5 = x ^ 3 * δ ^ 7 := by field_simp
    have h2 : 4800 * x * (x * δ ^ 6) / δ = 4800 * (x ^ 2 * δ ^ 5) := by field_simp
    have h3 : (4800 * x * (x * δ ^ 6)) ^ 2 / δ ^ 2 = 23040000 * x * (x ^ 3 * δ ^ 10) := by
      field_simp; ring
    have h4 : (x * δ ^ 3 / 3) ^ 2 * (x * δ ^ 4) / δ ^ 2 = 1 / 9 * (x ^ 3 * δ ^ 8) := by
      field_simp; norm_num
    have h5 : (x * δ ^ 3 / 3 + 100 * (x * δ ^ 2) + 960000 * x * (x * δ ^ 4)) *
        (4800 * (x ^ 2 * δ ^ 5)) ≤ 102 * (x * δ ^ 2) * (4800 * (x ^ 2 * δ ^ 5)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have h6 : 102 * (x * δ ^ 2) * (4800 * (x ^ 2 * δ ^ 5)) = 489600 * (x ^ 3 * δ ^ 7) := by ring
    have h7 : x ^ 3 * δ ^ 10 ≤ x ^ 3 * δ ^ 7 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)) (by positivity)
    have h8 : x ^ 3 * δ ^ 8 ≤ x ^ 3 * δ ^ 7 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)) (by positivity)
    have h9 : 0 ≤ x ^ 3 * δ ^ 7 := by positivity
    have h10 : 23040000 * x * (x ^ 3 * δ ^ 10) ≤ 1 * (x ^ 3 * δ ^ 7) :=
      mul_le_mul (by linarith) h7 (by positivity) zero_le_one
    rw [h1] at h0
    rw [h2, h3, h4]
    linarith

/-- **The transformation above one pattern to the second order.** The setting is that of
`LGT.PatternGap.exists_gap`, with a configuration `p` without energy. There are a unitary operator
`U` and a number `E` with the properties in `LGT.PatternGap.exists_transform_family`, and the
transformed interaction is `V'_X = N(V_X) + N₁_X + Y_X`, where the normal parts `N(V_X)`, the terms
`N₁_X` of `LGT.PatternGap.secondPart`, and `Y_X` have the sizes `C a`, `C a²` and `C a³` and vanish
on the patterns. -/
theorem exists_transform_second {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ} {p : 𝔼 → κ}
      (hJ : 0 < J), Fintype.card 𝔼 < n₀ → ∀ (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x),
      (∀ b, (I b).Nonempty) → (∀ b, h b p = 0) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
        (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
        (∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
          Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
          |(⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 - ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2| ≤
            C * a * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 +
              3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) * ‖ψ‖ ^ 2) ∧
        IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) (C * a) U ∧
        ∃ (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (V' Y : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' : Finset 𝔼 → ℝ),
          IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E : ℂ) • 1 + W + ∑ X, V' X) ∧
          ‖W‖ ≤ 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) ∧ IsSelfAdjoint W ∧
          IsBoundedFamily h I J 𝒞 V' v' ∧ (∀ X, IsSelfAdjoint (V' X)) ∧
          (∀ X, V' X * patternCut h I X = 0) ∧ HasWeight (κ₀ / 2) v' (C * a) ∧
          (∀ X, V' X = normalPart h I p X (V X) +
            secondPart h I hJ hh p (fun X ↦ normalPart h I p X (V X))
              (fun X ↦ creatorPart h I X (V X)) X + Y X) ∧
          HasNormalSize h I J 𝒞 (κ₀ / 2) (fun X ↦ normalPart h I p X (V X)) (C * a) ∧
          HasNormalSize h I J 𝒞 (κ₀ / 2) (secondPart h I hJ hh p
            (fun X ↦ normalPart h I p X (V X)) (fun X ↦ creatorPart h I X (V X))) (C * a ^ 2) ∧
          HasNormalSize h I J 𝒞 (κ₀ / 2) Y (C * a ^ 3) := by
  set m : ℝ := min κ₀ 1 with hm
  have hm0 : 0 < m := lt_min hκ one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmκ : m ≤ κ₀ := min_le_left _ _
  set δ : ℝ := m / 48 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hmδ : m = 48 * δ := by rw [hδ]; ring
  clear_value δ
  -- a constant for all sizes
  set C : ℝ := 10 ^ 9 / δ ^ 8 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1 / (4 * C), C, by positivity, hC0.le, le_of_eq (by field_simp), ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a p hJ hn₀ hh hI hp h𝒞 hV hVs hw ha0 ha
  have hn₀0 : 0 < n₀ := (Nat.zero_le _).trans_lt hn₀
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hCa : C * a ≤ 1 / 4 := by
    calc C * a ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left ha hC0.le
      _ = 1 / 4 := by field_simp
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := second_sizes hδ0 (by linarith) ha0 hCa
  -- the first step
  have hst := hV.isStage h𝒞 hJ hp hn₀ hm0 hm1 hVs hw ha0
  set A : ℝ := 16 / m * a with hA
  have hA1 : A = a / δ / 3 := by
    rw [hA, hmδ, div_mul_eq_mul_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  obtain ⟨U₁, R₁, E₁, V₁, K₁, v₁, k₁, hs₁, hR₁, hU₁, hF₁, hQ₁, -, hN₁, Y₁, hY₁, hV₁⟩ :=
    hst.exists_next_second h𝒞 hJ hh hI hn₀ hp hδ0 hδ1 (by linarith) (hA1.trans_le z2) ha0
      (z1.trans_eq hA1.symm) z3
  -- the other steps
  set u₁ : ℝ := 4800 * a ^ 2 / δ ^ 2 with hu₁
  have hu₁0 : 0 ≤ u₁ := by positivity
  rw [← hC, ← hA1] at z7
  rw [← hC] at z9
  rw [← hC, ← hA1] at z10
  rw [← hA1] at z8
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 32 : ℝ) ^ n ≤ Real.exp (-(κ₀ / 2 * n₀)) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-(κ₀ / 2 * n₀)))
      (by norm_num : (1 / 32 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  have hq0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  have hq1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨U₂, R₂, E₂, V', K', v', k', -, hs', hR₂, hU₂, hF₂, hQ₂, -, y, hy, hyw⟩ :=
    hs₁.exists_iterate (Cs := 1) (c₀ := κ₀) (𝒯 := fun _ _ ↦ True)
      (h𝒞.hasStepRule hJ hh hI hn₀0 κ₀) trivial le_rfl hJ hδ0 hδ1 (c' := κ₀ / 2) (by positivity)
      (by linarith) (by linarith) (by positivity) hu₁0 (z7.trans hCa) z5 n
  -- the constant
  set P : ℝ := J * (Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) with hP
  have hP0 : 0 ≤ P := by positivity
  have hη : 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) = 3 * P := by rw [hP]; ring
  set e₀ : ℝ := (⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ).re with he₀
  have he₀' : (e₀ : ℂ) = ⟪(ketL2 p : ConfigL2 𝔼 κ), (∑ X, V X) (ketL2 p)⟫_ℂ :=
    coe_re_inner_of_isSelfAdjoint (isSelfAdjoint_sum _ fun X _ ↦ hVs X) _
  have hsum : (e₀ : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + (∑ X, normalPart h I p X (V X) +
      ∑ X, (creatorPart h I X (V X) + star (creatorPart h I X (V X)))) = ∑ X, V X := by
    rw [sum_normalPart, he₀']
    abel
  have hu₁1 : 2 * u₁ ≤ 1 := z4
  have hR₁' : ‖R₁‖ ≤ P := by
    refine hR₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (by positivity)) hJ.le)
    refine (mul_le_mul_of_nonneg_left (by linarith : u₁ ≤ 1) (Real.exp_pos _).le).trans ?_
    rw [mul_one]
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n₀)))
    linarith
  have hL : ‖∑ X, (K' X + star (K' X))‖ ≤ P := by
    calc _ ≤ 2 * J * (Fintype.card 𝔼 * (u₁ * (1 / 32) ^ n)) :=
          hs'.norm_creators_le hJ.le hI (by positivity)
      _ = J * (Fintype.card 𝔼 * (2 * u₁ * (1 / 32) ^ n)) := by ring
      _ ≤ J * (Fintype.card 𝔼 * (1 * Real.exp (-(κ₀ / 2 * n₀)))) := by gcongr
      _ = P := by rw [one_mul]
  obtain ⟨W, hWn, hU⟩ := hU₁.trans_remainder hsum hU₂ hR₁'
    (hR₂.trans (mul_le_of_le_one_right hP0 (by linarith))) hL
  have hWs := isSelfAdjoint_rest hU (isSelfAdjoint_sum _ fun X _ ↦ hVs X) hs'.isSelfAdjoint
  have hA' : A + 100 * a / δ ^ 2 + 200 * u₁ / δ ^ 2 * (1 - (1 / 2) ^ n) ≤ C * a := by
    refine le_trans ?_ z7
    have h1 : 0 ≤ 200 * u₁ / δ ^ 2 := by positivity
    nlinarith
  have hle : κ₀ / 2 ≤ κ₀ / 2 + 6 * δ * (1 / 2) ^ n := le_add_of_nonneg_right (by positivity)
  have hNsz : HasNormalSize h I J 𝒞 (κ₀ / 2) (fun X ↦ normalPart h I p X (V X)) (C * a) := by
    refine ⟨⟨fun X ↦ 2 * v X, hst.bounded, ?_⟩, hst.isSelfAdjoint, hst.mul_pattern⟩
    refine ((hw.const_mul (r := 2) (by norm_num)).mono
      (fun X ↦ mul_nonneg zero_le_two (hV.nonneg X)) (by linarith) z6)
  refine ⟨U₂ * U₁, e₀ + E₁ + E₂, hU.mem_unitary, fun F hFc hF' ψ hψ ↦
    hF₂ F hFc hF' _ (hF₁ F hFc hF' ψ hψ), fun ψ φ hφ ↦ ?_, ?_, W, V',
    fun X ↦ Y₁ X + (V' X - V₁ X), v', hU, by rw [hη]; exact hWn, hWs, hs'.bounded,
    hs'.isSelfAdjoint, hs'.mul_pattern, hs'.hasWeight_half (by positivity) hA', fun X ↦ ?_,
    hNsz, hN₁.mono (by linarith) ?_, (hY₁.mono (c' := κ₀ / 2) (by linarith) le_rfl).add
      (b := C * a ^ 3 - 110000 * (A ^ 2 * a / δ ^ 2)) ⟨⟨y, hy, hyw.mono hy.nonneg hle ?_⟩,
        fun X ↦ (hs'.isSelfAdjoint X).sub (hs₁.isSelfAdjoint X), fun X ↦ ?_⟩ |>.mono le_rfl ?_⟩
  · rw [hη]
    exact form_of_isEquivalent hU hWn hpos (fun χ hχ ↦
      (hs'.abs_inner_le hh hJ hI (by positivity) hχ).trans (mul_le_mul_of_nonneg_right hA'
        (tsum_nonneg fun x ↦ mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x)
          (sq_nonneg _)))) hφ
  · -- the quasi-locality
    have hr₁0 : 0 ≤ 262 * a / δ := by positivity
    have h1 := hQ₂.mono_left (c₀ := κ₀ - m / 4 - 3 * δ) (by linarith)
    have h2 := hQ₁.mono_left (c₀ := κ₀) (by linarith)
    have h3 : 6 * δ * (1 / 2) ^ n ≤ 6 * δ := mul_le_of_le_one_right (by positivity) hq1
    refine ((h1.mul h2 (by linarith) (by linarith) hr₁0).mono hle
      (le_trans (add_le_add le_rfl ?_) z9))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith))
      (by linarith)
  · change V' X = _ + (Y₁ X + (V' X - V₁ X))
    rw [hV₁]
    abel
  · exact z8
  · exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans z10
  · rw [sub_mul, hs'.mul_pattern, hs₁.mul_pattern, sub_zero]
  · linarith

end PatternGap

end LGT

end
