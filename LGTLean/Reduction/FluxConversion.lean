/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColumnRelabel
import LGTLean.Reduction.FluxSteps

/-!
# From the scale of the flux to the scale of the walls

The steps of `LGTLean/Reduction/FluxSteps.lean` are done relative to energies `h¹_b` (the electric
energies) with the unit `J₁`. The low space of these energies is degenerate, and the second order of
the steps gives new energies `h²_b ≥ h¹_b` with the much smaller unit `J₂`. This file converts the
bounds (`LGT.PatternGap.IsFluxStage.convert`). Let the second order between the states without
energy `h¹` inside `X` be a diagonal operator `D_X`. Then the terms `T'_X - D_X` have relative to
`h²` and `J₂` the size

`a + 2 u J₁ / J₂ + ℓ J₁ / J₂ + d / J₁`,

where `a` is the size of `T'`, `u` that of its creators, `ℓ` that of the remainder of the low part,
all relative to `J₁`, and `d` that of `D`. The first and the last term contain no `J₁ / J₂`, since
these operators act on states with an energy `h¹ ≥ J₁`.

The values of `h¹` and of `h²` inside `X` are supposed to determine each other together with a third
quantity that has at most `M^|X|` values (`LGT.PatternGap.IsWallRefinement`); this costs `2 log M`
of the exponential weight.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] {h₁ h₂ : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {X : Finset 𝔼} {J₁ J₂ : ℝ} {M : ℕ} {V : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v r : ℝ}

/-- **The energies `h²` refine the energies `h¹`**: `0 ≤ h¹ ≤ h²`, and the values inside `X`
determine each other together with a quantity that has at most `M^|X|` values. -/
structure IsWallRefinement (h₁ h₂ : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (M : ℕ) : Prop where
  nonneg : ∀ b x, 0 ≤ h₁ b x
  le : ∀ b x, h₁ b x ≤ h₂ b x
  exists_label : ∀ X : Finset 𝔼, ∃ (n : ℕ) (ν : (𝔼 → κ) → Fin n), n ≤ M ^ X.card ∧
    (∀ x y, energyLabel h₁ I X x = energyLabel h₁ I X y → ν x = ν y →
      energyLabel h₂ I X x = energyLabel h₂ I X y) ∧
    ∀ x y, energyLabel h₂ I X x = energyLabel h₂ I X y → ν x = ν y →
      energyLabel h₁ I X x = energyLabel h₁ I X y

variable [Fintype B]

theorem IsWallRefinement.labelEnergy_le (hr : IsWallRefinement h₁ h₂ I M) (x : 𝔼 → κ) :
    labelEnergy (energyLabel h₁ I X x) ≤ labelEnergy (energyLabel h₂ I X x) :=
  Finset.sum_le_sum fun b _ ↦ by
    simp only [energyLabel]
    split_ifs
    · rw [abs_of_nonneg (hr.nonneg b x), abs_of_nonneg ((hr.nonneg b x).trans (hr.le b x))]
      exact hr.le b x
    · exact le_rfl

omit [Fintype B] in
/-- The relabeling of a bound. -/
theorem IsWallRefinement.hasColumn (hr : IsWallRefinement h₁ h₂ I M) {w w' : (B → ℝ) → ℝ}
    (h : HasColumn (energyLabel h₁ I X) 1 V w)
    (hw : ∀ x, w (energyLabel h₁ I X x) ≤ w' (energyLabel h₂ I X x)) (hw0 : ∀ l, 0 ≤ w' l) :
    HasColumn (energyLabel h₂ I X) 1 V fun l ↦ ((M : ℝ) ^ X.card) ^ 2 * w' l := by
  obtain ⟨n, ν, hn, h1, h2⟩ := hr.exists_label X
  refine (h.relabel h1 h2 hw hw0).mono fun l ↦ mul_le_mul_of_nonneg_right ?_ (hw0 l)
  rw [Fintype.card_fin]
  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn) 2

/-- **Operators that vanish on the states without energy `h¹`** keep their size. -/
theorem IsWallRefinement.hasEnergyColumn_of_mul_pattern (hr : IsWallRefinement h₁ h₂ I M)
    (hJ₂ : 0 ≤ J₂) (hh : ∀ b x, h₁ b x = 0 ∨ J₁ ≤ h₁ b x) (hV : V * patternCut h₁ I X = 0)
    (hv0 : 0 ≤ v) (hv : HasEnergyColumn h₁ I J₁ X V v) :
    HasEnergyColumn h₂ I J₂ X V (((M : ℝ) ^ X.card) ^ 2 * v) := by
  classical
  have h1 : HasColumn (energyLabel h₁ I X) 1 V fun l ↦
      if l = 0 then 0 else v * max (labelEnergy l) J₁ := fun l F ↦ by
    dsimp only
    split_ifs with hl
    · subst hl
      refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
      rw [mul_assoc]
      change _ * ‖_ * (V * patternCut h₁ I X)‖ = 0
      rw [hV, mul_zero, norm_zero, mul_zero]
    · exact hv l F
  refine (hr.hasColumn h1 (w' := fun l ↦ v * max (labelEnergy l) J₂) (fun x ↦ ?_) fun l ↦
    mul_nonneg hv0 (hJ₂.trans (le_max_right _ _))).mono fun l ↦ le_of_eq (by ring)
  split_ifs with hl
  · exact mul_nonneg hv0 (hJ₂.trans (le_max_right _ _))
  · refine mul_le_mul_of_nonneg_left ?_ hv0
    have h2 := (labelEnergy_zero_or_le (I := I) (X := X) hh x).resolve_left hl
    rw [max_eq_left h2]
    exact (hr.labelEnergy_le x).trans (le_max_left _ _)

/-- **Operators with a bound that does not contain the energy** are measured with the new unit. -/
theorem IsWallRefinement.hasEnergyColumn_of_const (hr : IsWallRefinement h₁ h₂ I M) (hJ₂ : 0 < J₂)
    (hr0 : 0 ≤ r) (hv : HasColumn (energyLabel h₁ I X) 1 V fun _ ↦ r) :
    HasEnergyColumn h₂ I J₂ X V (((M : ℝ) ^ X.card) ^ 2 * (r / J₂)) := by
  refine (hr.hasColumn hv (w' := fun l ↦ r / J₂ * max (labelEnergy l) J₂) (fun x ↦ ?_) fun l ↦
    mul_nonneg (div_nonneg hr0 hJ₂.le) (hJ₂.le.trans (le_max_right _ _))).mono
      fun l ↦ le_of_eq (by ring)
  calc r = r / J₂ * J₂ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr0 hJ₂.le)

omit [Fintype B] in
/-- The columns of an operator between the states without energy. -/
theorem hasColumn_of_pattern {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : patternPart h₁ I X A = A) (hr : ‖A‖ ≤ r) :
    HasColumn (energyLabel h₁ I X) 1 A fun _ ↦ r := by
  classical
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
  intro l F
  have h1 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h₁ I X) k * A *
      labelCut (energyLabel h₁ I X) l‖ ≤ if k = 0 then r else 0 := fun k ↦ by
    rw [Pi.one_apply, one_mul]
    split_ifs with hk
    · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_labelCut_le _)).trans ((norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (norm_labelCut_le _)).trans hr)))
    · rw [← hA, patternPart, ← mul_assoc, ← mul_assoc]
      change ‖labelCut _ k * labelCut _ 0 * _ * _ * _‖ ≤ 0
      rw [labelCut_mul_of_ne hk, zero_mul, zero_mul, zero_mul, norm_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, hr0]

variable [Fintype 𝔼] {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T D L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k ℓ d : Finset 𝔼 → ℝ}
  {c a u l₁ d₁ : ℝ}

/-- The size of the converted terms. -/
def convertedSize (M : ℕ) (J₁ J₂ : ℝ) (τ k ℓ d : Finset 𝔼 → ℝ) (X : Finset 𝔼) : ℝ :=
  ((M : ℝ) ^ X.card) ^ 2 *
    (τ X + 2 * (k X * J₁ / J₂) + ℓ X * J₁ / J₂ + d X / J₁)

omit [DecidableEq 𝔼] in
/-- **The weight of the converted terms**: `2 log M` of the exponential weight is lost. -/
theorem hasWeight_convertedSize [DecidableEq 𝔼] (hM : 0 < M) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hτ : HasWeight c τ a) (hk : HasWeight c k u) (hℓ : HasWeight c ℓ l₁) (hd : HasWeight c d d₁) :
    HasWeight (c - 2 * Real.log M) (convertedSize M J₁ J₂ τ k ℓ d)
      (a + 2 * u * J₁ / J₂ + l₁ * J₁ / J₂ + d₁ / J₁) := fun e ↦ by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := (((hτ.add (hk.const_mul (r := 2 * J₁ / J₂) (by positivity))).add
    (hℓ.const_mul (r := J₁ / J₂) (by positivity))).add
      (hd.const_mul (r := J₁⁻¹) (by positivity))) e
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h1.trans (le_of_eq ?_))
  · have h2 : Real.exp ((c - 2 * Real.log M) * X.card) * ((M : ℝ) ^ X.card) ^ 2 =
        Real.exp (c * X.card) := by
      have h3 : ((M : ℝ) ^ X.card) ^ 2 = Real.exp (2 * Real.log M * X.card) := by
        rw [show 2 * Real.log M * X.card = ((X.card * 2 : ℕ) : ℝ) * Real.log M by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_log hM0, pow_mul]
      rw [h3, ← Real.exp_add]
      ring_nf
    rw [convertedSize, ← mul_assoc, h2]
    ring
  · ring

/-- **The conversion**: the terms of a stage without the diagonal operators `D_X` of the second
order, relative to the energies `h²`. -/
theorem IsFluxStage.convert (hs : IsFluxStage h₁ I J₁ 𝒞 c a u T τ k)
    (hr : IsWallRefinement h₁ h₂ I M) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (hh : ∀ b x, h₁ b x = 0 ∨ J₁ ≤ h₁ b x) (hD : ∀ X, D X ∈ 𝒞 X)
    (hDP : ∀ X, Commute (D X) (patternCut h₁ I X))
    (hd0 : ∀ X, 0 ≤ d X) (hd : ∀ X, HasColumn (energyLabel h₁ I X) 1 (D X) fun _ ↦ d X)
    (hL : ∀ X, patternPart h₁ I X (T X) = D X * patternCut h₁ I X + L X) (hℓ0 : ∀ X, 0 ≤ ℓ X)
    (hℓ : ∀ X, ‖L X‖ ≤ ℓ X * J₁) :
    IsBoundedFamily h₂ I J₂ 𝒞 (fun X ↦ T X - D X) (convertedSize M J₁ J₂ τ k ℓ d) := by
  classical
  have hM0 : ∀ X : Finset 𝔼, 0 ≤ ((M : ℝ) ^ X.card) ^ 2 := fun X ↦ sq_nonneg _
  have hk0 := hs.creator_nonneg
  have hτ0 := hs.bounded.nonneg
  refine ⟨fun X ↦ Submodule.sub_mem _ (hs.bounded.mem X) (hD X), fun X ↦ mul_nonneg (hM0 X)
    (add_nonneg (add_nonneg (add_nonneg (hτ0 X) (mul_nonneg zero_le_two (div_nonneg
      (mul_nonneg (hk0 X) hJ₁.le) hJ₂.le))) (div_nonneg (mul_nonneg (hℓ0 X) hJ₁.le) hJ₂.le))
        (div_nonneg (hd0 X) hJ₁.le)), fun X ↦ ?_⟩
  set P := patternCut h₁ I X with hP
  have hPP : P * P = P := patternCut_mul_self
  -- the parts
  have hsplit : T X - D X = excitedPart h₁ I X (T X) + (creatorPart h₁ I X (T X) +
      star (creatorPart h₁ I X (T X))) + L X + (D X * P - D X) := by
    have h1 := parts_add (h := h₁) (I := I) (X := X) (hs.isSelfAdjoint X)
    rw [hL X] at h1
    conv_lhs => rw [← h1]
    abel
  have hLP : patternPart h₁ I X (L X) = L X := by
    have h1 : L X = patternPart h₁ I X (T X) - D X * P := by rw [hL X, add_sub_cancel_left]
    have h2 : P * (D X * P) * P = D X * P := by
      rw [mul_assoc, mul_assoc, hPP, ← mul_assoc, ← (hDP X).eq, mul_assoc, hPP]
    rw [h1]
    simp only [patternPart, mul_sub, sub_mul]
    rw [h2]
    congr 1
    rw [mul_assoc, mul_assoc, hPP, ← mul_assoc, ← mul_assoc]
    change P * P * _ * P = _
    rw [hPP]
  have h1 := hr.hasEnergyColumn_of_mul_pattern (J₂ := J₂) hJ₂.le hh
    (excitedPart_mul_patternCut (T := T X)) (hτ0 X)
      (hasEnergyColumn_excitedPart hJ₁.le (hτ0 X) (hs.bounded.column X))
  have hkJ : 0 ≤ k X * J₁ := mul_nonneg (hk0 X) hJ₁.le
  have h2 := hr.hasEnergyColumn_of_const hJ₂ hkJ (hs.creator_column X)
  have h3 := hr.hasEnergyColumn_of_const hJ₂ hkJ ((hasColumn_star
    (creatorPart_mul_patternCut (h := h₁) (I := I) (X := X) (T := T X)) hkJ (g := 1) zero_le_one
      (hs.creator_column X)).mono fun _ ↦ le_of_eq (one_mul _))
  have h4 := hr.hasEnergyColumn_of_const hJ₂ (mul_nonneg (hℓ0 X) hJ₁.le)
    (hasColumn_of_pattern hLP (hℓ X))
  have h5 : HasEnergyColumn h₂ I J₂ X (D X * P - D X) (((M : ℝ) ^ X.card) ^ 2 * (d X / J₁)) := by
    refine hr.hasEnergyColumn_of_mul_pattern hJ₂.le hh
      (by rw [sub_mul, mul_assoc]; change D X * (P * P) - D X * P = 0; rw [hPP, sub_self])
      (div_nonneg (hd0 X) hJ₁.le) fun l F ↦ ?_
    have h6 : d X ≤ d X / J₁ * max (labelEnergy l) J₁ := by
      calc d X = d X / J₁ * J₁ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg (hd0 X) hJ₁.le)
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) ((hd X l F).trans h6)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_one
    by_cases hl : l = 0
    · subst hl
      have h7 : (D X * P - D X) * labelCut (energyLabel h₁ I X) 0 = 0 := by
        change (D X * P - D X) * P = 0
        rw [sub_mul, mul_assoc, hPP, sub_self]
      rw [mul_assoc, h7, mul_zero, norm_zero]
      exact norm_nonneg _
    · have h7 : (D X * P - D X) * labelCut (energyLabel h₁ I X) l =
          -(D X * labelCut (energyLabel h₁ I X) l) := by
        have h8 : P * labelCut (energyLabel h₁ I X) l = 0 := labelCut_mul_of_ne (Ne.symm hl)
        rw [sub_mul, mul_assoc, h8, mul_zero, zero_sub]
      rw [mul_assoc, h7, mul_neg, norm_neg, mul_assoc]
  change HasEnergyColumn h₂ I J₂ X (T X - D X) _
  rw [hsplit]
  refine (HasColumn.add (HasColumn.add (HasColumn.add h1 (HasColumn.add h2 h3
    fun _ ↦ zero_le_one) fun _ ↦ zero_le_one) h4 fun _ ↦ zero_le_one) h5
      fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq ?_
  rw [convertedSize]
  ring

end PatternGap

end LGT

end
