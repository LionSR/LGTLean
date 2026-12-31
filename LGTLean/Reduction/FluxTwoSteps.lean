/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxStepFourth

/-!
# The effective operator to the fourth order

Let `H = H₀ + ∑_X T_X` with local self-adjoint terms of size `a` relative to the energies
`h_b ∈ {0} ∪ [J, ∞)`, with `P_X T_X P_X = 0` for the projections `P_X` onto the states without
energy inside `X`. The low space can be degenerate, and `H₀` can be unbounded. Two local
Schrieffer–Wolff steps, with a total loss `4 δ` of the exponential weight, transform `H` to
`H₀ + ∑_X T'_X` (`LGT.PatternGap.exists_effective_fourth`) with

* `T'` of size `6 a`, and the part of `T'` that creates energy of size `9 · 10⁴ (a / δ)² a`, the
  third order;
* `P_X T'_X P_X = P_X F_X P_X + L_X`, where `L` has the size `2 · 10⁹ (a / δ)⁴ a`, the fifth order,
  and `F` is explicit (`LGT.PatternGap.effectiveTerms`): with the creators `K` of the first step,
  the other terms `R`, the generator `S` and `A = [S, R] + ½ [S, K]`,

  `F = ½ [S, K] + ½ ad_S² R + ⅓ ad_S² K + ⅙ ad_S³ R + ⅛ ad_S³ K + ½ [S_A, K_A]`,

  where `S_A` and `K_A` are the generator and the creators of the family `A`.

The commutators `[S, R]` of the first step and of the second one have no elements between states
without energy (`LGT.PatternGap.patternPart_commFamily_diagonalPair`): a local operator between the
states without energy inside a set changes no other energy.

All bounds are uniform in the number of sites.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {S T V W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ : Finset 𝔼 → ℝ} {c a b δ : ℝ}

/-! ### Commutators with the terms that create no energy -/

omit [Fintype 𝔼] [Fintype B] in
theorem patternCut_ketL2 (X : Finset 𝔼) (y : 𝔼 → κ) [Decidable (energyLabel h I X y = 0)] :
    patternCut h I X (ketL2 y) = if energyLabel h I X y = 0 then ketL2 y else 0 := by
  classical
  refine lp.ext (funext fun z ↦ ?_)
  rw [patternCut, labelCut_apply]
  by_cases hz : z = y
  · subst hz
    split_ifs <;> simp
  · have h1 : (ketL2 y : ConfigL2 𝔼 κ) z = 0 := by rw [ketL2_apply]; simp [hz]
    split_ifs <;> simp [h1]

omit [Fintype 𝔼] [Fintype B] in
/-- A configuration on which every term vanishes is kept by every cut. -/
theorem patternCut_ketL2_of_forall {p : 𝔼 → κ} (hp : ∀ b, h b p = 0) (X : Finset 𝔼) :
    patternCut h I X (ketL2 p) = ketL2 p := by
  classical
  rw [patternCut_ketL2, ite_eq_left]
  funext b
  simp [energyLabel, hp b]

omit [Fintype 𝔼] [Fintype B] in
/-- **A local operator between the states without energy inside `X`** commutes with the projections
onto the states without energy inside the larger sets. -/
theorem commute_patternPart_patternCut {X Z : Finset 𝔼} (hXZ : X ⊆ Z)
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : IsAdmissible h I X A) :
    patternPart h I X A * patternCut h I Z = patternCut h I Z * patternPart h I X A := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  change patternPart h I X A (patternCut h I Z (ketL2 y)) x =
    labelCut (energyLabel h I Z) 0 (patternPart h I X A (ketL2 y)) x
  rw [patternCut_ketL2, labelCut_apply]
  have h1 : patternPart h I X A (ketL2 y) x =
      if energyLabel h I X y = 0 ∧ energyLabel h I X x = 0 then A (ketL2 y) x else 0 := by
    change labelCut (energyLabel h I X) 0 (A (patternCut h I X (ketL2 y))) x = _
    rw [labelCut_apply, patternCut_ketL2]
    by_cases hy : energyLabel h I X y = 0 <;> by_cases hx : energyLabel h I X x = 0 <;>
      simp [hx, hy]
  by_cases h0 : patternPart h I X A (ketL2 y) x = 0
  · rw [h0, ite_self]
    split_ifs
    exacts [h0, by simp]
  · have h2 : (energyLabel h I X y = 0 ∧ energyLabel h I X x = 0) ∧ A (ketL2 y) x ≠ 0 := by
      rw [h1] at h0
      by_cases h3 : energyLabel h I X y = 0 ∧ energyLabel h I X x = 0
      · exact ⟨h3, by rwa [ite_eq_left h3] at h0⟩
      · exact absurd (ite_eq_right h3) h0
    have h3 : energyLabel h I Z x = energyLabel h I Z y := funext fun b ↦ by
      by_cases hb : I b ⊆ X
      · have h4 := congrFun h2.1.1 b
        have h5 := congrFun h2.1.2 b
        simp only [energyLabel, hb, ite_true] at h4 h5
        simp only [energyLabel, hb.trans hXZ, ite_true]
        rw [h4, h5]
      · simp only [energyLabel, hA b hb x y h2.2]
    rw [h3]
    split_ifs
    exacts [rfl, by simp]

omit [Fintype 𝔼] [Fintype B] in
/-- The states without energy inside a set have none inside its subsets. -/
theorem patternCut_mul_of_subset {X Z : Finset 𝔼} (hXZ : X ⊆ Z) :
    patternCut h I Z * patternCut h I X = patternCut h I Z := by
  have h1 := congrArg star (patternCut_mul_patternCut (h := h) (I := I) hXZ)
  rwa [star_mul, star_patternCut, star_patternCut] at h1

omit [Fintype B] in
theorem commFamily_add_right (Z : Finset 𝔼) :
    commFamily S (fun X ↦ V X + W X) Z = commFamily S V Z + commFamily S W Z := by
  simp only [commFamily, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [mul_add, add_mul]; abel
  · rw [add_zero]

omit [Fintype B] in
theorem commFamily_add_left (Z : Finset 𝔼) :
    commFamily (fun X ↦ V X + W X) S Z = commFamily V S Z + commFamily W S Z := by
  simp only [commFamily, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [mul_add, add_mul]; abel
  · rw [add_zero]

omit [Fintype B] in
/-- A commutator family has no term on the empty set. -/
theorem commFamily_empty : commFamily S V ∅ = 0 :=
  Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ite_eq_right fun h1 ↦ by
    have h2 : X = ∅ := (Finset.union_eq_empty.1 h1.1).1
    simp [h2] at h1

omit [Fintype B] in
/-- **The commutators with the terms that create no energy** have no elements between the states
without energy. -/
theorem patternPart_commFamily_of_commute (hS : ∀ X, patternPart h I X (S X) = 0)
    (hV : ∀ X Z, X ⊆ Z → V X * patternCut h I Z = patternCut h I Z * V X) (Z : Finset 𝔼) :
    patternPart h I Z (commFamily S V Z) = 0 := by
  rw [patternPart, commFamily, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun Y _ ↦ ?_
  split_ifs with hXY
  · have hX : X ⊆ Z := hXY.1 ▸ Finset.subset_union_left
    have hY : Y ⊆ Z := hXY.1 ▸ Finset.subset_union_right
    have h1 : patternCut h I Z * S X * patternCut h I Z = 0 := by
      have h2 := hS X
      rw [patternPart] at h2
      have h3 : patternCut h I Z * (patternCut h I X * S X * patternCut h I X) *
          patternCut h I Z = (patternCut h I Z * patternCut h I X) * S X *
            (patternCut h I X * patternCut h I Z) := by simp only [mul_assoc]
      rw [h2, mul_zero, zero_mul, patternCut_mul_of_subset hX, patternCut_mul_patternCut hX] at h3
      exact h3.symm
    have h3 : patternCut h I Z * (S X * V Y) * patternCut h I Z =
        patternCut h I Z * S X * patternCut h I Z * V Y := by
      simp only [mul_assoc]
      rw [hV Y Z hY]
    have h4 : patternCut h I Z * (V Y * S X) * patternCut h I Z =
        V Y * (patternCut h I Z * S X * patternCut h I Z) := by
      simp only [← mul_assoc]
      rw [hV Y Z hY]
    rw [mul_sub, sub_mul, h3, h4, h1, zero_mul, mul_zero, sub_zero]
  · rw [mul_zero, zero_mul]

/-- The generator has no elements between the states without energy. -/
theorem patternPart_fluxGenerator (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (X : Finset 𝔼) : patternPart h I X (fluxGenerator I hJ hh T X) = 0 := by
  have h1 : patternCut h I X * (invEnergy h I X J hJ hh * creatorPart h I X (T X)) = 0 := by
    rw [← mul_assoc]
    change labelCut _ 0 * invEnergy h I X J hJ hh * _ = 0
    rw [labelCut_mul_invEnergy]
    simp [labelEnergy]
  have h2 := congrArg star h1
  rw [star_mul, star_patternCut, star_zero] at h2
  rw [patternPart, fluxGenerator, mul_sub, sub_mul, h1, zero_mul, mul_assoc, h2, mul_zero, sub_zero]

/-- **The first commutator of a step** has no elements between the states without energy. -/
theorem patternPart_commFamily_diagonalPair (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (hTs : ∀ X, IsSelfAdjoint (T X))
    (X : Finset 𝔼) :
    patternPart h I X (commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T) X) = 0 := by
  have h1 : diagonalPair h I T = fun Y ↦ patternPart h I Y (T Y) + excitedPart h I Y (T Y) :=
    funext fun Y ↦ diagonalPair_eq (hTs Y)
  rw [h1, commFamily_add_right, patternPart_add,
    patternPart_commFamily (fun Y ↦ excitedPart_mul_patternCut)
      (fun Y ↦ patternCut_mul_excitedPart (hTs Y)),
    patternPart_commFamily_of_commute (patternPart_fluxGenerator hJ hh)
      fun Y Z hYZ ↦ commute_patternPart_patternCut hYZ (h𝒞.admissible Y _ (hT Y)), add_zero]

/-! ### The step is linear in the creators -/

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPair_add : creatorPair h I (fun X ↦ V X + W X) =
    fun X ↦ creatorPair h I V X + creatorPair h I W X := funext fun X ↦ by
  simp only [creatorPair, creatorPart_add, star_add]
  abel

omit [Fintype 𝔼] in
theorem fluxGenerator_add (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    fluxGenerator I hJ hh (fun X ↦ V X + W X) =
      fun X ↦ fluxGenerator I hJ hh V X + fluxGenerator I hJ hh W X := funext fun X ↦ by
  simp only [fluxGenerator, creatorPart_add, mul_add, star_add]
  abel

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPair_congr (hVW : ∀ X, creatorPart h I X (V X) = creatorPart h I X (W X)) :
    creatorPair h I V = creatorPair h I W := funext fun X ↦ by
  rw [creatorPair, creatorPair, hVW]

omit [Fintype 𝔼] in
theorem fluxGenerator_congr (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hVW : ∀ X, creatorPart h I X (V X) = creatorPart h I X (W X)) :
    fluxGenerator I hJ hh V = fluxGenerator I hJ hh W := funext fun X ↦ by
  rw [fluxGenerator, fluxGenerator, hVW]

/-! ### Families of a given size -/

/-- The family has the size `a` with the weight `c`, for some bounds of its terms. -/
def HasSize (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c : ℝ)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (a : ℝ) : Prop :=
  ∃ v, IsBoundedFamily h I J 𝒞 V v ∧ HasWeight c v a

theorem HasSize.mono {c' a' : ℝ} (hV : HasSize h I J 𝒞 c V a) (hc : c' ≤ c) (ha : a ≤ a') :
    HasSize h I J 𝒞 c' V a' :=
  let ⟨v, hv, hw⟩ := hV
  ⟨v, hv, hw.mono hv.nonneg hc ha⟩

theorem HasSize.add (hV : HasSize h I J 𝒞 c V a) (hW : HasSize h I J 𝒞 c W b) :
    HasSize h I J 𝒞 c (fun X ↦ V X + W X) (a + b) := by
  obtain ⟨v, hv, hvw⟩ := hV
  obtain ⟨w, hw, hww⟩ := hW
  exact ⟨fun X ↦ v X + w X, ⟨fun X ↦ Submodule.add_mem _ (hv.mem X) (hw.mem X),
    fun X ↦ add_nonneg (hv.nonneg X) (hw.nonneg X), fun X ↦
      (HasColumn.add (hv.column X) (hw.column X) fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (by ring)⟩, hvw.add hww⟩

theorem HasSize.smul (hV : HasSize h I J 𝒞 c V a) (z : ℂ) :
    HasSize h I J 𝒞 c (fun X ↦ z • V X) (‖z‖ * a) := by
  obtain ⟨v, hv, hvw⟩ := hV
  exact ⟨fun X ↦ ‖z‖ * v X, ⟨fun X ↦ Submodule.smul_mem _ _ (hv.mem X),
    fun X ↦ mul_nonneg (norm_nonneg _) (hv.nonneg X), fun X ↦
      (HasColumn.smul (hv.column X) z).mono fun l ↦ le_of_eq (by ring)⟩,
    hvw.const_mul (norm_nonneg _)⟩

/-- **The commutators of the generator of one family with the creators of another one.** -/
theorem HasSize.comm (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hV : HasSize h I J 𝒞 c V a)
    (hW : HasSize h I J 𝒞 c W b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (hc : δ ≤ c) :
    HasSize h I J 𝒞 (c - δ) (commFamily (fluxGenerator I hJ hh V) (creatorPair h I W))
      (48 * (a * b / δ)) := by
  obtain ⟨v, hv, hvw⟩ := hV
  obtain ⟨w, hw, hww⟩ := hW
  have hKb : IsBoundedFamily h I J 𝒞 (creatorPair h I W) fun X ↦ 2 * w X :=
    ⟨creatorPair_mem h𝒞 hw.mem, fun X ↦ mul_nonneg zero_le_two (hw.nonneg X), fun X ↦ by
      have h0 := hasColumn_creatorPart hJ.le (hw.column X)
      have h1 := hasColumn_star (creatorPart_mul_patternCut (h := h) (I := I) (X := X) (T := W X))
        (mul_nonneg (hw.nonneg X) hJ.le) (g := 1) zero_le_one h0
      refine (HasColumn.add h0 h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
      rw [Pi.one_apply, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hw.nonneg X)]⟩
  have ho0 : ∀ X, 0 ≤ 2 * v X := fun X ↦ mul_nonneg zero_le_two (hv.nonneg X)
  have h2 := hKb.comm h𝒞.toIsLocalSpace hJ (fluxGenerator_mem h𝒞 hJ hh hv.mem) ho0
    fun X ↦ hasRaise_fluxGenerator h𝒞 hJ hh hv.mem (hasColumn_creatorPart hJ.le (hv.column X))
  have h3 := (hasWeight_commSize (by linarith) hδ ho0 hKb.nonneg (hvw.const_mul zero_le_two)
    (hww.const_mul zero_le_two) (by positivity) (by positivity)).const_mul (r := 6) (by norm_num)
  exact ⟨_, h2, h3.mono h2.nonneg le_rfl (le_of_eq (by ring))⟩

/-! ### The effective operator -/

/-- The terms of the second order after the first step. -/
def secondTerms (I : B → Finset 𝔼) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  commFamily (fluxGenerator I hJ hh T) (diagonalPair h I T) X +
    (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X

/-- **The terms of the effective operator** up to the fourth order. Between the states without
energy they are the effective operator, see `LGT.PatternGap.exists_effective_fourth`. -/
def effectiveTerms (I : B → Finset 𝔼) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X +
    ((2⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[2] (diagonalPair h I T) X +
      (3⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[2] (creatorPair h I T) X) +
    ((6⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (diagonalPair h I T) X +
      (8⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (creatorPair h I T) X) +
    (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh (secondTerms I hJ hh T))
      (creatorPair h I (secondTerms I hJ hh T)) X

theorem commFamily_iterate_empty (n : ℕ) : (commFamily S)^[n + 1] V ∅ = 0 := by
  rw [Function.iterate_succ_apply']
  exact commFamily_empty

theorem effectiveTerms_empty (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    effectiveTerms I hJ hh T ∅ = 0 := by
  simp only [effectiveTerms, commFamily_iterate_empty, commFamily_empty, smul_zero, add_zero]

/-- A series of commutator families vanishes on the empty set. -/
theorem eq_zero_of_hasSum_empty {y z : ℕ → ℂ} {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hQ : HasSum (fun n : ℕ ↦ y n • (commFamily S)^[n + 1] V ∅ +
      z n • (commFamily S)^[n + 1] W ∅) Q) : Q = 0 := by
  simp only [commFamily_iterate_empty, smul_zero, add_zero] at hQ
  exact hQ.unique hasSum_zero

omit [Fintype 𝔼] [Fintype B] in
theorem patternPart_smul (X : Finset 𝔼) (z : ℂ) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    patternPart h I X (z • A) = z • patternPart h I X A := by
  rw [patternPart, mul_smul_comm, smul_mul_assoc]; rfl

/-- **The second step to the fourth order**, algebra: the creators of the second order and those of
higher order `W`. -/
theorem commFamily_creators_add (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hT : ∀ X, creatorPart h I X (T X) = creatorPart h I X (V X + W X)) (X : Finset 𝔼) :
    commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X =
      commFamily (fluxGenerator I hJ hh V) (creatorPair h I V) X +
        (commFamily (fluxGenerator I hJ hh V) (creatorPair h I W) X +
          (commFamily (fluxGenerator I hJ hh W) (creatorPair h I V) X +
            commFamily (fluxGenerator I hJ hh W) (creatorPair h I W) X)) := by
  rw [fluxGenerator_congr hJ hh (V := T) (W := fun X ↦ V X + W X) hT,
    creatorPair_congr (V := T) (W := fun X ↦ V X + W X) hT, fluxGenerator_add, creatorPair_add,
    commFamily_add_left, commFamily_add_right, commFamily_add_right]
  abel

/-- **The effective operator to the fourth order above a degenerate low space.** Two local
Schrieffer–Wolff steps transform `H₀ + ∑_X T_X` to `H₀ + ∑_X T'_X`, whose creators have the third
order, and whose terms between the states without energy are those of
`LGT.PatternGap.effectiveTerms` up to the fifth order. The new terms have every property of the
families that the operations of a step preserve (`LGT.PatternGap.IsStepStable`), and the unitary
operator is nearly local (`LGT.PatternGap.IsNearlyLocal`). -/
theorem exists_effective_fourth (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : IsBoundedFamily h I J 𝒞 T τ)
    (hTs : ∀ X, IsSelfAdjoint (T X)) (hTP : ∀ X, patternPart h I X (T X) = 0) (hT₀ : T ∅ = 0)
    (hτw : HasWeight c τ a) (ha0 : 0 ≤ a) (hδ : 0 < δ) (ha : a ≤ δ / 400) (hc : 4 * δ ≤ c) :
    ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      (T' L : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (τ' k ℓ : Finset 𝔼 → ℝ),
      IsFluxStage h I J 𝒞 (c - 4 * δ) (6 * a) (9 * 10 ^ 4 * (a / δ) ^ 2 * a) T' τ' k ∧ T' ∅ = 0 ∧
      (∀ X, patternPart h I X (T' X) =
        patternPart h I X (effectiveTerms I hJ hh T X) + L X) ∧
      (∀ X, 0 ≤ ℓ X) ∧ (∀ X, ‖L X‖ ≤ ℓ X * J) ∧
      HasWeight (c - 4 * δ) ℓ (2 * 10 ^ 9 * (a / δ) ^ 4 * a) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, T X) (∑ X, T' X) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ F, A ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      (∀ 𝓕 : (Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) → Prop,
        IsStepStable h I hJ hh 𝓕 → 𝓕 T → 𝓕 T') ∧ IsNearlyLocal 𝒞 (6 * a) U := by
  set r := a / δ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 400 := by rw [hr, div_le_iff₀ hδ]; linarith
  have har : a = r * δ := by rw [hr]; field_simp
  have hra : r * a ≤ a / 400 := by nlinarith
  have hrra : 0 ≤ r * a := by positivity
  -- the first step
  have hs : IsFluxStage h I J 𝒞 c a a T τ τ :=
    ⟨hT, hTs, hT.nonneg, fun X ↦ hasColumn_creatorPart hJ.le (hT.column X), hτw, hτw⟩
  obtain ⟨U, Q₀, q₀, α, hQ₀, hQ₀w, hA, hAw, hs₁, hU, hF, -, hN, -, -, hser⟩ :=
    hs.exists_next h𝒞 hJ hh hδ (by linarith) ha0 le_rfl ha
  obtain ⟨Q₁, q₁, hQ₁, -, hQ₁w, hQ₁e⟩ := exists_remainder_fourth h𝒞 hJ hh hT hTs hs.creator_nonneg
    hs.creator_column hτw hτw hδ (by linarith) ha0 le_rfl ha hser
  rw [← hr] at hQ₀w hAw hs₁ hQ₁w
  set T₁ := fun X ↦ diagonalPair h I T X + fluxTerms I hJ hh T Q₀ X with hT₁
  set A := secondTerms I hJ hh T with hAdef
  have hfl : ∀ X, fluxTerms I hJ hh T Q₀ X = A X + Q₀ X := fun X ↦ rfl
  have hu1 : 150 * r * a ≤ δ / 400 := by
    calc 150 * r * a = 150 * (r * a) := by ring
      _ ≤ 150 * (a / 400) := by gcongr
      _ ≤ δ / 400 := by linarith
  -- the second step
  obtain ⟨U', Q₂, q₂, α', hQ₂, hQ₂w, hA', hA'w, hs₂, hU', hF', -, hN', -, -, hser'⟩ :=
    hs₁.exists_next h𝒞 hJ hh hδ (by linarith) (by positivity) (by nlinarith) hu1
  -- the sizes of the terms of the second order and of the rest
  have hQ₀z : HasSize h I J 𝒞 (c - 2 * δ) Q₀ (16000 * r ^ 2 * a) := ⟨q₀, hQ₀, hQ₀w⟩
  have hAz : HasSize h I J 𝒞 (c - 2 * δ) A (190 * r * a) := by
    have h1 := (HasSize.add ⟨α, hA, hAw⟩ (hQ₀z.smul (-1))).mono le_rfl
      (show 150 * r * a + ‖(-1 : ℂ)‖ * (16000 * r ^ 2 * a) ≤ 190 * r * a by
        rw [norm_neg, norm_one]
        nlinarith [mul_le_mul_of_nonneg_right hr1 hrra])
    refine cast (congrArg (fun V ↦ HasSize h I J 𝒞 (c - 2 * δ) V _) (funext fun X ↦ ?_)) h1
    rw [hfl X, neg_one_smul]
    abel
  have hcr : ∀ X, creatorPart h I X (T₁ X) = creatorPart h I X (A X + Q₀ X) := fun X ↦ by
    rw [hT₁, creatorPart_add, creatorPart_diagonalPair (hTs X), zero_add, hfl]
  have hp0 : 0 ≤ 190 * r * a := by positivity
  have hq0 : 0 ≤ 16000 * r ^ 2 * a := by positivity
  have hc' : δ ≤ c - 2 * δ := by linarith
  have hE := ((hAz.comm h𝒞 hJ hh hQ₀z hp0 hq0 hδ hc').add
    ((hQ₀z.comm h𝒞 hJ hh hAz hq0 hp0 hδ hc').add
      (hQ₀z.comm h𝒞 hJ hh hQ₀z hq0 hq0 hδ hc'))).smul (2⁻¹ : ℂ)
  set E := fun X ↦ (2⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh A) (creatorPair h I Q₀) X +
    (commFamily (fluxGenerator I hJ hh Q₀) (creatorPair h I A) X +
      commFamily (fluxGenerator I hJ hh Q₀) (creatorPair h I Q₀) X)) with hEdef
  have hEz : HasSize h I J 𝒞 (c - 4 * δ) E (2 * 10 ^ 8 * r ^ 4 * a) := by
    refine hE.mono (by linarith) ?_
    rw [norm_inv, Complex.norm_ofNat]
    have h1 : (2 : ℝ)⁻¹ * (48 * (190 * r * a * (16000 * r ^ 2 * a) / δ) +
        (48 * (16000 * r ^ 2 * a * (190 * r * a) / δ) +
          48 * (16000 * r ^ 2 * a * (16000 * r ^ 2 * a) / δ))) =
        r ^ 4 * a * (145920000 + 6144000000 * r) := by
      rw [har]; field_simp; ring
    rw [h1]
    have h2 : 0 ≤ r ^ 4 * a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr1 h2]
  obtain ⟨w, hw, hww⟩ := (HasSize.mono ⟨q₁, hQ₁, hQ₁w⟩ (by linarith : c - 4 * δ ≤ c - 3 * δ)
    le_rfl).add (hEz.add (HasSize.mono ⟨q₂, hQ₂, hQ₂w⟩ (by linarith : c - 4 * δ ≤ _) le_rfl))
  have hT₁P : ∀ X, patternPart h I X (T₁ X) =
      patternPart h I X (stepTerms (fluxGenerator I hJ hh T) (diagonalPair h I T)
        (creatorPair h I T) X) + patternPart h I X (Q₁ X) := fun X ↦ by
    rw [hT₁, patternPart_add, patternPart_diagonalPair (hTs X), hTP, zero_add, hQ₁e X,
      patternPart_add]
  have hfirst : ∀ X, patternPart h I X (commFamily (fluxGenerator I hJ hh T)
      (diagonalPair h I T) X) = 0 :=
    patternPart_commFamily_diagonalPair h𝒞 hJ hh hT.mem hTs
  have hsecond : ∀ X, patternPart h I X (commFamily (fluxGenerator I hJ hh T₁)
      (diagonalPair h I T₁) X) = 0 :=
    patternPart_commFamily_diagonalPair h𝒞 hJ hh hs₁.bounded.mem hs₁.isSelfAdjoint
  have hud : 150 * r * a / δ = 150 * r ^ 2 := by rw [har]; field_simp
  have ha₁ : a + 2 * a + 150 * r * a ≤ 4 * a := by nlinarith
  have hr2 : r ^ 2 ≤ 1 / 160000 := by nlinarith
  have hthird : 150 * (150 * r * a / δ) * (a + 2 * a + 150 * r * a) ≤ 9 * 10 ^ 4 * r ^ 2 * a := by
    rw [hud]
    calc _ ≤ 150 * (150 * r ^ 2) * (4 * a) := mul_le_mul_of_nonneg_left ha₁ (by positivity)
      _ = _ := by ring
  have hempty : ∀ {V Q : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, V ∅ = 0 → Q ∅ = 0 →
      diagonalPair h I V ∅ + fluxTerms I hJ hh V Q ∅ = 0 := fun {V Q} hV hQ ↦ by
    rw [fluxTerms, hQ, commFamily_empty, commFamily_empty, diagonalPair, creatorPair, hV]
    simp [creatorPart]
  refine ⟨U' * U, _, fun X ↦ patternPart h I X (Q₁ X + (E X + Q₂ X)), _, α', w,
    ⟨hs₂.bounded, hs₂.isSelfAdjoint, hs₂.creator_nonneg, hs₂.creator_column,
      (hs₂.weight.mono hs₂.bounded.nonneg (by linarith) ?_),
      (hs₂.creator_weight.mono hs₂.creator_nonneg (by linarith) ?_)⟩,
    hempty (hempty hT₀ (eq_zero_of_hasSum_empty (hser ∅))) (eq_zero_of_hasSum_empty (hser' ∅)),
    fun X ↦ ?_, hw.nonneg, fun X ↦ norm_patternPart_le hJ.le (hw.column X),
    hww.mono hw.nonneg le_rfl ?_, hU.trans hU',
    fun F hFc hF₀ ψ hψ ↦ hF' F hFc hF₀ _ (hF F hFc hF₀ ψ hψ),
    fun 𝓕 h𝓕 hT𝓕 ↦ h𝓕.next (h𝓕.next hT𝓕 hser) hser',
    (hN'.mul hN (norm_le_one_of_mem_unitary hU.mem_unitary)
      (norm_le_one_of_mem_unitary hU'.mem_unitary)).mono (by nlinarith)⟩
  · nlinarith [mul_le_mul_of_nonneg_right hr2 ha0]
  · exact hthird
  · rw [patternPart_add, patternPart_diagonalPair (hs₁.isSelfAdjoint X), hT₁P, fluxTerms,
      patternPart_add, patternPart_add, hsecond, zero_add, commFamily_creators_add hJ hh hcr,
      stepTerms, effectiveTerms, hEdef]
    simp only [patternPart_add, patternPart_smul, smul_add, hfirst, zero_add]
    abel
  · rw [hud]
    have h1 : 16000 * (150 * r ^ 2) ^ 2 * (a + 2 * a + 150 * r * a) ≤
        16000 * (150 * r ^ 2) ^ 2 * (4 * a) := mul_le_mul_of_nonneg_left ha₁ (by positivity)
    have h2 : 0 ≤ r ^ 4 * a := by positivity
    nlinarith

end PatternGap

end LGT

end
