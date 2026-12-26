/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyObservable

/-!
# The step of the block-diagonalization above patterns, with bounds

A stage (`LGT.PatternGap.IsStage`) is a pair of families: `V_X`, which vanish on the patterns, of
size `A`, and creators `K_X` of size `u`. The step `LGT.PatternGap.IsStage.exists_next` conjugates
`H₀ + ∑_X (V_X + K_X + K_X^*)` with a unitary operator. Up to a constant and a remainder the result
is a stage with the sizes `A + 100 u / δ²` and `4800 u² / δ²`, for a loss `3 δ` of the exponential
weight.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-- `U (d + A) = (d + A') U` on the domain of the energy `d`, which `U` preserves. -/
def IsConjugate {X : Type*} (d : X → ℝ) (U A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop :=
  ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) →
    ∀ x, (U φ + U (A ψ)) x = d x * (U ψ) x + (A' (U ψ)) x

/-- `U` transforms `d + A` to `d + A'` and its inverse preserves the domain of `d`. -/
structure IsEquivalent {X : Type*} (d : X → ℝ) (U A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop where
  /-- `U` is unitary. -/
  mem_unitary : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
  /-- The transformation. -/
  isConjugate : IsConjugate d U A A'
  /-- The inverse preserves the domain. -/
  exists_star : ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) →
    ∃ φ' : ℓ²(X, ℂ), ∀ x, φ' x = d x * (star U ψ) x

theorem HasEnergyCommutator.sum {X ι : Type*} {d : X → ℝ} {S G : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (s : Finset ι) (h : ∀ i ∈ s, HasEnergyCommutator d (S i) (G i)) :
    HasEnergyCommutator d (∑ i ∈ s, S i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ψ φ _ x
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u : ℝ}

omit [Fintype B] in
/-- The weight with the number of the sites. -/
theorem HasWeight.one_add_card_mul {c a δ : ℝ} {v : Finset 𝔼 → ℝ} (h : HasWeight c v a)
    (hv : ∀ X, 0 ≤ v X) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 ≤ a) :
    HasWeight (c - δ) (fun X ↦ (1 + X.card) * v X) (2 / δ * a) := by
  have h1 := (h.mono hv (by linarith : c - δ ≤ c) le_rfl).add (h.card_mul hv hδ)
  refine fun e ↦ le_trans (le_of_eq ?_) ((h1 e).trans ?_)
  · exact Finset.sum_congr rfl fun X _ ↦ by ring
  · have h2 : a ≤ a / δ := by rw [le_div_iff₀ hδ]; nlinarith
    calc a + a / δ ≤ a / δ + a / δ := by linarith
      _ = _ := by ring

/-- **A stage of the block-diagonalization**: operators `V_X` that vanish on the patterns, and
creators `K_X`. -/
structure IsStage (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c A u : ℝ)
    (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v k : Finset 𝔼 → ℝ) : Prop where
  bounded : IsBoundedFamily h I J 𝒞 V v
  isSelfAdjoint : ∀ X, IsSelfAdjoint (V X)
  mul_pattern : ∀ X, V X * patternCut h I X = 0
  weight : HasWeight c (fun X ↦ (1 + X.card) * v X) A
  creator_mem : ∀ X, K X ∈ 𝒞 X
  creator_mul : ∀ X, K X * patternCut h I X = K X
  mul_creator : ∀ X, patternCut h I X * K X = 0
  creator_nonneg : ∀ X, 0 ≤ k X
  creator_column : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ k X * J
  creator_weight : HasWeight c k u

/-- The solution of the linear equation of a stage, with its series. -/
theorem IsStage.exists_solution (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) (hc0 : 0 ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u) :
    ∃ (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → B → ℝ),
      (∀ X, O X ∈ 𝒞 X) ∧ (∀ X, IsCreator h I X (O X) (t X)) ∧
      (∀ X, patternCut h I X * O X = 0) ∧
      (∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * (J * u)) ∧
      (∀ Z, O Z = invEnergy h I Z J hJ hh * (K Z - linearTerm h I V O Z)) ∧
      (∀ Z, patternCut h I Z * (K Z - linearTerm h I V O Z) = 0) ∧
      ∀ Z, HasSum (fun j ↦ solutionTerm (I := I) hJ hh V K j Z) (O Z) := by
  have hVa : ∀ X, IsAdmissible h I X (V X) := fun X ↦ h𝒞.admissible X _ (hs.bounded.mem X)
  have hPV : ∀ X, patternCut h I X * V X = 0 := fun X ↦ by
    have h1 := congrArg star (hs.mul_pattern X)
    rwa [star_mul, star_patternCut, (hs.isSelfAdjoint X).star_eq, star_zero] at h1
  -- the weights of `v`
  have hv0 := hs.bounded.nonneg
  have hvw : HasWeight c v A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
  have hvw' : HasWeight c (fun X ↦ X.card * v X) A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X]
  have h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, V Y * T * patternCut h I (X ∪ Y) ∈ 𝒞 (X ∪ Y) :=
    fun X Y hXY T hT ↦ by
    refine h𝒞.mul_cut ?_
    rw [Finset.union_comm]
    exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hs.bounded.mem Y) _ hT
  exact exists_linear_solution (V := V) (K := K) (v := v)
    (k := fun X ↦ k X * J) (n := J * u) hc0 hJ hh hI hVa hs.bounded.column hv0 hs.mul_pattern hPV
    hvw hvw' hA0 (by linarith) 𝒞 h𝒞.isClosed h𝒞.admissible
    (fun Z T hT ↦ h𝒞.diagonal_mul Z T hT _ (fun l ↦ ((labelEnergy l)⁻¹ : ℝ))
      fun ψ x ↦ invEnergy_apply hJ hh ψ x) h𝒞V hs.creator_mem hs.creator_mul hs.mul_creator
    hs.creator_column (fun e ↦ by
      have h1 := (hs.creator_weight.const_mul hJ.le) e
      simpa only [mul_comm J] using h1) (by positivity)

/-- The generator of a step from the solution of the linear equation. -/
def stepGenerator (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  O X - star (O X)

variable (h I) in
/-- The terms of the first order of a step. -/
def stepFirst (V O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  commFamily (stepGenerator O) V Z + (linearTerm h I V O Z + star (linearTerm h I V O Z))

/-- The size of the terms of the first order of a step, without the factor `A ≤ 1 / 4`. -/
theorem first_size {A u δ : ℝ} (hA : A ≤ 1 / 4) (hu : 0 ≤ u) (hδ : 0 < δ) :
    56 * (A * (u / δ)) ≤ 14 * u / δ := by
  have h1 : 0 ≤ u / δ := by positivity
  have h2 : 14 * u / δ = 14 * (u / δ) := by ring
  rw [h2]
  nlinarith

/-- **The terms of the first order of a step** for creators `O_X` of the size `r`: they vanish on
the patterns, and their size contains the size `A` of the stage as a factor. The creators need not
solve an equation. -/
theorem IsStage.exists_stepFirst (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : δ ≤ c) (hA0 : 0 ≤ A)
    (hr0 : 0 ≤ r)
    {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {t : Finset 𝔼 → B → ℝ}
    (hOm : ∀ X, O X ∈ 𝒞 X) (hOc : ∀ X, IsCreator h I X (O X) (t X))
    (hPO : ∀ X, patternCut h I X * O X = 0)
    (hOw : ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * (J * r)) :
    ∃ q : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 (stepFirst h I V O) q ∧
      (∀ X, IsSelfAdjoint (stepFirst h I V O X)) ∧
      (∀ X, stepFirst h I V O X * patternCut h I X = 0) ∧
      HasWeight (c - δ) q (56 * (A * (r / δ))) := by
  classical
  have hc0 : 0 ≤ c := by linarith
  have hVa : ∀ X, IsAdmissible h I X (V X) := fun X ↦ h𝒞.admissible X _ (hs.bounded.mem X)
  have hPV : ∀ X, patternCut h I X * V X = 0 := fun X ↦ by
    have h1 := congrArg star (hs.mul_pattern X)
    rwa [star_mul, star_patternCut, (hs.isSelfAdjoint X).star_eq, star_zero] at h1
  -- the weights of `v`
  have hv0 := hs.bounded.nonneg
  have hvw : HasWeight c v A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
  have hvw' : HasWeight c (fun X ↦ X.card * v X) A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X]
  have h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, V Y * T * patternCut h I (X ∪ Y) ∈ 𝒞 (X ∪ Y) :=
    fun X Y hXY T hT ↦ by
    refine h𝒞.mul_cut ?_
    rw [Finset.union_comm]
    exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hs.bounded.mem Y) _ hT
  let L := linearTerm h I V O
  let S := stepGenerator O
  let o : Finset 𝔼 → ℝ := fun X ↦ 2 * ((∑ b, t X b) / J)
  let l : Finset 𝔼 → ℝ := fun X ↦ linearSize I v t X / J
  have ht0 : ∀ X, 0 ≤ ∑ b, t X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ (hOc X).nonneg b
  have ho0 : ∀ X, 0 ≤ o X := fun X ↦ mul_nonneg zero_le_two (div_nonneg (ht0 X) hJ.le)
  have hl0 : ∀ X, 0 ≤ l X := fun X ↦ div_nonneg ((hasColumn_linearTerm hJ hh hVa hs.bounded.column
    hv0 hs.mul_pattern hOc X).nonneg 0) hJ.le
  have hSm : ∀ X, S X ∈ 𝒞 X := fun X ↦
    Submodule.sub_mem _ (hOm X) (h𝒞.star_mem X _ (hOm X))
  have hSs : ∀ X, star (S X) = -S X := fun X ↦ by
    change star (O X - star (O X)) = -(O X - star (O X))
    rw [star_sub, star_star]; abel
  have hSo : ∀ X, HasRaise h I J X (S X) (o X) := fun X ↦ (hOc X).hasRaise (hPO X) hJ hh
  have hLm : ∀ X, L X ∈ 𝒞 X := linearTerm_mem hJ hh hI hVa hs.bounded.column hv0 hs.mul_pattern
    hOc h𝒞V hOm
  have how : HasWeight c o (4 * r) := fun e ↦ by
    have h1 : HasWeight c (fun X ↦ ∑ b, t X b) (2 * (J * r)) := hOw
    have h2 := (h1.const_mul (r := 2 / J) (by positivity)) e
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h2.trans (le_of_eq ?_))
    · simp only [o]; ring
    · field_simp; ring
  have hlw : HasWeight c l (4 * A * r) := fun e ↦ by
    have h1 : HasWeight c (linearSize I v t) ((A + A) * (2 * (J * r))) :=
      sum_linearSize_le hc0 hI hv0 (fun X b ↦ (hOc X).nonneg b) hvw hvw' hOw hA0 (by positivity)
    have h2 := (h1.const_mul (r := J⁻¹) (by positivity)) e
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h2.trans (le_of_eq ?_))
    · simp only [l]; ring
    · field_simp; ring
  -- the terms of first order
  let Q := stepFirst h I V O
  let q : Finset 𝔼 → ℝ := fun Z ↦ 6 * commSize o v Z + 2 * l Z
  -- a creator and its adjoint relative to the energy
  have hcreator : ∀ {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r : ℝ}, 0 ≤ r →
      T * patternCut h I X = T → HasColumn (energyLabel h I X) 1 T (fun _ ↦ r * J) →
        HasEnergyColumn h I J X (T + star T) (2 * r) := by
    intro X T r hr hTP hT
    have h1 := hasColumn_star hTP (mul_nonneg hr hJ.le) (g := 1) zero_le_one hT
    refine (HasColumn.add hT h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
    rw [Pi.one_apply, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) hr]
  have hLcol : ∀ Z, HasEnergyColumn h I J Z (L Z + star (L Z)) (2 * l Z) := fun Z ↦ by
    refine hcreator (hl0 Z) (linearTerm_mul_patternCut V O Z) ?_
    refine (hasColumn_linearTerm hJ hh hVa hs.bounded.column hv0 hs.mul_pattern hOc Z).mono
      fun _ ↦ le_of_eq ?_
    simp only [l]; field_simp
  have hcomm := hs.bounded.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo
  have hq0 : ∀ Z, 0 ≤ q Z := fun Z ↦
    add_nonneg (hcomm.nonneg Z) (mul_nonneg zero_le_two (hl0 Z))
  have hQb : IsBoundedFamily h I J 𝒞 Q q :=
    { mem := fun Z ↦ Submodule.add_mem _ (hcomm.mem Z)
        (Submodule.add_mem _ (hLm Z) (h𝒞.star_mem Z _ (hLm Z)))
      nonneg := hq0
      column := fun Z ↦ (HasColumn.add (hcomm.column Z) (hLcol Z) fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (by ring) }
  have hQs : ∀ Z, IsSelfAdjoint (Q Z) := fun Z ↦
    (isSelfAdjoint_commFamily hSs hs.isSelfAdjoint Z).add (IsSelfAdjoint.add_star_self _)
  have hQP : ∀ Z, Q Z * patternCut h I Z = 0 := by
    intro Z
    have hPmono : ∀ {X : Finset 𝔼}, X ⊆ Z → patternCut h I X * patternCut h I Z =
        patternCut h I Z := fun {X} hXZ ↦ by
      have h1 := patternCut_mul_of_admissible_zero (h := h) (I := I)
        (W := 1 - patternCut h I X) (Y := X) (by rw [mul_sub, mul_one, patternCut_mul_self,
          sub_self]) hXZ
      rw [mul_sub, mul_one, sub_eq_zero] at h1
      have h2 := congrArg star h1
      rw [star_mul, star_patternCut, star_patternCut] at h2
      exact h2.symm
    have hVZ : ∀ {Y : Finset 𝔼}, Y ⊆ Z → V Y * patternCut h I Z = 0 := fun hYZ ↦ by
      rw [← hPmono hYZ, ← mul_assoc, hs.mul_pattern, zero_mul]
    have hOZ : ∀ {X : Finset 𝔼}, X ⊆ Z → star (O X) * patternCut h I Z = 0 := fun {X} hXZ ↦ by
      have h1 := congrArg star (hPO X)
      rw [star_mul, star_patternCut, star_zero] at h1
      rw [← hPmono hXZ, ← mul_assoc, h1, zero_mul]
    have hLZ : star (L Z) * patternCut h I Z = 0 := by
      have h1 := congrArg star (patternCut_mul_linearTerm (h := h) (I := I) hPV O Z)
      rwa [star_mul, star_patternCut, star_zero] at h1
    have h1 : commFamily S V Z * patternCut h I Z = -L Z := by
      simp only [commFamily, L, linearTerm]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hXY : X ∪ Y = Z
      · have hXZ : X ⊆ Z := hXY ▸ Finset.subset_union_left
        have hYZ : Y ⊆ Z := hXY ▸ Finset.subset_union_right
        rw [ite_eq_left hXY]
        by_cases hne : (X ∩ Y).Nonempty
        · rw [ite_eq_left ⟨hXY, hne⟩, sub_mul, mul_assoc, hVZ hYZ, mul_zero, zero_sub]
          change -(V Y * (O X - star (O X)) * _) = _
          rw [mul_assoc, sub_mul, hOZ hXZ, sub_zero, mul_assoc]
        · rw [ite_eq_right fun h0 ↦ hne h0.2, zero_mul,
            ← (h𝒞.commute X Y hne _ (hOm X) _ (hs.bounded.mem Y)).eq, mul_assoc, hVZ hYZ, mul_zero,
            neg_zero]
      · rw [ite_eq_right hXY, ite_eq_right fun h0 ↦ hXY h0.1, zero_mul, neg_zero]
    change (commFamily S V Z + (L Z + star (L Z))) * _ = 0
    rw [add_mul, add_mul, h1, hLZ, linearTerm_mul_patternCut]
    change -L Z + (L Z + 0) = 0
    rw [add_zero, neg_add_cancel]
  refine ⟨q, hQb, hQs, hQP, fun e ↦ ?_⟩
  have h1 := ((hasWeight_commSize (c := c) (by linarith) hδ ho0 hv0 how hvw (by positivity)
    hA0).const_mul (r := 6) (by norm_num)).add ((hlw.mono hl0 (by linarith : c - δ ≤ c)
      le_rfl).const_mul (r := 2) (by norm_num))
  refine (h1 e).trans ?_
  have h2 : r ≤ r / δ := by rw [le_div_iff₀ hδ]; nlinarith
  have h3 : 6 * (2 * (4 * r) * A / δ) = 48 * (A * (r / δ)) := by ring
  have h4 := mul_le_mul_of_nonneg_left h2 hA0
  rw [h3]; linarith

/-- **The conjugation of one step**, for a solution `O` of the linear equation: the new terms are
`V_X`, those of the first order `Q_X`, which vanish on the patterns, and those of higher order
`T₁ X + T₂ X`, which are given by series of commutators. -/
theorem IsStage.exists_step (hs : IsStage h I J 𝒞 c A u V K v k) (h𝒞 : IsPatternSpace h I 𝒞 n₀)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u)
    (hu : u ≤ δ / 300)
    {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {t : Finset 𝔼 → B → ℝ}
    (hOm : ∀ X, O X ∈ 𝒞 X) (hOc : ∀ X, IsCreator h I X (O X) (t X))
    (hPO : ∀ X, patternCut h I X * O X = 0)
    (hOw : ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * (J * u))
    (hOe : ∀ Z, O Z = invEnergy h I Z J hJ hh * (K Z - linearTerm h I V O Z))
    (hOp : ∀ Z, patternCut h I Z * (K Z - linearTerm h I V O Z) = 0) :
    ∃ (T₁ T₂ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (q τ : Finset 𝔼 → ℝ),
      IsBoundedFamily h I J 𝒞 (stepFirst h I V O) q ∧ (∀ X, IsSelfAdjoint (stepFirst h I V O X)) ∧
      (∀ X, stepFirst h I V O X * patternCut h I X = 0) ∧
      HasWeight (c - δ) q (56 * (A * (u / δ))) ∧
      IsBoundedFamily h I J 𝒞 (fun X ↦ T₁ X + T₂ X) τ ∧ (∀ X, IsSelfAdjoint (T₁ X + T₂ X)) ∧
      HasWeight (c - δ - δ) τ (4800 * u ^ 2 / δ ^ 2) ∧
      (∀ X, HasSum (fun n : ℕ ↦ ((((n + 1 + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
        (commFamily (stepGenerator O))^[n + 1]
          (fun Z ↦ stepFirst h I V O Z - (K Z + star (K Z))) X) (T₁ X)) ∧
      (∀ X, HasSum (fun n : ℕ ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
        (commFamily (stepGenerator O))^[n + 1] (fun Z ↦ K Z + star (K Z)) X) (T₂ X)) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) (exp (∑ X, stepGenerator O X))
        (∑ X, V X + ∑ X, (K X + star (K X)))
        (∑ X, V X + ∑ X, stepFirst h I V O X + ∑ X, (T₁ X + T₂ X)) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, exp (∑ X, stepGenerator O X) ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (262 * u / δ) (exp (∑ X, stepGenerator O X)) ∧
      IsNearlyLocal 𝒞 (8 * u) (exp (∑ X, stepGenerator O X)) := by
  classical
  have hc0 : 0 ≤ c := by linarith
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hmaxJ : ∀ l : B → ℝ, 0 ≤ max (labelEnergy l) J := fun l ↦ hJ.le.trans (le_max_right _ _)
  have hv0 := hs.bounded.nonneg
  let L := linearTerm h I V O
  let M := fun X ↦ K X - L X
  let S := stepGenerator O
  let o : Finset 𝔼 → ℝ := fun X ↦ 2 * ((∑ b, t X b) / J)
  have ht0 : ∀ X, 0 ≤ ∑ b, t X b := fun X ↦ Finset.sum_nonneg fun b _ ↦ (hOc X).nonneg b
  have ho0 : ∀ X, 0 ≤ o X := fun X ↦ mul_nonneg zero_le_two (div_nonneg (ht0 X) hJ.le)
  have hSm : ∀ X, S X ∈ 𝒞 X := fun X ↦
    Submodule.sub_mem _ (hOm X) (h𝒞.star_mem X _ (hOm X))
  have hSs : ∀ X, star (S X) = -S X := fun X ↦ by
    change star (O X - star (O X)) = -(O X - star (O X))
    rw [star_sub, star_star]; abel
  have hSo : ∀ X, HasRaise h I J X (S X) (o X) := fun X ↦ (hOc X).hasRaise (hPO X) hJ hh
  have how : HasWeight c o (4 * u) := fun e ↦ by
    have h1 : HasWeight c (fun X ↦ ∑ b, t X b) (2 * (J * u)) := hOw
    have h2 := (h1.const_mul (r := 2 / J) (by positivity)) e
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h2.trans (le_of_eq ?_))
    · simp only [o]; ring
    · field_simp; ring
  -- the terms of first order
  let Q := stepFirst h I V O
  obtain ⟨q, hQb, hQs, hQP, hqw'⟩ :=
    hs.exists_stepFirst h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hu0 hOm hOc hPO hOw
  have hq0 := hQb.nonneg
  -- a creator and its adjoint relative to the energy
  have hcreator : ∀ {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r : ℝ}, 0 ≤ r →
      T * patternCut h I X = T → HasColumn (energyLabel h I X) 1 T (fun _ ↦ r * J) →
        HasEnergyColumn h I J X (T + star T) (2 * r) := by
    intro X T r hr hTP hT
    have h1 := hasColumn_star hTP (mul_nonneg hr hJ.le) (g := 1) zero_le_one hT
    refine (HasColumn.add hT h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
    rw [Pi.one_apply, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) hr]
  have hKcol : ∀ Z, HasEnergyColumn h I J Z (K Z + star (K Z)) (2 * k Z) := fun Z ↦
    hcreator (hs.creator_nonneg Z) (hs.creator_mul Z) (hs.creator_column Z)
  have hqw := hqw'.mono hq0 le_rfl (first_size hA hu0 hδ)
  -- the interaction in the first series
  let W := fun Z ↦ Q Z - (K Z + star (K Z))
  let w : Finset 𝔼 → ℝ := fun Z ↦ q Z + 2 * k Z
  have hKm : ∀ Z, K Z + star (K Z) ∈ 𝒞 Z := fun Z ↦
    Submodule.add_mem _ (hs.creator_mem Z) (h𝒞.star_mem Z _ (hs.creator_mem Z))
  have hKKb : IsBoundedFamily h I J 𝒞 (fun Z ↦ K Z + star (K Z)) fun Z ↦ 2 * k Z :=
    ⟨hKm, fun Z ↦ mul_nonneg zero_le_two (hs.creator_nonneg Z), hKcol⟩
  have hWb : IsBoundedFamily h I J 𝒞 W w :=
    { mem := fun Z ↦ Submodule.sub_mem _ (hQb.mem Z) (hKm Z)
      nonneg := fun Z ↦ add_nonneg (hq0 Z) (hKKb.nonneg Z)
      column := fun Z ↦ by
        have h1 := HasColumn.add (hQb.column Z) (HasColumn.smul (hKcol Z) (-1))
          fun _ ↦ zero_le_one
        rw [neg_one_smul, ← sub_eq_add_neg] at h1
        exact h1.mono fun l ↦ le_of_eq (by rw [norm_neg, norm_one]; ring) }
  have hkw : HasWeight (c - δ) (fun Z ↦ 2 * k Z) (2 * u) :=
    (hs.creator_weight.mono hs.creator_nonneg (by linarith) le_rfl).const_mul (by norm_num)
  have hWw : HasWeight (c - δ) w (16 * u / δ) := fun e ↦ by
    refine ((hqw.add hkw) e).trans ?_
    have h2 : u ≤ u / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have h3 : 14 * u / δ + 2 * u = 14 * (u / δ) + 2 * u := by ring
    have h4 : 16 * u / δ = 16 * (u / δ) := by ring
    rw [h3, h4]; linarith
  -- the two series
  have hsmall : 12 * Real.exp 1 * (4 * u) / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_right he hu0]
  have how' : HasWeight (c - δ) o (4 * u) := how.mono ho0 (by linarith) le_rfl
  obtain ⟨T₁, τ₁, hT₁b, hT₁s, hT₁, hT₁w⟩ := hWb.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hWw (by positivity) (by positivity) hsmall
    (z := fun n ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ)) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  obtain ⟨T₂, τ₂, hT₂b, hT₂s, hT₂, hT₂w⟩ := hKKb.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0
    hSo (c := c - δ) (δ := δ) (by linarith) hδ how' hkw (by positivity) (by positivity) hsmall
    (z := fun n ↦ (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hWs : ∀ Z, IsSelfAdjoint (W Z) := fun Z ↦ (hQs Z).sub (IsSelfAdjoint.add_star_self _)
  have hT₁a : ∀ Z, IsSelfAdjoint (T₁ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := fun n ↦ ((n + 1).factorial : ℝ)⁻¹) hSs hWs Z (hT₁s Z)
  have hT₂a : ∀ Z, IsSelfAdjoint (T₂ Z) := fun Z ↦
    isSelfAdjoint_of_hasSum (z := fun n ↦ (n.factorial : ℝ)⁻¹) hSs
      (fun Z ↦ IsSelfAdjoint.add_star_self _) Z (hT₂s Z)
  let T := fun Z ↦ T₁ Z + T₂ Z
  let τ : Finset 𝔼 → ℝ := fun Z ↦ τ₁ Z + τ₂ Z
  have hτ0 : ∀ Z, 0 ≤ τ Z := fun Z ↦ add_nonneg (hT₁b.nonneg Z) (hT₂b.nonneg Z)
  have hTm : ∀ Z, T Z ∈ 𝒞 Z := fun Z ↦ Submodule.add_mem _ (hT₁b.mem Z) (hT₂b.mem Z)
  have hTc : ∀ Z, HasEnergyColumn h I J Z (T Z) (τ Z) := fun Z ↦
    (HasColumn.add (hT₁b.column Z) (hT₂b.column Z) fun _ ↦ zero_le_one).mono
      fun l ↦ le_of_eq (by ring)
  set θ := 4800 * u ^ 2 / δ ^ 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hτw : HasWeight (c - δ - δ) τ θ := fun e ↦ by
    refine ((hT₁w.add hT₂w) e).trans ?_
    have h1 : 24 * Real.exp 1 * (4 * u) / δ * (16 * u / δ) =
        Real.exp 1 * (1536 * (u ^ 2 / δ ^ 2)) := by ring
    have h2 : 24 * Real.exp 1 * (4 * u) / δ * (2 * u) = Real.exp 1 * (192 * (u ^ 2 / δ)) := by ring
    have h3 : u ^ 2 / δ ≤ u ^ 2 / δ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith)
    have h4 : 0 ≤ u ^ 2 / δ ^ 2 := by positivity
    have h5 : θ = 4800 * (u ^ 2 / δ ^ 2) := by rw [hθ]; ring
    rw [h1, h2, h5]
    calc _ ≤ Real.exp 1 * (1536 * (u ^ 2 / δ ^ 2)) + Real.exp 1 * (192 * (u ^ 2 / δ ^ 2)) := by
          gcongr
      _ = Real.exp 1 * (1728 * (u ^ 2 / δ ^ 2)) := by ring
      _ ≤ 2.72 * (1728 * (u ^ 2 / δ ^ 2)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ _ := by nlinarith
  -- the unitary operator
  let Stot := ∑ X, S X
  have hStot : star Stot = -Stot := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ hSs X
  have hinv1 : exp (-Stot) * exp Stot = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, exp_zero]
  have hinv2 : exp Stot * exp (-Stot) = 1 := by
    let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, exp_zero]
  have hU : exp Stot ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
    rw [Unitary.mem_iff, star_exp, hStot]
    exact ⟨hinv1, hinv2⟩
  -- the commutator with the energy
  let G := fun X ↦ -(M X + star (M X))
  have hG : HasEnergyCommutator (fun x ↦ ∑ b, h b x) Stot (∑ X, G X) := by
    refine HasEnergyCommutator.sum _ fun X _ ↦ ?_
    refine hasEnergyCommutator_creator (h𝒞.admissible X _ (hOm X)) (hOc X).mul_pattern hpos
      fun x y ↦ ?_
    have h1 : O X (ketL2 y) x =
        ((labelEnergy (energyLabel h I X x))⁻¹ : ℝ) * M X (ketL2 y) x := by
      conv_lhs => rw [hOe X]
      rfl
    rw [h1]
    rcases labelEnergy_zero_or_le (I := I) (X := X) hh x with h2 | h2
    · have h3 : M X (ketL2 y) x = 0 := by
        have h4 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x) (hOp X)
        change labelCut (energyLabel h I X) 0 (M X (ketL2 y)) x = 0 at h4
        rwa [labelCut_apply, ite_eq_left h2] at h4
      rw [h3, mul_zero, mul_zero]
    · have h3 : (labelEnergy (energyLabel h I X x) : ℂ) ≠ 0 := by
        exact_mod_cast (hJ.trans_le h2).ne'
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ h3, one_mul]
  -- the identity
  have hQsum : ∑ Z, Q Z = adMap Stot (∑ X, V X) + ∑ X, G X + ∑ X, (K X + star (K X)) := by
    change ∑ Z, (commFamily S V Z + (L Z + star (L Z))) = _
    rw [Finset.sum_add_distrib, sum_commFamily h𝒞.toIsLocalSpace hSm hs.bounded.mem, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    change _ = -(K X - L X + star (K X - L X)) + (K X + star (K X))
    rw [star_sub]; abel
  have hWsum : ∑ Z, W Z = adMap Stot (∑ X, V X) + ∑ X, G X := by
    change ∑ Z, (Q Z - (K Z + star (K Z))) = _
    rw [Finset.sum_sub_distrib, hQsum]
    abel
  have hF := (summable_adMap Stot (∑ X, G X)).hasSum
  have hid := step_identity (K := ∑ X, (K X + star (K X))) hF
    (T₁ := ∑ Z, T₁ Z) (T₂ := ∑ Z, T₂ Z)
    (by
      rw [hWsum] at hT₁
      refine hT₁.congr_fun fun n ↦ ?_
      push_cast
      rfl)
    (by
      refine hT₂.congr_fun fun n ↦ ?_
      push_cast
      rfl)
  have hback : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      ∃ φ' : ConfigL2 𝔼 κ, ∀ x, φ' x = (∑ b, h b x : ℝ) * (star (exp Stot) ψ) x := by
    intro ψ φ hφ
    have hG' : HasEnergyCommutator (fun x ↦ ∑ b, h b x) (-Stot) (-∑ X, G X) := fun ψ φ hφ x ↦ by
      have h1 := hG ψ φ hφ x
      change Stot φ x - (∑ X, G X) ψ x = _ * Stot ψ x at h1
      change -(Stot φ x) - -((∑ X, G X) ψ x) = _ * -(Stot ψ x)
      linear_combination -h1
    have h2 := hG'.exp_apply (summable_adMap (-Stot) (-∑ X, G X)).hasSum hφ
    rw [star_exp, hStot]
    refine ⟨exp (-Stot) φ - (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ •
      ((adMap (-Stot)) ^ n) (-∑ X, G X)) (exp (-Stot) ψ), fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, h2 x]
    ring
  have hinvar : ∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, exp Stot ψ ∈ F := by
    intro F hFc hF' ψ hψ
    have h1 : ∀ χ ∈ F, Stot χ ∈ F := fun χ hχ ↦ by
      rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun X _ ↦ hF' X _ (hSm X) χ hχ
    have h2 : ∀ n : ℕ, (Stot ^ n) ψ ∈ F := fun n ↦ by
      induction n with
      | zero => exact hψ
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h1 _ ih
    have h3 := (exp_series_hasSum_exp' (𝕂 := ℂ) Stot).mapL
      (ContinuousLinearMap.apply ℂ (ConfigL2 𝔼 κ) ψ)
    exact hFc.mem_of_tendsto h3 (Eventually.of_forall fun s ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (h2 n))
  refine ⟨T₁, T₂, q, τ, hQb, hQs, hQP, hqw', ⟨hTm, hτ0, hTc⟩, fun Z ↦ (hT₁a Z).add (hT₂a Z), hτw,
    hT₁s, hT₂s, ⟨hU, fun ψ φ hφ x ↦ ?_, hback⟩, hinvar,
    (isQuasiLocal_exp h𝒞.toIsLocalSpace hJ hSm hSs ho0 hSo (by linarith) hδ how (by positivity)
      hsmall).mono (by linarith) ?_,
    (isNearlyLocal_exp hSm hSs ho0 hSo hc0 how).mono (by linarith)⟩
  swap
  · refine div_le_div_of_nonneg_right ?_ hδ.le
    nlinarith [mul_le_mul_of_nonneg_right he hu0]
  have h1 := hG.exp_apply hF hφ x
  set F := ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ • ((adMap Stot) ^ n) (∑ X, G X) with hFdef
  set A₀ := ∑ X, V X + ∑ X, (K X + star (K X)) with hA₀
  have h2 : ∑ X, V X + ∑ X, stepFirst h I V O X + ∑ Z, (T₁ Z + T₂ Z) =
      F + exp Stot * A₀ * exp (-Stot) := by
    rw [hid, ← hQsum, Finset.sum_add_distrib, ← add_assoc]
  rw [h2]
  have h5 : (exp Stot * A₀ * exp (-Stot)) (exp Stot ψ) = exp Stot (A₀ ψ) := by
    have h6 : exp Stot * A₀ * exp (-Stot) * exp Stot = exp Stot * A₀ := by
      rw [mul_assoc, hinv1, mul_one]
    exact DFunLike.congr_fun h6 ψ
  change exp Stot φ x + exp Stot (A₀ ψ) x = _ * _ +
    (F (exp Stot ψ) x + (exp Stot * A₀ * exp (-Stot)) (exp Stot ψ) x)
  rw [h5, h1]
  ring

omit [Fintype B] in
/-- **The terms on large sets are exponentially small**: their sum is at most
`J |𝔼| e^{-c n₀} θ`. -/
theorem norm_sum_large_le {R : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ : Finset 𝔼 → ℝ}
    {θ : ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J) (hn₀ : 0 < n₀) (hτ0 : ∀ Z, 0 ≤ τ Z)
    (hR0 : ∀ Z, Z.card < n₀ → R Z = 0) (hRn : ∀ Z, ‖R Z‖ ≤ τ Z * J) (hτw : HasWeight c τ θ) :
    ‖∑ Z, R Z‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-(c * n₀)) * θ)) := by
  have h1 : ∀ Z, ‖R Z‖ ≤ ∑ e' ∈ Z, J * (Real.exp (-(c * n₀)) *
      (Real.exp (c * Z.card) * τ Z)) := fun Z ↦ by
    have hterm0 : ∀ e' ∈ Z, 0 ≤ J * (Real.exp (-(c * n₀)) * (Real.exp (c * Z.card) * τ Z)) :=
      fun _ _ ↦ mul_nonneg hJ (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (hτ0 Z)))
    by_cases hZ : Z.card < n₀
    · rw [hR0 Z hZ, norm_zero]
      exact Finset.sum_nonneg hterm0
    · push Not at hZ
      obtain ⟨e', he'⟩ := Finset.card_pos.1 (hn₀.trans_le hZ)
      refine le_trans ?_ (Finset.single_le_sum hterm0 he')
      refine (hRn Z).trans ?_
      rw [mul_comm, ← mul_assoc (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hτ0 Z) (Real.one_le_exp ?_)) hJ
      have h2 : (n₀ : ℝ) ≤ Z.card := by exact_mod_cast hZ
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun Z _ ↦ h1 Z).trans ?_)
  have h3 : ∑ Z, ∑ e' ∈ Z, J * (Real.exp (-(c * n₀)) * (Real.exp (c * Z.card) * τ Z)) =
      J * ∑ e', Real.exp (-(c * n₀)) * ∑ Z with e' ∈ Z, Real.exp (c * Z.card) * τ Z := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e' ↦ Finset.univ.filter fun Z ↦ e' ∈ Z)
      fun Z e' ↦ by simp]
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ hJ
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (-(c * n₀)) * θ) fun e' _ ↦
    mul_le_mul_of_nonneg_left (hτw e') (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]

/-- **One step, with the terms.** The conclusions of `LGT.PatternGap.IsStage.exists_next`, with the
solution `O` of the linear equation and the series `T₁`, `T₂` of
`LGT.PatternGap.IsStage.exists_step` from which the new stage is made. -/
theorem IsStage.exists_next_explicit (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u)
    (hu : u ≤ δ / 300) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      IsStage h I J 𝒞 (c - 3 * δ) (A + 100 * u / δ ^ 2) (4800 * u ^ 2 / δ ^ 2) V' K' v' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-((c - 3 * δ) * n₀)) * (4800 * u ^ 2 / δ ^ 2))) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (262 * u / δ) U ∧ IsNearlyLocal 𝒞 (8 * u) U ∧
      (∃ y : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 (fun X ↦ V' X - V X) y ∧
        HasWeight (c - 3 * δ) y (56 * (A * (u / δ)) + 2 * (4800 * u ^ 2 / δ ^ 2))) ∧
      ∃ (O T₁ T₂ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → B → ℝ),
        (∀ X, O X ∈ 𝒞 X) ∧ (∀ X, IsCreator h I X (O X) (t X)) ∧
        (∀ X, patternCut h I X * O X = 0) ∧
        (∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * (J * u)) ∧
        (∀ Z, O Z = invEnergy h I Z J hJ hh * (K Z - linearTerm h I V O Z)) ∧
        (∀ X, HasSum (fun n : ℕ ↦ ((((n + 1 + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (commFamily (stepGenerator O))^[n + 1]
            (fun Z ↦ stepFirst h I V O Z - (K Z + star (K Z))) X) (T₁ X)) ∧
        (∀ X, HasSum (fun n : ℕ ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
          (commFamily (stepGenerator O))^[n + 1] (fun Z ↦ K Z + star (K Z)) X) (T₂ X)) ∧
        (∀ X, K' X = creatorPart h I X (T₁ X + T₂ X)) ∧
        ∀ X, X.card < n₀ → ∃ e : ℝ, T₁ X + T₂ X = (e : ℂ) • 1 + (K' X + star (K' X)) +
          (V' X - V X - stepFirst h I V O X) := by
  classical
  have hv0 := hs.bounded.nonneg
  obtain ⟨O, t, hOm, hOc, hPO, hOw, hOe, hOp, -⟩ :=
    hs.exists_solution h𝒞 hJ hh hI (by linarith) hA0 hA hu0
  obtain ⟨T₁, T₂, q, τ, hQb, hQs, hQP, hqw', hTb, hTs, hτw, hT₁s, hT₂s, hequiv, hinvar, hquasi,
    hnear⟩ :=
    hs.exists_step h𝒞 hJ hh hI hδ hδ1 hc hA0 hA hu0 hu hOm hOc hPO hOw hOe hOp
  have hq0 := hQb.nonneg
  have hqw := hqw'.mono hq0 le_rfl (first_size hA hu0 hδ)
  have hτ0 := hTb.nonneg
  have hTm := hTb.mem
  have hTc := hTb.column
  let Q := stepFirst h I V O
  let T := fun Z ↦ T₁ Z + T₂ Z
  set θ := 4800 * u ^ 2 / δ ^ 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  -- the parts of the new terms
  choose e R N hTe hR0 hRn hNm hNs hNP hNc using fun Z ↦
    h𝒞.exists_parts hJ (hTb.mem Z) (hTs Z) (hτ0 Z) (hTb.column Z)
  let V' := fun Z ↦ V Z + Q Z + N Z
  let v' : Finset 𝔼 → ℝ := fun Z ↦ v Z + (q Z + 2 * τ Z)
  let K' := fun Z ↦ creatorPart h I Z (T Z)
  have hstage : IsStage h I J 𝒞 (c - 3 * δ) (A + 100 * u / δ ^ 2) θ V' K' v' τ :=
    { bounded :=
        { mem := fun Z ↦ Submodule.add_mem _ (Submodule.add_mem _ (hs.bounded.mem Z) (hQb.mem Z))
            (hNm Z)
          nonneg := fun Z ↦ add_nonneg (hv0 Z)
            (add_nonneg (hq0 Z) (mul_nonneg zero_le_two (hτ0 Z)))
          column := fun Z ↦ (HasColumn.add (HasColumn.add (hs.bounded.column Z) (hQb.column Z)
            fun _ ↦ zero_le_one) (hNc Z) fun _ ↦ zero_le_one).mono fun l ↦ le_of_eq (by ring) }
      isSelfAdjoint := fun Z ↦ ((hs.isSelfAdjoint Z).add (hQs Z)).add (hNs Z)
      mul_pattern := fun Z ↦ by
        change (V Z + Q Z + N Z) * _ = 0
        rw [add_mul, add_mul, hs.mul_pattern, hQP, hNP, add_zero, add_zero]
      weight := by
        have h1 := hs.weight.mono (c' := c - 3 * δ) (fun X ↦ mul_nonneg (by positivity) (hv0 X))
          (by linarith) le_rfl
        have h2 : HasWeight (c - δ - δ) (fun Z ↦ q Z + 2 * τ Z) (14 * u / δ + 2 * θ) :=
          (hqw.mono hq0 (by linarith) le_rfl).add (hτw.const_mul (by norm_num))
        have h3 := h2.one_add_card_mul (fun Z ↦ add_nonneg (hq0 Z)
          (mul_nonneg zero_le_two (hτ0 Z))) hδ hδ1 (by positivity)
        rw [show c - δ - δ - δ = c - 3 * δ by ring] at h3
        refine fun e' ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun Z _ ↦ ?_))
          (((h1.add h3) e').trans (add_le_add le_rfl ?_))
        · simp only [v']; ring
        · have h4 : θ ≤ 16 * (u / δ) := by
            have h5 : θ = 4800 * (u / δ) * (u / δ) := by rw [hθ]; ring
            have h6 : u / δ ≤ 1 / 300 := by rw [div_le_iff₀ hδ]; linarith
            rw [h5]
            nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4800 * (u / δ))]
          have h7 : 100 * u / δ ^ 2 = 2 / δ * (50 * (u / δ)) := by ring
          rw [h7]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h8 : 14 * u / δ = 14 * (u / δ) := by ring
          have h9 : 0 ≤ u / δ := by positivity
          rw [h8]; linarith
      creator_mem := fun Z ↦ h𝒞.creatorPart_mem (hTm Z)
      creator_mul := fun Z ↦ creatorPart_mul_patternCut
      mul_creator := fun Z ↦ patternCut_mul_creatorPart
      creator_nonneg := hτ0
      creator_column := fun Z ↦ hasColumn_creatorPart hJ.le (hTc Z)
      creator_weight := hτw.mono hτ0 (by linarith) le_rfl }
  -- the remainder
  have hRsum := norm_sum_large_le (c := c - 3 * δ) (θ := θ) (by linarith) hJ.le hn₀ hτ0 hR0 hRn
    (hτw.mono hτ0 (by linarith) le_rfl)
  have h2 : ((∑ Z, e Z : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + ∑ Z, R Z +
      (∑ X, V' X + ∑ X, (K' X + star (K' X))) =
        ∑ X, V X + ∑ X, stepFirst h I V O X + ∑ X, (T₁ X + T₂ X) := by
    have h3 : ∑ Z, (T₁ Z + T₂ Z) = ∑ Z, (((e Z : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) +
        R Z + (K' Z + star (K' Z)) + N Z) := Finset.sum_congr rfl fun Z _ ↦ hTe Z
    rw [h3]
    simp only [V', Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_smul]
    abel
  refine ⟨_, ∑ Z, R Z, ∑ Z, e Z, V', K', v', τ, hstage, hRsum, ?_, hinvar, hquasi, hnear,
    ⟨fun Z ↦ q Z + 2 * τ Z, ?_, ?_⟩, O, T₁, T₂, t, hOm, hOc, hPO, hOw, hOe, hT₁s, hT₂s,
    fun _ ↦ rfl, fun Z hZ ↦ ⟨e Z, ?_⟩⟩
  · rw [h2]
    exact hequiv
  · have h3 : (fun X ↦ V' X - V X) = fun X ↦ Q X + N X := funext fun X ↦ by
      change V X + Q X + N X - V X = _
      abel
    rw [h3]
    exact ⟨fun Z ↦ Submodule.add_mem _ (hQb.mem Z) (hNm Z),
      fun Z ↦ add_nonneg (hq0 Z) (mul_nonneg zero_le_two (hτ0 Z)),
      fun Z ↦ (HasColumn.add (hQb.column Z) (hNc Z) fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (by ring)⟩
  · exact (hqw'.mono hq0 (by linarith) le_rfl).add
      ((hτw.mono hτ0 (by linarith) le_rfl).const_mul (by norm_num))
  · have h3 := hTe Z
    rw [hR0 Z hZ, add_zero] at h3
    refine h3.trans (congrArg _ ?_)
    change N Z = V Z + Q Z + N Z - V Z - Q Z
    abel

/-- **One step.** The last statement bounds the difference of the new terms and the old ones: its
size contains the factor `A` or a second power of `u`. -/
theorem IsStage.exists_next (hs : IsStage h I J 𝒞 c A u V K v k) (h𝒞 : IsPatternSpace h I 𝒞 n₀)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty) (hn₀ : 0 < n₀)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u)
    (hu : u ≤ δ / 300) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      IsStage h I J 𝒞 (c - 3 * δ) (A + 100 * u / δ ^ 2) (4800 * u ^ 2 / δ ^ 2) V' K' v' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-((c - 3 * δ) * n₀)) * (4800 * u ^ 2 / δ ^ 2))) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (262 * u / δ) U ∧ IsNearlyLocal 𝒞 (8 * u) U ∧
      ∃ y : Finset 𝔼 → ℝ, IsBoundedFamily h I J 𝒞 (fun X ↦ V' X - V X) y ∧
        HasWeight (c - 3 * δ) y (56 * (A * (u / δ)) + 2 * (4800 * u ^ 2 / δ ^ 2)) := by
  obtain ⟨U, R, E, V', K', v', k', h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    hs.exists_next_explicit h𝒞 hJ hh hI hn₀ hδ hδ1 hc hA0 hA hu0 hu
  exact ⟨U, R, E, V', K', v', k', h1, h2, h3, h4, h5, h6, h7⟩

end PatternGap

end LGT

end
