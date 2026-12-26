/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTwoSteps

/-!
# The first step of the block-diagonalization to the second order

Let `H = H₀ + ∑_X V_X` be above one pattern `p`, with `V` of the size `a`. The step
`LGT.PatternGap.IsStage.exists_next_explicit` makes from `V` new terms that vanish on the patterns.
This file finds them up to the third order in `a` (`LGT.PatternGap.IsStage.exists_next_second`):
they are `N₀ + N₁ + Y`, where

* `N₀ = N(V)` is the part of `V` without its value in `p` and without the terms that create energy
  (`LGT.PatternGap.normalPart`);
* `N₁` is the explicit family `LGT.PatternGap.secondPart` of the second order;
* `Y` has the third order and vanishes on the patterns, too.

The bounds are uniform in the number of sites. The file mentions no gauge theory and belongs in
QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v k : Finset 𝔼 → ℝ} {c A u : ℝ}

/-! ### The normal part of a local operator -/

/-- **The normal part** of a local operator on `X`: without the value in the pattern `p` and
without the terms that create energy in `X` from none, and their adjoints. -/
def normalPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (p : 𝔼 → κ) (X : Finset 𝔼)
    (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T - ⟪(ketL2 p : ConfigL2 𝔼 κ), T (ketL2 p)⟫_ℂ • 1 -
    (creatorPart h I X T + star (creatorPart h I X T))

omit [Fintype 𝔼] [Fintype B] in
theorem normalPart_add (p : 𝔼 → κ) (X : Finset 𝔼) (T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    normalPart h I p X (T + T') = normalPart h I p X T + normalPart h I p X T' := by
  rw [normalPart, normalPart, normalPart, creatorPart_add, star_add,
    ContinuousLinearMap.add_apply, inner_add_right, add_smul]
  abel

omit [Fintype 𝔼] [Fintype B] in
theorem patternCut_ketL2_of_pattern {p : 𝔼 → κ} (hp : ∀ b, h b p = 0) (X : Finset 𝔼) :
    patternCut h I X (ketL2 p) = ketL2 p := by
  classical
  rw [patternCut_ketL2, ite_eq_left]
  funext b
  simp [energyLabel, hp b]

omit [Fintype B] in
/-- The normal part is the last part in a sum of a constant, creators and an operator that vanishes
on the patterns. -/
theorem eq_normalPart {p : 𝔼 → κ} (hp : ∀ b, h b p = 0) {X : Finset 𝔼} {e : ℝ}
    {T N : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hN : N * patternCut h I X = 0)
    (hT : T = (e : ℂ) • 1 + (creatorPart h I X T + star (creatorPart h I X T)) + N) :
    (e : ℂ) = ⟪(ketL2 p : ConfigL2 𝔼 κ), T (ketL2 p)⟫_ℂ ∧ N = normalPart h I p X T := by
  classical
  have hP := patternCut_ketL2_of_pattern (I := I) hp X
  have h1 : N (ketL2 p) = 0 := by
    have h2 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 p)) hN
    change N (patternCut h I X (ketL2 p)) = 0 at h2
    rwa [hP] at h2
  have h3 : ∀ ψ, ⟪(ketL2 p : ConfigL2 𝔼 κ), creatorPart h I X T ψ⟫_ℂ = 0 := fun ψ ↦ by
    have h4 : ⟪patternCut h I X (ketL2 p), creatorPart h I X T ψ⟫_ℂ =
        ⟪(ketL2 p : ConfigL2 𝔼 κ), (patternCut h I X * creatorPart h I X T) ψ⟫_ℂ := by
      conv_lhs => rw [← star_patternCut (h := h) (I := I) (X := X),
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rfl
    rw [hP, patternCut_mul_creatorPart] at h4
    rw [h4]
    exact inner_zero_right _
  have h5 : ⟪(ketL2 p : ConfigL2 𝔼 κ), star (creatorPart h I X T) (ketL2 p)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, h3, map_zero]
  have h6 : (e : ℂ) = ⟪(ketL2 p : ConfigL2 𝔼 κ), T (ketL2 p)⟫_ℂ := by
    conv_rhs => rw [hT]
    simp only [ContinuousLinearMap.add_apply, inner_add_right, h1, h3, h5,
      add_zero, ContinuousLinearMap.smul_apply, inner_smul_right]
    change _ = (e : ℂ) * ⟪(ketL2 p : ConfigL2 𝔼 κ), ketL2 p⟫_ℂ
    rw [inner_ketL2, ketL2_apply]
    simp
  refine ⟨h6, ?_⟩
  rw [normalPart, ← h6, eq_comm, sub_sub, sub_eq_iff_eq_add]
  exact hT.trans (add_comm _ _)

/-- **The normal part** of a local operator on few sites is local, vanishes on the patterns, and is
bounded relative to the energy. -/
theorem IsPatternSpace.normalPart_spec (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) {p : 𝔼 → κ}
    (hp : ∀ b, h b p = 0) {X : Finset 𝔼} (hX : X.card < n₀) {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hT : T ∈ 𝒞 X) (hTs : IsSelfAdjoint T) {τ : ℝ} (hτ : 0 ≤ τ)
    (hTτ : HasEnergyColumn h I J X T τ) :
    normalPart h I p X T ∈ 𝒞 X ∧ IsSelfAdjoint (normalPart h I p X T) ∧
      normalPart h I p X T * patternCut h I X = 0 ∧
      HasEnergyColumn h I J X (normalPart h I p X T) (2 * τ) := by
  obtain ⟨e, R, N, h1, h2, -, h3, h4, h5, h6⟩ := h𝒞.exists_parts hJ hT hTs hτ hTτ
  rw [h2 hX, add_zero] at h1
  rw [← (eq_normalPart hp h5 h1).2]
  exact ⟨h3, h4, h5, h6⟩

/-- The normal parts of a family. -/
theorem IsPatternSpace.normalPart_family (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) {p : 𝔼 → κ}
    (hp : ∀ b, h b p = 0) (hn₀ : Fintype.card 𝔼 < n₀) (hV : IsBoundedFamily h I J 𝒞 V v)
    (hVs : ∀ X, IsSelfAdjoint (V X)) :
    IsBoundedFamily h I J 𝒞 (fun X ↦ normalPart h I p X (V X)) (fun X ↦ 2 * v X) ∧
      (∀ X, IsSelfAdjoint (normalPart h I p X (V X))) ∧
      ∀ X, normalPart h I p X (V X) * patternCut h I X = 0 := by
  have h1 := fun X ↦ h𝒞.normalPart_spec hJ hp ((Finset.card_le_univ X).trans_lt hn₀) (hV.mem X)
    (hVs X) (hV.nonneg X) (hV.column X)
  exact ⟨⟨fun X ↦ (h1 X).1, fun X ↦ mul_nonneg zero_le_two (hV.nonneg X), fun X ↦ (h1 X).2.2.2⟩,
    fun X ↦ (h1 X).2.1, fun X ↦ (h1 X).2.2.1⟩

/-! ### Families of creators -/

/-- **A family of creators** of the size `r` with the weight `c`, as they occur in the generator of
a step. -/
def HasCreators (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c : ℝ)
    (O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (r : ℝ) : Prop :=
  (∀ X, O X ∈ 𝒞 X) ∧ (∀ X, patternCut h I X * O X = 0) ∧ ∃ t : Finset 𝔼 → B → ℝ,
    (∀ X, IsCreator h I X (O X) (t X)) ∧
      ∀ e, ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ b, t X b ≤ 2 * (J * r)

/-- The inverse of the energy times a family of terms that create energy. -/
theorem hasCreators_invEnergy (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hK : ∀ X, K X ∈ 𝒞 X)
    (hKP : ∀ X, K X * patternCut h I X = K X) {l : Finset 𝔼 → ℝ}
    (hKl : ∀ X, HasColumn (energyLabel h I X) 1 (K X) fun _ ↦ l X) {r : ℝ}
    (hl : HasWeight c l (2 * (J * r))) :
    HasCreators h I J 𝒞 c (fun X ↦ invEnergy h I X J hJ hh * K X) r := by
  have hm : ∀ X, invEnergy h I X J hJ hh * K X ∈ 𝒞 X := fun X ↦
    h𝒞.diagonal_mul X _ (hK X) _ (fun l ↦ ((labelEnergy l)⁻¹ : ℝ)) fun ψ x ↦ rfl
  have h1 : ∀ X, ∃ t, IsCreator h I X (invEnergy h I X J hJ hh * K X) t ∧ ∑ b, t b ≤ l X := fun X ↦
    exists_sizes (h𝒞.admissible X _ (hm X)) (by rw [mul_assoc, hKP])
      (hasColumn_invEnergy_mul hJ hh (hKl X))
  choose t ht htl using h1
  refine ⟨hm, fun X ↦ ?_, t, ht, fun e ↦ (Finset.sum_le_sum fun X _ ↦
    mul_le_mul_of_nonneg_left (htl X) (Real.exp_pos _).le).trans (hl e)⟩
  rw [← mul_assoc]
  change labelCut _ 0 * invEnergy h I X J hJ hh * _ = 0
  rw [labelCut_mul_invEnergy]
  simp [labelEnergy]

/-- The generator of a family of creators. -/
theorem HasCreators.raise (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r : ℝ}
    (hO : HasCreators h I J 𝒞 c O r) :
    (∀ X, stepGenerator O X ∈ 𝒞 X) ∧ (∀ X, star (stepGenerator O X) = -stepGenerator O X) ∧
      ∃ o : Finset 𝔼 → ℝ, (∀ X, 0 ≤ o X) ∧ (∀ X, HasRaise h I J X (stepGenerator O X) (o X)) ∧
        HasWeight c o (4 * r) := by
  obtain ⟨hOm, hPO, t, hOc, hOw⟩ := hO
  refine ⟨fun X ↦ Submodule.sub_mem _ (hOm X) (h𝒞.star_mem X _ (hOm X)), fun X ↦ by
    change star (O X - star (O X)) = -(O X - star (O X))
    rw [star_sub, star_star]; abel, fun X ↦ 2 * ((∑ b, t X b) / J), fun X ↦
      mul_nonneg zero_le_two (div_nonneg (Finset.sum_nonneg fun b _ ↦ (hOc X).nonneg b) hJ.le),
    fun X ↦ (hOc X).hasRaise (hPO X) hJ hh, fun e ↦ ?_⟩
  have h1 : HasWeight c (fun X ↦ ∑ b, t X b) (2 * (J * r)) := hOw
  have h2 := (h1.const_mul (r := 2 / J) (by positivity)) e
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h2.trans (le_of_eq ?_))
  · ring
  · field_simp; ring

/-- **The commutators with the generator** of a family of creators. -/
theorem HasCreators.comm (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) {O W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r b δ : ℝ}
    (hO : HasCreators h I J 𝒞 c O r) (hW : HasSize h I J 𝒞 c W b) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hc : δ ≤ c) :
    HasSize h I J 𝒞 (c - δ) (commFamily (stepGenerator O) W) (48 * (r * b / δ)) := by
  obtain ⟨hSm, -, o, ho0, hSo, how⟩ := hO.raise hJ hh h𝒞
  obtain ⟨w, hw, hww⟩ := hW
  refine ⟨_, hw.comm h𝒞.toIsLocalSpace hJ hSm ho0 hSo, ?_⟩
  have h1 := (hasWeight_commSize (c := c) (by linarith) hδ ho0 hw.nonneg how hww (by positivity)
    hb).const_mul (r := 6) (by norm_num)
  exact fun e ↦ (h1 e).trans (le_of_eq (by ring))

/-- **The series of commutators with the generator** of a family of creators. -/
theorem HasCreators.series (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) {O W T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r b δ : ℝ}
    (hO : HasCreators h I J 𝒞 c O r) (hW : HasSize h I J 𝒞 c W b) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hc : δ ≤ c) (hrδ : r ≤ δ / 300) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z n‖ ≤ (n.factorial : ℝ)⁻¹)
    (hT : ∀ X, HasSum (fun n ↦ z (n + 1) • (commFamily (stepGenerator O))^[n + 1] W X) (T X)) :
    HasSize h I J 𝒞 (c - δ) T (262 * (r * b / δ)) := by
  obtain ⟨hSm, -, o, ho0, hSo, how⟩ := hO.raise hJ hh h𝒞
  obtain ⟨w, hw, hww⟩ := hW
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨T', w', h1, h2, -, h3⟩ := hw.exists_adjoint_series h𝒞.toIsLocalSpace hJ hSm ho0 hSo hc hδ
    how hww (by positivity) hb (by
      rw [div_le_iff₀ hδ]
      nlinarith [mul_le_mul_of_nonneg_right he hr]) hz
  have h4 : T' = T := funext fun X ↦ (h2 X).unique (hT X)
  subst h4
  refine ⟨w', h1, fun e ↦ (h3 e).trans ?_⟩
  have h5 : 0 ≤ r * b / δ := by positivity
  calc 24 * Real.exp 1 * (4 * r) / δ * b = Real.exp 1 * (96 * (r * b / δ)) := by ring
    _ ≤ 2.72 * (96 * (r * b / δ)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by linarith

/-! ### The terms of the first step -/

omit [Fintype B] in
theorem linearTerm_add (V O O' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    linearTerm h I V (fun X ↦ O X + O' X) Z = linearTerm h I V O Z + linearTerm h I V O' Z := by
  simp only [linearTerm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
  split_ifs
  · rw [mul_add, add_mul]
  · rw [add_zero]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem stepGenerator_add (O O' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    stepGenerator (fun X ↦ O X + O' X) = fun X ↦ stepGenerator O X + stepGenerator O' X :=
  funext fun X ↦ by
    simp only [stepGenerator, star_add]
    abel

omit [Fintype B] in
theorem stepFirst_add (V O O' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Z : Finset 𝔼) :
    stepFirst h I V (fun X ↦ O X + O' X) Z = stepFirst h I V O Z + stepFirst h I V O' Z := by
  rw [stepFirst, stepFirst, stepFirst, stepGenerator_add, commFamily_add_left, linearTerm_add,
    star_add]
  abel

/-- The terms of the higher orders in a series of commutators. -/
theorem HasCreators.series_tail (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) {O W T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {r b δ : ℝ}
    (hO : HasCreators h I J 𝒞 c O r) (hOc : HasCreators h I J 𝒞 (c - δ) O r)
    (hW : HasSize h I J 𝒞 c W b) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hc : 2 * δ ≤ c) (hrδ : r ≤ δ / 300) {z : ℕ → ℂ}
    (hz : ∀ n, ‖z (n + 1)‖ ≤ (n.factorial : ℝ)⁻¹)
    (hT : ∀ X, HasSum (fun n ↦ z (n + 1) • (commFamily (stepGenerator O))^[n + 1] W X) (T X)) :
    HasSize h I J 𝒞 (c - 2 * δ) (fun X ↦ T X - z 1 • commFamily (stepGenerator O) W X)
      (262 * (r * (48 * (r * b / δ)) / δ)) := by
  have h1 := hOc.series (T := fun X ↦ T X - z 1 • commFamily (stepGenerator O) W X) (δ := δ)
    (z := fun n ↦ z (n + 1)) hJ hh h𝒞 (hO.comm hJ hh h𝒞 hW hr hb hδ (by linarith)) hr
    (by positivity) hδ (by linarith) hrδ hz fun X ↦ by
      have h2 := (hasSum_nat_add_iff' 1).2 (hT X)
      rw [Finset.sum_range_one] at h2
      exact h2
  rwa [show c - δ - δ = c - 2 * δ by ring] at h1

theorem HasCreators.mono {c' r r' : ℝ} {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : HasCreators h I J 𝒞 c O r) (hc : c' ≤ c) (hJ : 0 ≤ J) (hr : r ≤ r') :
    HasCreators h I J 𝒞 c' O r' := by
  obtain ⟨h1, h2, t, h3, h4⟩ := hO
  exact ⟨h1, h2, t, h3, HasWeight.mono (v := fun X ↦ ∑ b, t X b) h4
    (fun X ↦ Finset.sum_nonneg fun b _ ↦ (h3 X).nonneg b) hc (by gcongr)⟩

/-- **The new terms of the second order**, from the terms `V` that vanish on the patterns and the
terms `K` that create energy: with the generator `S` of the lowest order, `[S, V]` without its part
that creates energy, and the normal part of `½ [S, K + K*]`. -/
def secondPart (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (p : 𝔼 → κ)
    (V K : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  stepFirst h I V (fun Z ↦ invEnergy h I Z J hJ hh * K Z) X +
    normalPart h I p X ((2⁻¹ : ℂ) • commFamily
      (stepGenerator fun Z ↦ invEnergy h I Z J hJ hh * K Z) (fun Z ↦ K Z + star (K Z)) X)

/-- The solution of the linear equation to the lowest order, and the rest. -/
theorem IsStage.hasCreators_solution (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) (hc : 0 ≤ c) (hA0 : 0 ≤ A) (hu0 : 0 ≤ u)
    {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : HasCreators h I J 𝒞 c O u)
    (hOe : ∀ Z, O Z = invEnergy h I Z J hJ hh * (K Z - linearTerm h I V O Z)) :
    HasCreators h I J 𝒞 c (fun Z ↦ invEnergy h I Z J hJ hh * K Z) u ∧
      ∃ O', (O = fun Z ↦ invEnergy h I Z J hJ hh * K Z + O' Z) ∧
        HasCreators h I J 𝒞 c O' (2 * (A * u)) := by
  obtain ⟨hOm, hPO, t, hOc, hOw⟩ := hO
  have hv0 := hs.bounded.nonneg
  have hVa : ∀ X, IsAdmissible h I X (V X) := fun X ↦ h𝒞.admissible X _ (hs.bounded.mem X)
  have hvw : HasWeight c v A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X, mul_nonneg (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card) (hv0 X)]
  have hvw' : HasWeight c (fun X ↦ X.card * v X) A := hs.weight.of_le fun X ↦ by
    nlinarith [hv0 X]
  have h𝒞V : ∀ X Y, (X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, V Y * T * patternCut h I (X ∪ Y) ∈ 𝒞 (X ∪ Y) :=
    fun X Y hXY T hT ↦ by
    refine h𝒞.mul_cut ?_
    rw [Finset.union_comm]
    exact h𝒞.mul_mem Y X (by rwa [Finset.inter_comm]) _ (hs.bounded.mem Y) _ hT
  refine ⟨hasCreators_invEnergy h𝒞 hJ hh hs.creator_mem hs.creator_mul hs.creator_column fun e ↦ ?_,
    fun Z ↦ invEnergy h I Z J hJ hh * -linearTerm h I V O Z, funext fun Z ↦ ?_,
    hasCreators_invEnergy h𝒞 hJ hh (l := linearSize I v t) (fun X ↦ Submodule.neg_mem _
      (linearTerm_mem hJ hh hI hVa hs.bounded.column hv0 hs.mul_pattern hOc h𝒞V hOm X))
      (fun X ↦ by rw [neg_mul, linearTerm_mul_patternCut]) (fun X l F ↦ ?_) fun e ↦ ?_⟩
  · have h1 := (hs.creator_weight.const_mul (r := J) hJ.le) e
    simp only [mul_comm J] at h1
    refine h1.trans ?_
    have : 0 ≤ u * J := by positivity
    linarith
  · conv_lhs => rw [hOe Z]
    rw [sub_eq_add_neg, mul_add]
  · simpa only [mul_neg, neg_mul, norm_neg] using
      hasColumn_linearTerm hJ hh hVa hs.bounded.column hv0 hs.mul_pattern hOc X l F
  · exact (sum_linearSize_le hc hI hv0 (fun X b ↦ (hOc X).nonneg b) hvw hvw' hOw hA0
      (by positivity) e).trans (le_of_eq (by ring))

/-- The normal parts of a family of a given size. -/
theorem HasSize.normalPart (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) {p : 𝔼 → κ}
    (hp : ∀ b, h b p = 0) (hn₀ : Fintype.card 𝔼 < n₀) {b : ℝ} (hV : HasSize h I J 𝒞 c V b)
    (hVs : ∀ X, IsSelfAdjoint (V X)) :
    HasSize h I J 𝒞 c (fun X ↦ PatternGap.normalPart h I p X (V X)) (2 * b) := by
  obtain ⟨v, hv, hvw⟩ := hV
  exact ⟨_, (h𝒞.normalPart_family hJ hp hn₀ hv hVs).1, hvw.const_mul zero_le_two⟩

/-- The terms that create energy, with their adjoints. -/
theorem IsStage.hasSize_creators (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) :
    HasSize h I J 𝒞 c (fun Z ↦ K Z + star (K Z)) (2 * u) := by
  refine ⟨fun Z ↦ 2 * k Z, ⟨fun Z ↦ Submodule.add_mem _ (hs.creator_mem Z)
    (h𝒞.star_mem Z _ (hs.creator_mem Z)), fun Z ↦ mul_nonneg zero_le_two (hs.creator_nonneg Z),
    fun Z ↦ ?_⟩, hs.creator_weight.const_mul zero_le_two⟩
  have h1 := hasColumn_star (hs.creator_mul Z) (mul_nonneg (hs.creator_nonneg Z) hJ.le)
    (g := 1) zero_le_one (hs.creator_column Z)
  refine (HasColumn.add (hs.creator_column Z) h1 fun _ ↦ zero_le_one).mono fun l ↦ ?_
  rw [Pi.one_apply, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_right (labelEnergy l) J) (hs.creator_nonneg Z)]

/-- **The rest of the first step**: the terms `T₁ + T₂` of the series without `½ [S₀, K + K*]`, `S₀`
the generator of the lowest order, have the third order. -/
theorem IsStage.hasSize_rest (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c)
    (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u) (huA : u ≤ A) (hu : u ≤ δ / 300)
    {O O₀ O' T₁ T₂ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : HasCreators h I J 𝒞 c O u)
    (hO' : HasCreators h I J 𝒞 c O' (2 * (A * u))) (hOO : O = fun Z ↦ O₀ Z + O' Z)
    (hT₁ : ∀ X, HasSum (fun n : ℕ ↦ ((((n + 1 + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      (commFamily (stepGenerator O))^[n + 1]
        (fun Z ↦ stepFirst h I V O Z - (K Z + star (K Z))) X) (T₁ X))
    (hT₂ : ∀ X, HasSum (fun n : ℕ ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) •
      (commFamily (stepGenerator O))^[n + 1] (fun Z ↦ K Z + star (K Z)) X) (T₂ X)) :
    HasSize h I J 𝒞 (c - 3 * δ) (fun X ↦ T₁ X + T₂ X - (2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
      (fun Z ↦ K Z + star (K Z)) X) (54300 * (A * u ^ 2 / δ ^ 2)) := by
  have hA0 : 0 ≤ A := hu0.trans huA
  have hcδ : c - 3 * δ ≤ c - δ := by linarith
  -- the terms that create energy
  have hK : HasSize h I J 𝒞 c (fun Z ↦ K Z + star (K Z)) (2 * u) := hs.hasSize_creators h𝒞 hJ
  -- the terms of the first order
  have hQ : HasSize h I J 𝒞 (c - δ) (stepFirst h I V O) (56 * (A * (u / δ))) := by
    obtain ⟨hOm, hPO, t, hOc, hOw⟩ := hO
    obtain ⟨q, hQb, -, -, hqw⟩ :=
      hs.exists_stepFirst h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hu0 hOm hOc hPO hOw
    exact ⟨q, hQb, hqw⟩
  have hO₁ := hO.mono (c' := c - δ) (by linarith) hJ.le le_rfl
  have hO₂ := hO.mono (c' := c - 2 * δ) (by linarith) hJ.le le_rfl
  have hr : u / δ ≤ 1 / 300 := by rw [div_le_iff₀ hδ]; linarith
  have hr0 : 0 ≤ u / δ := by positivity
  have hQ' : 56 * (A * (u / δ)) ≤ A / 5 := by nlinarith
  -- the difference of the two
  have hW : HasSize h I J 𝒞 (c - δ) (fun Z ↦ stepFirst h I V O Z - (K Z + star (K Z)))
      (11 / 5 * A) := by
    have h1 := (hQ.add ((hK.mono (c' := c - δ) (by linarith) le_rfl).smul (-1))).mono le_rfl
      (show 56 * (A * (u / δ)) + ‖(-1 : ℂ)‖ * (2 * u) ≤ 11 / 5 * A by
        rw [norm_neg, norm_one]; linarith)
    refine cast (congrArg (fun V ↦ HasSize h I J 𝒞 (c - δ) V _) (funext fun X ↦ ?_)) h1
    rw [neg_one_smul, ← sub_eq_add_neg]
  -- the parts
  have hfac : ∀ n m : ℕ, n ≤ m → ‖((((m.factorial : ℝ)⁻¹ : ℝ) : ℂ))‖ ≤ (n.factorial : ℝ)⁻¹ :=
    fun n m hnm ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le hnm)
  have h1 := hO₁.series_tail (z := fun n ↦ ((((n + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ)) hJ hh h𝒞
    (by rw [show c - δ - δ = c - 2 * δ by ring]; exact hO₂) hW hu0 (by positivity) hδ
    (by linarith) hu (fun n ↦ hfac _ _ (by omega)) hT₁
  have h2 := hO.series_tail (z := fun n ↦ (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) hJ hh h𝒞 hO₁ hK hu0
    (by positivity) hδ (by linarith) hu (fun n ↦ hfac _ _ (by omega)) hT₂
  have h3 := (hO₁.comm hJ hh h𝒞 hQ hu0 (by positivity) hδ (by linarith)).smul 2⁻¹
  have h4 := (hO'.comm hJ hh h𝒞 hK (by positivity) (by positivity) hδ (by linarith)).smul 2⁻¹
  have h5 := (((h1.mono (c' := c - 3 * δ) (by linarith) le_rfl).add
    (h2.mono (c' := c - 3 * δ) (by linarith) le_rfl)).add
      ((h3.mono (c' := c - 3 * δ) (by linarith) le_rfl).add
        (h4.mono (c' := c - 3 * δ) (by linarith) le_rfl)))
  have hn : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by rw [norm_inv, Complex.norm_ofNat, one_div]
  have hs0 : 0 ≤ A * u ^ 2 / δ ^ 2 := by positivity
  refine cast (congrArg (fun V ↦ HasSize h I J 𝒞 (c - 3 * δ) V _) (funext fun X ↦ ?_))
    (h5.mono le_rfl (show _ ≤ 54300 * (A * u ^ 2 / δ ^ 2) from ?_))
  · have h6 : commFamily (stepGenerator O) (fun Z ↦ stepFirst h I V O Z - (K Z + star (K Z))) X =
        commFamily (stepGenerator O) (stepFirst h I V O) X -
          commFamily (stepGenerator O) (fun Z ↦ K Z + star (K Z)) X := by
      rw [eq_sub_iff_add_eq, ← commFamily_add_right]
      simp only [sub_add_cancel]
    have h7 : commFamily (stepGenerator O) (fun Z ↦ K Z + star (K Z)) X =
        commFamily (stepGenerator O₀) (fun Z ↦ K Z + star (K Z)) X +
          commFamily (stepGenerator O') (fun Z ↦ K Z + star (K Z)) X := by
      rw [hOO, stepGenerator_add, commFamily_add_left]
    have h8 : ((((1 + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by norm_num [Nat.factorial]
    have h9 : ((((1).factorial : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by norm_num [Nat.factorial]
    simp only [h8, h9, h6]
    rw [h7]
    module
  · rw [hn]
    have e1 : 262 * (u * (48 * (u * (11 / 5 * A) / δ)) / δ) =
        262 * 48 * (11 / 5) * (A * u ^ 2 / δ ^ 2) := by field_simp
    have e2 : 262 * (u * (48 * (u * (2 * u) / δ)) / δ) = 262 * 96 * (u * u ^ 2 / δ ^ 2) := by
      field_simp; ring
    have e3 : 1 / 2 * (48 * (u * (56 * (A * (u / δ))) / δ)) = 1344 * (A * u ^ 2 / δ ^ 2) := by
      field_simp; ring
    have e4 : 1 / 2 * (48 * (2 * (A * u) * (2 * u) / δ)) = 96 * δ * (A * u ^ 2 / δ ^ 2) := by
      field_simp; ring
    have e5 : u * u ^ 2 / δ ^ 2 ≤ A * u ^ 2 / δ ^ 2 := by gcongr
    have e6 : δ * (A * u ^ 2 / δ ^ 2) ≤ A * u ^ 2 / δ ^ 2 := mul_le_of_le_one_left hs0 hδ1
    rw [e1, e2, e3, e4]
    linarith

/-- A family that is self-adjoint and vanishes on the patterns, of a given size. -/
def HasNormalSize (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J : ℝ)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c : ℝ)
    (V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (a : ℝ) : Prop :=
  HasSize h I J 𝒞 c V a ∧ (∀ X, IsSelfAdjoint (V X)) ∧ ∀ X, V X * patternCut h I X = 0

theorem HasNormalSize.add {W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {a b : ℝ}
    (hV : HasNormalSize h I J 𝒞 c V a) (hW : HasNormalSize h I J 𝒞 c W b) :
    HasNormalSize h I J 𝒞 c (fun X ↦ V X + W X) (a + b) :=
  ⟨hV.1.add hW.1, fun X ↦ (hV.2.1 X).add (hW.2.1 X), fun X ↦ by
    rw [add_mul, hV.2.2, hW.2.2, add_zero]⟩

theorem HasNormalSize.mono {c' a a' : ℝ} (hV : HasNormalSize h I J 𝒞 c V a) (hc : c' ≤ c)
    (ha : a ≤ a') : HasNormalSize h I J 𝒞 c' V a' := ⟨hV.1.mono hc ha, hV.2⟩

theorem HasSize.hasNormalSize (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) {p : 𝔼 → κ}
    (hp : ∀ b, h b p = 0) (hn₀ : Fintype.card 𝔼 < n₀) {b : ℝ} (hV : HasSize h I J 𝒞 c V b)
    (hVs : ∀ X, IsSelfAdjoint (V X)) :
    HasNormalSize h I J 𝒞 c (fun X ↦ PatternGap.normalPart h I p X (V X)) (2 * b) := by
  obtain ⟨v, hv, hvw⟩ := hV
  have h1 := h𝒞.normalPart_family hJ hp hn₀ hv hVs
  exact ⟨⟨_, h1.1, hvw.const_mul zero_le_two⟩, h1.2⟩

theorem HasCreators.stepFirst (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : δ ≤ c) (hA0 : 0 ≤ A)
    (hr : 0 ≤ r) {O : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : HasCreators h I J 𝒞 c O r) :
    HasNormalSize h I J 𝒞 (c - δ) (PatternGap.stepFirst h I V O) (56 * (A * (r / δ))) := by
  obtain ⟨hOm, hPO, t, hOc, hOw⟩ := hO
  obtain ⟨q, hQb, hQs, hQP, hqw⟩ :=
    hs.exists_stepFirst h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hr hOm hOc hPO hOw
  exact ⟨⟨q, hQb, hqw⟩, hQs, hQP⟩

/-- **The first step to the second order.** The step `LGT.PatternGap.IsStage.exists_next_explicit`
above one pattern `p`: the new terms `V'` are `V + N₁ + Y` with the explicit family `N₁` of
`LGT.PatternGap.secondPart` and a family `Y` of the third order. Both vanish on the patterns. -/
theorem IsStage.exists_next_second (hs : IsStage h I J 𝒞 c A u V K v k)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hI : ∀ b, (I b).Nonempty) (hn₀ : Fintype.card 𝔼 < n₀) {p : 𝔼 → κ} (hp : ∀ b, h b p = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc : 3 * δ ≤ c) (hA : A ≤ 1 / 4) (hu0 : 0 ≤ u)
    (huA : u ≤ A) (hu : u ≤ δ / 300) :
    ∃ (U R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ)
      (V' K' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (v' k' : Finset 𝔼 → ℝ),
      IsStage h I J 𝒞 (c - 3 * δ) (A + 100 * u / δ ^ 2) (4800 * u ^ 2 / δ ^ 2) V' K' v' k' ∧
      ‖R‖ ≤ J * (Fintype.card 𝔼 * (Real.exp (-((c - 3 * δ) * n₀)) * (4800 * u ^ 2 / δ ^ 2))) ∧
      IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X + ∑ X, (K X + star (K X)))
        ((E : ℂ) • 1 + R + (∑ X, V' X + ∑ X, (K' X + star (K' X)))) ∧
      (∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
        (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocal h I J 𝒞 c (c - 3 * δ) (262 * u / δ) U ∧ IsNearlyLocal 𝒞 (8 * u) U ∧
      HasNormalSize h I J 𝒞 (c - 3 * δ) (secondPart h I hJ hh p V K) (152 * (A * u / δ)) ∧
      ∃ Y : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
        HasNormalSize h I J 𝒞 (c - 3 * δ) Y (110000 * (A ^ 2 * u / δ ^ 2)) ∧
        ∀ X, V' X = V X + secondPart h I hJ hh p V K X + Y X := by
  have hA0 : 0 ≤ A := hu0.trans huA
  obtain ⟨U, R, E, V', K', v', k', hs', hR, hU, hF, hQ, hN, -, O, T₁, T₂, t, hOm, hOc, hPO, hOw,
    hOe, hT₁, hT₂, hK', hT⟩ := hs.exists_next_explicit h𝒞 hJ hh hI
      ((Nat.zero_le _).trans_lt hn₀) hδ hδ1 hc hA0 hA hu0 hu
  have hO : HasCreators h I J 𝒞 c O u := ⟨hOm, hPO, t, hOc, hOw⟩
  obtain ⟨hO₀, O', hOO, hO'⟩ := hs.hasCreators_solution h𝒞 hJ hh hI (by linarith) hA0 hu0 hO hOe
  set O₀ := fun Z ↦ invEnergy h I Z J hJ hh * K Z with hO₀def
  have hrest := hs.hasSize_rest h𝒞 hJ hh hI hδ hδ1 hc hA hu0 huA hu hO hO' hOO hT₁ hT₂
  have hKs : ∀ X, IsSelfAdjoint (K X + star (K X)) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hhalf : ∀ {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint A →
      IsSelfAdjoint ((2⁻¹ : ℂ) • A) := fun hA ↦ IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hA
  have hcs : ∀ X, IsSelfAdjoint ((2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
      (fun Z ↦ K Z + star (K Z)) X) := fun X ↦
    hhalf (isSelfAdjoint_commFamily (hO₀.raise hJ hh h𝒞).2.1 hKs X)
  have hTs : ∀ X, IsSelfAdjoint (T₁ X + T₂ X) := fun X ↦ by
    obtain ⟨e, he⟩ := hT X ((Finset.card_le_univ X).trans_lt hn₀)
    rw [he]
    refine ((IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _)).add (.add_star_self _)).add
      (((hs'.isSelfAdjoint X).sub (hs.isSelfAdjoint X)).sub ?_)
    exact (hO.stepFirst hs h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hu0).2.1 X
  have hrs := fun X ↦ (hTs X).sub (hcs X)
  have hK : HasSize h I J 𝒞 c (fun Z ↦ K Z + star (K Z)) (2 * u) := hs.hasSize_creators h𝒞 hJ
  have hr0 : 0 ≤ u / δ := by positivity
  have hn : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by rw [norm_inv, Complex.norm_ofNat, one_div]
  refine ⟨U, R, E, V', K', v', k', hs', hR, hU, hF, hQ, hN, ?_, fun X ↦
    PatternGap.stepFirst h I V O' X + PatternGap.normalPart h I p X (T₁ X + T₂ X -
      (2⁻¹ : ℂ) • commFamily (stepGenerator O₀) (fun Z ↦ K Z + star (K Z)) X), ?_, fun X ↦ ?_⟩
  · have h1 := (hO₀.stepFirst hs h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hu0).mono
      (c' := c - 3 * δ) (by linarith) le_rfl
    have h2 := (((hO₀.comm hJ hh h𝒞 hK hu0 (by positivity) hδ (by linarith)).smul
      2⁻¹).hasNormalSize h𝒞 hJ hp hn₀ hcs).mono (c' := c - 3 * δ) (by linarith) le_rfl
    refine (h1.add h2).mono le_rfl ?_
    rw [hn]
    have e1 : 2 * (1 / 2 * (48 * (u * (2 * u) / δ))) = 96 * (u * (u / δ)) := by ring
    have e2 : u * (u / δ) ≤ A * (u / δ) := by gcongr
    have e3 : A * u / δ = A * (u / δ) := by ring
    rw [e1, e3]
    linarith
  · have h1 := (hO'.stepFirst hs h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 (by positivity)).mono
      (c' := c - 3 * δ) (by linarith) le_rfl
    refine (h1.add (hrest.hasNormalSize h𝒞 hJ hp hn₀ hrs)).mono le_rfl ?_
    have e1 : 56 * (A * (2 * (A * u) / δ)) = 112 * δ * (A ^ 2 * u / δ ^ 2) := by field_simp; ring
    have e2 : A * u ^ 2 / δ ^ 2 ≤ A ^ 2 * u / δ ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left huA (mul_nonneg hA0 hu0)]
    have e3 : 0 ≤ A ^ 2 * u / δ ^ 2 := by positivity
    have e4 : δ * (A ^ 2 * u / δ ^ 2) ≤ A ^ 2 * u / δ ^ 2 := mul_le_of_le_one_left e3 hδ1
    rw [e1]
    linarith
  · have hX := (Finset.card_le_univ X).trans_lt hn₀
    obtain ⟨e, he⟩ := hT X hX
    rw [hK'] at he
    have h1 := (eq_normalPart (h := h) (I := I) hp (X := X) (by
      rw [sub_mul, sub_mul, hs'.mul_pattern, hs.mul_pattern,
        (hO.stepFirst hs h𝒞 hJ hh hI hδ hδ1 (by linarith) hA0 hu0).2.2, sub_zero, sub_zero]) he).2
    have h2 : V' X = V X + PatternGap.stepFirst h I V O X +
        PatternGap.normalPart h I p X (T₁ X + T₂ X) := by
      rw [← h1]; abel
    have h3 : PatternGap.stepFirst h I V O X =
        PatternGap.stepFirst h I V O₀ X + PatternGap.stepFirst h I V O' X := by
      rw [hOO, stepFirst_add]
    have h4 := normalPart_add (h := h) (I := I) p X ((2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
      (fun Z ↦ K Z + star (K Z)) X) (T₁ X + T₂ X - (2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
        (fun Z ↦ K Z + star (K Z)) X)
    rw [add_sub_cancel] at h4
    have h5 : secondPart h I hJ hh p V K X = PatternGap.stepFirst h I V O₀ X +
        PatternGap.normalPart h I p X ((2⁻¹ : ℂ) • commFamily (stepGenerator O₀)
          (fun Z ↦ K Z + star (K Z)) X) := rfl
    have h6 : ∀ a b c d e : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
        a + (b + c) + (d + e) = a + (b + d) + (c + e) := fun a b c d e ↦ by abel
    rw [h2, h3, h4, h5]
    exact h6 _ _ _ _ _

end PatternGap

end LGT

end
