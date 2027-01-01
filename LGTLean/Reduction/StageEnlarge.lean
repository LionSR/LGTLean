/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveStages

/-!
# Larger supports and more energies for a stage

Two changes of a stage `LGT.PatternGap.IsFluxStage` that do not change the operators.

* Energies that vanish are added to the list of the energies (`LGT.PatternGap.IsFluxStage.elim`).
  They are the places for the energies of a smaller scale.
* The term of the set `X` is assigned to a larger set `N X`
  (`LGT.PatternGap.IsFluxStage.enlarge`). The weight becomes smaller by the factor by which the
  sets grow. A term between the states without energy is then multiplied by the projection onto the
  states without energy in the larger set (`LGT.PatternGap.patternPart_enlarge`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B B' : Type*} [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {I' : B' → Finset 𝔼} {J v : ℝ} {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-! ### Energies that vanish -/

section Elim

variable (h) in
/-- The energies `h_b` and energies that vanish. -/
abbrev withZero (B' : Type*) : B ⊕ B' → (𝔼 → κ) → ℝ := Sum.elim h fun _ _ ↦ 0

omit [DecidableEq 𝔼] in
theorem energyLabel_withZero [DecidableEq 𝔼] (X : Finset 𝔼) (x : 𝔼 → κ) :
    energyLabel (withZero h B') (Sum.elim I I') X x = Sum.elim (energyLabel h I X x) 0 := by
  funext b
  rcases b with b | b
  · rfl
  · change (if I' b ⊆ X then (0 : ℝ) else 0) = 0
    exact ite_self _

theorem patternCut_withZero (X : Finset 𝔼) :
    patternCut (withZero h B') (Sum.elim I I') X = patternCut h I X := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [patternCut, patternCut, labelCut_apply, labelCut_apply, energyLabel_withZero]
  have h1 : (Sum.elim (energyLabel h I X x) (0 : B' → ℝ) = 0) ↔ energyLabel h I X x = 0 :=
    ⟨fun h0 ↦ funext fun b ↦ congrFun h0 (.inl b), fun h0 ↦ by
      rw [h0]; funext b; rcases b with b | b <;> rfl⟩
  simp only [h1]

theorem patternPart_withZero (X : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    patternPart (withZero h B') (Sum.elim I I') X A = patternPart h I X A := by
  rw [patternPart, patternPart, patternCut_withZero]

theorem creatorPart_withZero (X : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    creatorPart (withZero h B') (Sum.elim I I') X A = creatorPart h I X A := by
  rw [creatorPart, creatorPart, patternCut_withZero]

omit [DecidableEq 𝔼] in
theorem IsAdmissible.withZero (hA : IsAdmissible h I X A) :
    IsAdmissible (PatternGap.withZero h B') (Sum.elim I I') X A := fun b hb x y hxy ↦ by
  rcases b with b | b
  exacts [hA b hb x y hxy, rfl]

/-- The columns with respect to the longer list of energies. -/
theorem hasColumn_withZero {w : (B → ℝ) → ℝ} (hA : HasColumn (energyLabel h I X) 1 A w) :
    HasColumn (energyLabel (withZero h B') (Sum.elim I I') X) 1 A fun l ↦ w fun b ↦ l (.inl b) := by
  have h1 : (fun (l : B ⊕ B' → ℝ) b ↦ l (.inl b)) ∘
      energyLabel (withZero h B') (Sum.elim I I') X = energyLabel h I X := by
    funext x b
    simp only [Function.comp, energyLabel_withZero, Sum.elim_inl]
  refine HasColumn.refine (g := (1 : (B → ℝ) → ℝ)) (V := A) (w := w)
    (ℓ₂ := energyLabel (withZero h B') (Sum.elim I I') X)
    (f := fun (l : B ⊕ B' → ℝ) b ↦ l (.inl b)) (by rwa [h1])
    (fun _ ↦ zero_le_one) ?_
  intro l k k' hk h2 h3
  obtain ⟨x, y, hx, -, -⟩ := exists_of_labelCut_ne_zero h2
  obtain ⟨x', y', hx', -, -⟩ := exists_of_labelCut_ne_zero h3
  funext b
  rcases b with b | b
  · exact congrFun hk b
  · rw [← hx, ← hx', energyLabel_withZero, energyLabel_withZero]
    rfl

variable [Fintype B] [Fintype B'] [Fintype 𝔼]
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u : ℝ}

/-- **A stage with more energies.** -/
theorem IsFluxStage.elim (hs : IsFluxStage h I J 𝒞 c a u T τ k) :
    IsFluxStage (withZero h B') (Sum.elim I I') J 𝒞 c a u T τ k where
  bounded := ⟨hs.bounded.mem, hs.bounded.nonneg, fun X ↦
    (hasColumn_withZero (hs.bounded.column X)).mono fun l ↦ by
      refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (hs.bounded.nonneg X)
      rw [labelEnergy, labelEnergy, Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  isSelfAdjoint := hs.isSelfAdjoint
  creator_nonneg := hs.creator_nonneg
  creator_column X := by
    rw [creatorPart_withZero]
    exact hasColumn_withZero (hs.creator_column X)
  weight := hs.weight
  creator_weight := hs.creator_weight

end Elim

/-! ### Larger supports -/

section Enlarge

variable [Fintype 𝔼] {N : Finset 𝔼 → Finset 𝔼}

/-- The sum of the terms of the sets `X` with `N X = Y`. -/
def enlarge {M : Type*} [AddCommMonoid M] (N : Finset 𝔼 → Finset 𝔼) (T : Finset 𝔼 → M)
    (Y : Finset 𝔼) : M := ∑ X with N X = Y, T X

theorem sum_enlarge {M : Type*} [AddCommMonoid M] (T : Finset 𝔼 → M) :
    ∑ Y, enlarge N T Y = ∑ X, T X := Finset.sum_fiberwise Finset.univ N T

/-- **The weight for the larger sets.** -/
theorem HasWeight.enlarge {τ : Finset 𝔼 → ℝ} {c c' a : ℝ} (hw : HasWeight c τ a)
    (hτ : ∀ X, 0 ≤ τ X) (hN : ∀ X, c' * (N X).card ≤ c * X.card) {m : ℕ}
    (hm : ∀ e, ∃ M : Finset 𝔼, M.card ≤ m ∧ ∀ X, e ∈ N X → ∃ e' ∈ M, e' ∈ X) (ha : 0 ≤ a) :
    HasWeight c' (PatternGap.enlarge N τ) (m * a) := fun e ↦ by
  obtain ⟨M, hM, hMX⟩ := hm e
  have h0 : ∀ X, 0 ≤ Real.exp (c * X.card) * τ X := fun X ↦ mul_nonneg (Real.exp_pos _).le (hτ X)
  calc ∑ Y with e ∈ Y, Real.exp (c' * Y.card) * PatternGap.enlarge N τ Y
      = ∑ Y, ∑ X with N X = Y, if e ∈ N X then Real.exp (c' * (N X).card) * τ X else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        split_ifs with hY
        · rw [PatternGap.enlarge, Finset.mul_sum]
          refine Finset.sum_congr rfl fun X hX ↦ ?_
          rw [(Finset.mem_filter.1 hX).2, ite_eq_left hY]
        · refine (Finset.sum_eq_zero fun X hX ↦ ?_).symm
          rw [(Finset.mem_filter.1 hX).2, ite_eq_right hY]
    _ = ∑ X with e ∈ N X, Real.exp (c' * (N X).card) * τ X := by
        rw [Finset.sum_fiberwise Finset.univ N, Finset.sum_filter]
    _ ≤ ∑ X with e ∈ N X, Real.exp (c * X.card) * τ X := Finset.sum_le_sum fun X _ ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hN X)) (hτ X)
    _ ≤ ∑ e' ∈ M, ∑ X with e' ∈ X, Real.exp (c * X.card) * τ X := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun X _ ↦ ?_
        have h1 : ∀ e' ∈ M, 0 ≤ if e' ∈ X then Real.exp (c * X.card) * τ X else 0 := fun e' _ ↦ by
          split_ifs
          exacts [h0 X, le_rfl]
        split_ifs with hX
        · obtain ⟨e', he', hX'⟩ := hMX X hX
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum h1 he')
          rw [ite_eq_left hX']
        · exact Finset.sum_nonneg h1
    _ ≤ ∑ _e' ∈ M, a := Finset.sum_le_sum fun e' _ ↦ hw e'
    _ ≤ m * a := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) ha

/-- A term between the states without energy, for a larger set. -/
theorem patternPart_of_subset {Y : Finset 𝔼} (hXY : X ⊆ Y) (hA : IsAdmissible h I X A) :
    patternPart h I Y A = patternPart h I X A * patternCut h I Y := by
  have h1 := patternCut_mul_of_subset (h := h) (I := I) hXY
  have h2 := patternCut_mul_patternCut (h := h) (I := I) hXY
  have h3 := commute_patternPart_patternCut (h := h) (I := I) hXY hA
  have h4 : patternCut h I Y * patternCut h I Y = patternCut h I Y := patternCut_mul_self
  calc patternPart h I Y A = patternCut h I Y * patternCut h I X * A *
        (patternCut h I X * patternCut h I Y) := by rw [h1, h2, patternPart]
    _ = patternCut h I Y * patternPart h I X A * patternCut h I Y := by
        rw [patternPart]; simp only [mul_assoc]
    _ = _ := by rw [← h3, mul_assoc, h4]

/-- The creators for a larger set. -/
theorem creatorPart_of_subset {Y : Finset 𝔼} (hXY : X ⊆ Y) (hA : IsAdmissible h I X A) :
    creatorPart h I Y A = creatorPart h I X A * patternCut h I Y := by
  have h1 := patternPart_of_subset (h := h) (I := I) hXY hA
  have h2 := patternCut_mul_patternCut (h := h) (I := I) hXY
  have h3 : ∀ Z : Finset 𝔼, creatorPart h I Z A = A * patternCut h I Z - patternPart h I Z A :=
    fun Z ↦ by
      rw [creatorPart, patternPart]
  rw [h3, h3, sub_mul, ← h1, mul_assoc, h2]

variable [Fintype B] {𝒞 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ k : Finset 𝔼 → ℝ} {c a u : ℝ}

omit [Fintype B] in
theorem patternPart_enlarge (hN : ∀ X, X ⊆ N X) (hT : ∀ X, IsAdmissible h I X (T X))
    (Y : Finset 𝔼) : patternPart h I Y (enlarge N T Y) =
      enlarge N (fun X ↦ patternPart h I X (T X)) Y * patternCut h I Y := by
  rw [enlarge, enlarge, patternPart, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have h1 : X ⊆ Y := (Finset.mem_filter.1 hX).2 ▸ hN X
  exact patternPart_of_subset h1 (hT X)

omit [Fintype 𝔼] [Fintype B] in
theorem hasColumn_sum {ι : Type*} (s : Finset ι) {A : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {w : ι → (B → ℝ) → ℝ} (hA : ∀ i ∈ s, HasColumn (energyLabel h I X) 1 (A i) (w i)) :
    HasColumn (energyLabel h I X) 1 (∑ i ∈ s, A i) fun l ↦ ∑ i ∈ s, w i l := by
  classical
  induction s using Finset.induction_on with
  | empty => intro l F; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((hA i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)) fun _ ↦ zero_le_one).mono fun l ↦ ?_
    rw [Finset.sum_insert hi]

/-- **A stage with larger supports.** -/
theorem IsFluxStage.enlarge (hs : IsFluxStage h I J 𝒞 c a u T τ k)
    (hN : ∀ X, X ⊆ N X) (h𝒞 : ∀ X, IsAdmissible h I X (T X)) (h𝒞' : ∀ X, T X ∈ 𝒞' (N X)) {c' : ℝ}
    (hNc : ∀ X, c' * (N X).card ≤ c * X.card) {m : ℕ}
    (hm : ∀ e, ∃ M : Finset 𝔼, M.card ≤ m ∧ ∀ X, e ∈ N X → ∃ e' ∈ M, e' ∈ X) (ha : 0 ≤ a)
    (hu : 0 ≤ u) :
    IsFluxStage h I J 𝒞' c' (m * a) (m * u) (PatternGap.enlarge N T) (PatternGap.enlarge N τ)
      (PatternGap.enlarge N k) where
  bounded := ⟨fun Y ↦ Submodule.sum_mem _ fun X hX ↦ (Finset.mem_filter.1 hX).2 ▸ h𝒞' X,
    fun Y ↦ Finset.sum_nonneg fun X _ ↦ hs.bounded.nonneg X, fun Y ↦ by
      have h1 := hasColumn_sum (Finset.univ.filter fun X ↦ N X = Y) (h := h) (I := I) (X := Y)
        (A := T) (w := fun X l ↦ τ X * max (labelEnergy l) J) fun X hX ↦
          (hs.bounded.column X).enlarge (h𝒞 X) (hs.bounded.nonneg X)
            ((Finset.mem_filter.1 hX).2 ▸ hN X)
      exact h1.mono fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm⟩
  isSelfAdjoint Y := isSelfAdjoint_sum _ fun X _ ↦ hs.isSelfAdjoint X
  creator_nonneg Y := Finset.sum_nonneg fun X _ ↦ hs.creator_nonneg X
  creator_column Y := by
    have h0 : creatorPart h I Y (PatternGap.enlarge N T Y) =
        ∑ X with N X = Y, creatorPart h I Y (T X) := by
      simp only [PatternGap.enlarge, creatorPart, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_sub_distrib]
    rw [h0]
    have h1 := hasColumn_sum (Finset.univ.filter fun X ↦ N X = Y) (h := h) (I := I) (X := Y)
      (A := fun X ↦ creatorPart h I Y (T X)) (w := fun X _ ↦ k X * J) fun X hX ↦ by
        have hXY : X ⊆ Y := (Finset.mem_filter.1 hX).2 ▸ hN X
        have hcr : IsAdmissible h I X (creatorPart h I X (T X)) := fun b hb x y hxy ↦ by
          refine h𝒞 X b hb x y fun h0 ↦ hxy ?_
          classical
          rw [creatorPart]
          change (1 - patternCut h I X) (T X (patternCut h I X (ketL2 y))) x = 0
          rw [patternCut_ketL2]
          split_ifs
          · change T X (ketL2 y) x - patternCut h I X (T X (ketL2 y)) x = 0
            rw [patternCut, labelCut_apply, h0, ite_self, sub_zero]
          · rw [map_zero, map_zero]; rfl
        have h2 := hasColumn_enlarge hcr hXY (fun _ ↦ zero_le_one) (hs.creator_column X)
        rw [creatorPart_of_subset hXY (h𝒞 X)]
        intro l F
        refine le_trans (Finset.sum_le_sum fun l' _ ↦ ?_) (h2 l F)
        refine mul_le_mul_of_nonneg_left ?_ zero_le_one
        by_cases hl : l = 0
        · subst hl
          have h3 : patternCut h I Y * labelCut (energyLabel h I Y) 0 =
              labelCut (energyLabel h I Y) 0 := patternCut_mul_self
          rw [mul_assoc, mul_assoc, h3, ← mul_assoc]
        · have h3 : patternCut h I Y * labelCut (energyLabel h I Y) l = 0 :=
            labelCut_mul_of_ne (Ne.symm hl)
          rw [mul_assoc, mul_assoc, h3, mul_zero, mul_zero, norm_zero]
          exact norm_nonneg _
    exact h1.mono fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm
  weight := hs.weight.enlarge hs.bounded.nonneg hNc hm ha
  creator_weight := hs.creator_weight.enlarge hs.creator_nonneg hNc hm hu

end Enlarge

end PatternGap

end LGT

end
