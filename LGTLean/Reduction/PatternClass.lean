/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StarCover
import LGTLean.Reduction.PatternBalance
import LGTLean.Reduction.TwoPatterns

/-!
# Local operators on a class of sets, and two patterns on unions of stars

* `LGT.PatternGap.classSpace`: the spaces `𝒞_X` for the sets `X` of a class, and zero for the other
  sets. If the class is closed under unions of sets that meet, the hypotheses of the recursion above
  patterns remain true (`LGT.PatternGap.IsPatternSpace.classSpace`).
* `LGT.PatternGap.eq_or_eq_of_connectedUnions`: a configuration that is one of two patterns on every
  star is one of them on a connected union of stars, if any two stars that meet have a common site
  where the patterns differ.
* `LGT.PatternGap.patternCut_apply_of_separates`: an even operator on `X` that does not change the
  energies that are not inside `X` has no matrix element between two patterns, if one of these
  energies tells them apart.

These are the conditions of `LGT.PatternGap.IsBalancedPair` on the small sets. The file mentions no
gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {𝒮 : Set (Finset 𝔼)}
  {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {n₀ : ℕ}

/-! ### The spaces on a class of sets -/

open Classical in
/-- The spaces `𝒞_X` for the sets of the class `𝒮`, and zero for the other sets. -/
def classSpace (𝒮 : Set (Finset 𝔼))
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (X : Finset 𝔼) :
    Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  if X ∈ 𝒮 then 𝒞 X else ⊥

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem classSpace_of_mem (hX : X ∈ 𝒮) : classSpace 𝒮 𝒞 X = 𝒞 X := by
  rw [classSpace, ite_eq_left hX]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem classSpace_of_notMem (hX : X ∉ 𝒮) : classSpace 𝒮 𝒞 X = ⊥ := by
  rw [classSpace, ite_eq_right hX]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem classSpace_le (X : Finset 𝔼) : classSpace 𝒮 𝒞 X ≤ 𝒞 X := by
  by_cases hX : X ∈ 𝒮
  · rw [classSpace_of_mem hX]
  · rw [classSpace_of_notMem hX]; exact bot_le

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem mem_of_classSpace_ne_bot (h : classSpace 𝒮 𝒞 X ≠ ⊥) : X ∈ 𝒮 := by
  by_contra h1
  exact h (classSpace_of_notMem h1)

omit [Fintype 𝔼] in
/-- **The local spaces on a class** that is closed under unions of sets that meet. -/
theorem IsLocalSpace.classSpace (h𝒞 : IsLocalSpace h I 𝒞)
    (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) :
    IsLocalSpace h I (PatternGap.classSpace 𝒮 𝒞) where
  isClosed X := by
    by_cases hX : X ∈ 𝒮
    · rw [classSpace_of_mem hX]; exact h𝒞.isClosed X
    · rw [classSpace_of_notMem hX, Submodule.bot_coe]; exact isClosed_singleton
  admissible X A hA := h𝒞.admissible X A (classSpace_le X hA)
  star_mem X A hA := by
    by_cases hX : X ∈ 𝒮
    · rw [classSpace_of_mem hX] at hA ⊢; exact h𝒞.star_mem X A hA
    · rw [classSpace_of_notMem hX, Submodule.mem_bot] at hA ⊢; rw [hA, star_zero]
  mul_mem X Y hXY A hA A' hA' := by
    by_cases hX : X ∈ 𝒮
    · by_cases hY : Y ∈ 𝒮
      · rw [classSpace_of_mem hX] at hA
        rw [classSpace_of_mem hY] at hA'
        rw [classSpace_of_mem (h𝒮 X hX Y hY hXY)]
        exact h𝒞.mul_mem X Y hXY A hA A' hA'
      · rw [classSpace_of_notMem hY, Submodule.mem_bot] at hA'
        rw [hA', mul_zero]; exact zero_mem _
    · rw [classSpace_of_notMem hX, Submodule.mem_bot] at hA
      rw [hA, zero_mul]; exact zero_mem _
  commute X Y hXY A hA A' hA' :=
    h𝒞.commute X Y hXY A (classSpace_le X hA) A' (classSpace_le Y hA')

/-- **The hypotheses of the recursion for the spaces on a class.** -/
theorem IsPatternSpace.classSpace [Fintype B] (h𝒞 : IsPatternSpace h I 𝒞 n₀)
    (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) :
    IsPatternSpace h I (PatternGap.classSpace 𝒮 𝒞) n₀ where
  toIsLocalSpace := h𝒞.toIsLocalSpace.classSpace h𝒮
  diagonal_mul X A hA D g hD := by
    by_cases hX : X ∈ 𝒮
    · rw [classSpace_of_mem hX] at hA ⊢; exact h𝒞.diagonal_mul X A hA D g hD
    · rw [classSpace_of_notMem hX, Submodule.mem_bot] at hA ⊢; rw [hA, mul_zero]
  scalar X hX A hA hAs := by
    by_cases hX' : X ∈ 𝒮
    · rw [classSpace_of_mem hX'] at hA ⊢; exact h𝒞.scalar X hX A hA hAs
    · rw [classSpace_of_notMem hX', Submodule.mem_bot] at hA
      rw [hA]
      exact ⟨0, by simp [patternPart], by simp⟩

omit [Fintype 𝔼] in
/-- **The terms on larger sets**: if the operators `T_X` are zero for the `X` outside a class `𝒮`,
and `N X` is in the class `𝒮'` for `X ∈ 𝒮`, the terms are in the spaces of the class `𝒮'`. -/
theorem mem_classSpace_of_mem {𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {𝒮' : Set (Finset 𝔼)} {N : Finset 𝔼 → Finset 𝔼} (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, A ∈ 𝒞' (N X))
    (hN : ∀ X ∈ 𝒮, N X ∈ 𝒮') (hA : A ∈ classSpace 𝒮 𝒞 X) : A ∈ classSpace 𝒮' 𝒞' (N X) := by
  by_cases hX : X ∈ 𝒮
  · rw [classSpace_of_mem hX] at hA
    rw [classSpace_of_mem (hN X hX)]
    exact h𝒞 X A hA
  · rw [classSpace_of_notMem hX, Submodule.mem_bot] at hA
    rw [hA]; exact zero_mem _

/-! ### Two patterns -/

omit [Fintype 𝔼] in
/-- **The patterns on a connected union of stars.** -/
theorem eq_or_eq_of_connectedUnions {Z : Type*} {T : Z → Finset 𝔼} {p₀ p₁ x : 𝔼 → κ}
    (hX : X ∈ connectedUnions T)
    (hdiff : ∀ z z', z ≠ z' → (T z ∩ T z').Nonempty → ∃ e ∈ T z ∩ T z', p₀ e ≠ p₁ e)
    (hx : ∀ z, T z ⊆ X → (∀ e ∈ T z, x e = p₀ e) ∨ ∀ e ∈ T z, x e = p₁ e) :
    (∀ e ∈ X, x e = p₀ e) ∨ ∀ e ∈ X, x e = p₁ e := by
  obtain ⟨Q, hQ, key⟩ := exists_cover_of_mem_connectedUnions hX
  have hsub : ∀ z ∈ Q, T z ⊆ X := fun z hz ↦ hQ ▸ Finset.subset_biUnion_of_mem T hz
  have hstep : ∀ q q' : 𝔼 → κ, (∀ z, T z ⊆ X → (∀ e ∈ T z, x e = q e) ∨ ∀ e ∈ T z, x e = q' e) →
      (∀ z z', z ≠ z' → (T z ∩ T z').Nonempty → ∃ e ∈ T z ∩ T z', q e ≠ q' e) →
      ∀ z z', T z ⊆ X → T z' ⊆ X → (T z ∩ T z').Nonempty → z ≠ z' →
        (∀ e ∈ T z, x e = q e) → ∀ e ∈ T z', x e = q e := by
    intro q q' hq hqq z z' hz hz' hzz hne h1
    rcases hq z' hz' with h2 | h2
    · exact h2
    · obtain ⟨e, he, hne'⟩ := hqq z z' hne hzz
      obtain ⟨h3, h4⟩ := Finset.mem_inter.1 he
      exact absurd ((h1 e h3).symm.trans (h2 e h4)) hne'
  rcases Q.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · refine .inl fun e he ↦ ?_
    rw [hQ] at he
    simp at he
  rcases hx z (hsub z hz) with h1 | h1
  · refine .inl fun e he ↦ ?_
    rw [hQ] at he
    obtain ⟨z', hz', hez'⟩ := Finset.mem_biUnion.1 he
    exact key (fun z ↦ ∀ e ∈ T z, x e = p₀ e) (hstep p₀ p₁ hx hdiff) z hz h1 z' hz' e hez'
  · refine .inr fun e he ↦ ?_
    rw [hQ] at he
    obtain ⟨z', hz', hez'⟩ := Finset.mem_biUnion.1 he
    exact key (fun z ↦ ∀ e ∈ T z, x e = p₁ e) (hstep p₁ p₀ (fun z hz ↦ (hx z hz).symm)
      fun z z' h1 h2 ↦ (hdiff z z' h1 h2).imp fun e he ↦ ⟨he.1, he.2.symm⟩) z hz h1 z' hz' e hez'

/-- **There is no matrix element between two patterns.** Let `A` be an even operator on `X` that
does not change the energies that are not inside `X`. Let `x` have no energy inside `X` and agree
with `q` there, and let every other configuration `y` without energy inside `X` that agrees with
`x` outside `X` differ from `x` in an energy that is not inside `X`. Then `P_X A` maps the state of
`x` to a multiple of itself. -/
theorem patternCut_apply_of_separates {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]
    (hA : A ∈ fermionRegion p r X) (hAa : IsAdmissible h I X A) {x q : 𝔼 → κ}
    (hx : ∀ b, I b ⊆ X → h b x = 0) (hxq : ∀ e ∈ X, x e = q e)
    (hsep : ∀ y : 𝔼 → κ, y ≠ x → (∀ e ∉ X, y e = x e) → (∀ b, I b ⊆ X → h b y = 0) →
      ∃ b, ¬I b ⊆ X ∧ h b y ≠ h b x) :
    patternCut h I X (A (ketL2 x)) = A (ketL2 q) q • ketL2 x := by
  classical
  refine lp.ext (funext fun y ↦ ?_)
  rw [patternCut, labelCut_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left, ite_eq_left rfl, mul_one]
    · exact apply_self_congr hA hxq
    · funext b
      rw [energyLabel]
      split_ifs with hb
      exacts [hx b hb, rfl]
  rw [ite_eq_right hyx, mul_zero]
  split_ifs with hy
  swap
  · rfl
  by_contra hne
  obtain ⟨b, hb, hb'⟩ := hsep y hyx (fun e he ↦ by
    by_contra h1
    exact hne (apply_eq_zero_of_mem_fermionRegion hA ⟨e, he, h1⟩)) fun b hb ↦ by
      have h1 := congrFun hy b
      rwa [energyLabel, ite_eq_left hb] at h1
  exact hb' (hAa b hb y x hne)

end PatternGap

end LGT

end
