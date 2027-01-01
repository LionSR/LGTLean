/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveStar
import LGTLean.Reduction.EffectiveSymmetry

/-!
# The effective terms of a part of a system

Let `φ : 𝔼' ↪ 𝔼` be an embedding of the sites of a small system into those of a large one, and let
`y` be a configuration of the large system. A configuration `z` of the small system is extended by
`y` to the other sites (`LGT.PatternGap.extendEmb`), which gives an isometry between the spaces of
wave functions (`LGT.PatternGap.extendL2ᵢ`). Let the energies of the large system whose sites are in
the image be those of the small system (`LGT.PatternGap.IsSubsystem`), and let the family `T` of
operators of the large system extend the family `T'` of the small one: `T` vanishes on the sets that
are not in the image, and the isometry intertwines `T_{φ X}` with `T'_X`, and their adjoints
(`LGT.PatternGap.IsExtension`).

Then the same is true for the families of the effective terms
(`LGT.PatternGap.IsSubsystem.effectiveTerms`), and the energies in the orders two to four agree
(`LGT.PatternGap.IsSubsystem.expectation_effectiveTerms`). So the energies of couplings on a few
sites do not depend on the size of the system that contains them.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 𝔼' κ B B' : Type*}

/-- **The extension of a configuration** by `y`. -/
def extendEmb (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) : (𝔼' → κ) ↪ (𝔼 → κ) :=
  ⟨fun z ↦ Function.extend φ z y, fun z z' h ↦ funext fun c ↦ by
    have h1 := congrFun h (φ c)
    beta_reduce at h1
    rwa [φ.injective.extend_apply, φ.injective.extend_apply] at h1⟩

theorem extendEmb_apply (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) (z : 𝔼' → κ) (c : 𝔼') :
    extendEmb φ y z (φ c) = z c := φ.injective.extend_apply _ _ _

theorem extendEmb_apply_of_notMem (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) (z : 𝔼' → κ) {c : 𝔼}
    (hc : ¬∃ c', φ c' = c) : extendEmb φ y z c = y c := Function.extend_apply' _ _ _ hc

theorem extendEmb_comp (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) : extendEmb φ y (y ∘ φ) = y := by
  funext c
  by_cases hc : ∃ c', φ c' = c
  · obtain ⟨c', rfl⟩ := hc
    exact extendEmb_apply φ y _ c'
  · exact extendEmb_apply_of_notMem φ y _ hc

/-- **The isometry of the extension** by a configuration. -/
abbrev extendL2ᵢ (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) : ConfigL2 𝔼' κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ :=
  embedL2 (extendEmb φ y)

/-! ### Operators -/

/-- **An operator of the large system extends one of the small system**, together with the
adjoints. -/
structure Extends (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (A' : ConfigL2 𝔼' κ →L[ℂ] ConfigL2 𝔼' κ) : Prop where
  apply : ∀ f, A (extendL2ᵢ φ y f) = extendL2ᵢ φ y (A' f)
  star_apply : ∀ f, star A (extendL2ᵢ φ y f) = extendL2ᵢ φ y (star A' f)

namespace Extends

variable {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → κ} {A C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {A' C' : ConfigL2 𝔼' κ →L[ℂ] ConfigL2 𝔼' κ}

theorem zero : Extends φ y (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) 0 where
  apply f := (map_zero (extendL2ᵢ φ y)).symm
  star_apply f := by rw [star_zero, star_zero]; exact (map_zero (extendL2ᵢ φ y)).symm

theorem star (h : Extends φ y A A') : Extends φ y (star A) (star A') where
  apply := h.star_apply
  star_apply f := by rw [star_star, star_star]; exact h.apply f

theorem add (h : Extends φ y A A') (h' : Extends φ y C C') : Extends φ y (A + C) (A' + C') where
  apply f := by rw [_root_.add_apply, _root_.add_apply, h.apply, h'.apply, map_add]
  star_apply f := by
    rw [star_add, star_add, _root_.add_apply, _root_.add_apply, h.star_apply, h'.star_apply,
      map_add]

theorem sub (h : Extends φ y A A') (h' : Extends φ y C C') : Extends φ y (A - C) (A' - C') where
  apply f := by rw [_root_.sub_apply, _root_.sub_apply, h.apply, h'.apply, map_sub]
  star_apply f := by
    rw [star_sub, star_sub, _root_.sub_apply, _root_.sub_apply, h.star_apply, h'.star_apply,
      map_sub]

theorem smul (h : Extends φ y A A') (z : ℂ) : Extends φ y (z • A) (z • A') where
  apply f := by rw [_root_.smul_apply, _root_.smul_apply, h.apply, map_smul]
  star_apply f := by
    rw [star_smul, star_smul, _root_.smul_apply, _root_.smul_apply, h.star_apply, map_smul]

theorem mul (h : Extends φ y A A') (h' : Extends φ y C C') : Extends φ y (A * C) (A' * C') where
  apply f := by
    change A (C _) = extendL2ᵢ φ y (A' (C' f))
    rw [h'.apply, h.apply]
  star_apply f := by
    rw [star_mul, star_mul]
    change Star.star C (Star.star A _) = extendL2ᵢ φ y (Star.star C' (Star.star A' f))
    rw [h.star_apply, h'.star_apply]

/-- Sums over a set of indices and over the image of an embedding. -/
theorem sum {ι ι' : Type*} [Fintype ι] [Fintype ι'] {j : ι' → ι} (hj : Function.Injective j)
    {F : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {F' : ι' → ConfigL2 𝔼' κ →L[ℂ] ConfigL2 𝔼' κ}
    (h0 : ∀ i ∉ Set.range j, F i = 0) (h : ∀ i, Extends φ y (F (j i)) (F' i)) :
    Extends φ y (∑ i, F i) (∑ i, F' i) := by
  rw [← Fintype.sum_of_injective j hj (fun i ↦ F (j i)) F h0 fun _ ↦ rfl]
  constructor
  · intro f
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).apply f
  · intro f
    rw [star_sum, star_sum, _root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).star_apply f

/-- **Functions of the configuration.** -/
theorem of_diagonal {g : (𝔼 → κ) → ℂ} {g' : (𝔼' → κ) → ℂ} (hA : ∀ ψ x, A ψ x = g x * ψ x)
    (hA' : ∀ ψ x, A' ψ x = g' x * ψ x) (hs : IsSelfAdjoint A) (hs' : IsSelfAdjoint A')
    (hg : ∀ z, g (extendEmb φ y z) = g' z) : Extends φ y A A' := by
  have key : ∀ f, A (extendL2ᵢ φ y f) = extendL2ᵢ φ y (A' f) := fun f ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [hA]
    by_cases hx : ∃ z, extendEmb φ y z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [embedL2_apply_map, embedL2_apply_map, hA', hg]
    · rw [embedL2_apply_of_notMem _ _ fun z h ↦ hx ⟨z, h⟩,
        embedL2_apply_of_notMem _ _ fun z h ↦ hx ⟨z, h⟩, mul_zero]
  exact ⟨key, fun f ↦ by rw [hs.star_eq, hs'.star_eq]; exact key f⟩

end Extends

/-! ### Families -/

/-- **A family of the large system extends one of the small system**: it vanishes on the sets that
are not in the image, and its operators on the image extend those of the small system. -/
structure IsExtension (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) (T : OpFamily 𝔼 κ) (T' : OpFamily 𝔼' κ) : Prop where
  zero : ∀ X, (¬∃ X' : Finset 𝔼', X'.map φ = X) → T X = 0
  extend : ∀ X' : Finset 𝔼', Extends φ y (T (X'.map φ)) (T' X')

namespace IsExtension

variable {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → κ} {S T V : OpFamily 𝔼 κ} {S' T' V' : OpFamily 𝔼' κ}

theorem add (h : IsExtension φ y T T') (h' : IsExtension φ y V V') :
    IsExtension φ y (T + V) (T' + V') where
  zero X hX := by rw [Pi.add_apply, h.zero X hX, h'.zero X hX, add_zero]
  extend X' := (h.extend X').add (h'.extend X')

theorem sub (h : IsExtension φ y T T') (h' : IsExtension φ y V V') :
    IsExtension φ y (T - V) (T' - V') where
  zero X hX := by rw [Pi.sub_apply, h.zero X hX, h'.zero X hX, sub_zero]
  extend X' := (h.extend X').sub (h'.extend X')

theorem smul (h : IsExtension φ y T T') (r : ℝ) : IsExtension φ y (r • T) (r • T') where
  zero X hX := by rw [Pi.smul_apply, h.zero X hX, smul_zero]
  extend X' := (h.extend X').smul (r : ℂ)

/-- Finite sums over an embedded set of indices. -/
theorem sum {ι ι' : Type*} (j : ι' ↪ ι) (R : Finset ι') {F : ι → OpFamily 𝔼 κ}
    {F' : ι' → OpFamily 𝔼' κ} (h : ∀ i ∈ R, IsExtension φ y (F (j i)) (F' i)) :
    IsExtension φ y (∑ i ∈ R.map j, F i) (∑ i ∈ R, F' i) := by
  classical
  rw [Finset.sum_map]
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ rfl, fun _ ↦ Extends.zero⟩
  | insert i R hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

variable [Fintype 𝔼] [Fintype 𝔼'] [DecidableEq 𝔼] [DecidableEq 𝔼']

/-- The commutators of the families. -/
theorem commMap (h : IsExtension φ y S S') (h' : IsExtension φ y V V') :
    IsExtension φ y (PatternGap.commMap S V) (PatternGap.commMap S' V') where
  zero Z hZ := by
    change commFamily S V Z = 0
    refine Finset.sum_eq_zero fun X _ ↦ Finset.sum_eq_zero fun Y _ ↦ ?_
    split_ifs with hXY
    · by_cases hX : ∃ X' : Finset 𝔼', X'.map φ = X
      · by_cases hY : ∃ Y' : Finset 𝔼', Y'.map φ = Y
        · obtain ⟨X', rfl⟩ := hX
          obtain ⟨Y', rfl⟩ := hY
          exact absurd ⟨X' ∪ Y', by rw [Finset.map_union]; exact hXY.1⟩ hZ
        · rw [h'.zero Y hY, mul_zero, zero_mul, sub_zero]
      · rw [h.zero X hX, mul_zero, zero_mul, sub_zero]
    · rfl
  extend Z' := by
    change Extends φ y (commFamily S V _) (commFamily S' V' Z')
    have hj : Function.Injective fun X : Finset 𝔼' ↦ X.map φ := Finset.map_injective φ
    refine Extends.sum hj (fun X hX ↦ Finset.sum_eq_zero fun Y _ ↦ ?_) fun X' ↦
      Extends.sum hj (fun Y hY ↦ ?_) fun Y' ↦ ?_
    · rw [h.zero X fun ⟨X', h1⟩ ↦ hX ⟨X', h1⟩, mul_zero, zero_mul, sub_zero, ite_self]
    · rw [h'.zero Y fun ⟨Y', h1⟩ ↦ hY ⟨Y', h1⟩, mul_zero, zero_mul, sub_zero, ite_self]
    · have h1 : (X'.map φ ∪ Y'.map φ = Z'.map φ ∧ (X'.map φ ∩ Y'.map φ).Nonempty) ↔
          (X' ∪ Y' = Z' ∧ (X' ∩ Y').Nonempty) := by
        rw [← Finset.map_union, ← Finset.map_inter, Finset.map_nonempty, hj.eq_iff]
      simp only [h1]
      split_ifs
      · exact ((h.extend X').mul (h'.extend Y')).sub ((h'.extend Y').mul (h.extend X'))
      · exact Extends.zero

/-- **The expectations agree.** -/
theorem expectation_eq (h : IsExtension φ y T T') :
    expectation y T = expectation (y ∘ φ) T' := by
  change ∑ X, (T X (ketL2 y) y).re = ∑ X, (T' X (ketL2 (y ∘ φ)) (y ∘ φ)).re
  rw [← Fintype.sum_of_injective (fun X : Finset 𝔼' ↦ X.map φ) (Finset.map_injective φ)
    (fun X ↦ (T (X.map φ) (ketL2 y) y).re) _
    (fun X hX ↦ by rw [h.zero X fun ⟨X', h1⟩ ↦ hX ⟨X', h1⟩]; rfl) fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have h1 := (h.extend X).apply (ketL2 (y ∘ φ))
  rw [embedL2_ketL2, extendEmb_comp] at h1
  rw [h1]
  conv_lhs => rw [← extendEmb_comp φ y]
  rw [extendEmb_comp φ y]
  have h2 := embedL2_apply_map (extendEmb φ y) (T' X (ketL2 (y ∘ φ))) (y ∘ φ)
  rw [extendEmb_comp] at h2
  rw [h2]

end IsExtension

/-! ### The energies -/

variable [Fintype 𝔼] [Fintype 𝔼'] [DecidableEq 𝔼] [DecidableEq 𝔼'] [Fintype B] [Fintype B']
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {h' : B' → (𝔼' → κ) → ℝ} {I' : B' → Finset 𝔼'}
  {φ : 𝔼' ↪ 𝔼} {y : 𝔼 → κ} {ψ : B' → B}

/-- **The energies of a subsystem**: `ψ` embeds the energies of the small system into those of the
large one, and every energy whose sites are in the image comes from the small system. -/
structure IsSubsystem (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (h' : B' → (𝔼' → κ) → ℝ)
    (I' : B' → Finset 𝔼') (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → κ) (ψ : B' → B) : Prop where
  injective : Function.Injective ψ
  support : ∀ b, I (ψ b) = (I' b).map φ
  energy : ∀ b z, h (ψ b) (extendEmb φ y z) = h' b z
  mem_range : ∀ b (X : Finset 𝔼'), I b ⊆ X.map φ → b ∈ Set.range ψ

namespace IsSubsystem

variable (hs : IsSubsystem h I h' I' φ y ψ)

include hs

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem energyLabel_eq (X : Finset 𝔼') (z : 𝔼' → κ) (b : B') :
    energyLabel h I (X.map φ) (extendEmb φ y z) (ψ b) = energyLabel h' I' X z b := by
  simp only [energyLabel, hs.support, Finset.map_subset_map, hs.energy]

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem energyLabel_of_notMem (X : Finset 𝔼') (x : 𝔼 → κ) {b : B} (hb : b ∉ Set.range ψ) :
    energyLabel h I (X.map φ) x b = 0 :=
  ite_eq_right fun h1 ↦ hb (hs.mem_range b X h1)

omit [Fintype 𝔼] [Fintype 𝔼'] in
theorem labelEnergy_eq (X : Finset 𝔼') (z : 𝔼' → κ) :
    labelEnergy (energyLabel h I (X.map φ) (extendEmb φ y z)) =
      labelEnergy (energyLabel h' I' X z) :=
  (Fintype.sum_of_injective ψ hs.injective _ _
    (fun b hb ↦ by rw [hs.energyLabel_of_notMem X _ hb, abs_zero])
    fun b ↦ by rw [hs.energyLabel_eq]).symm

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem patternCut (X : Finset 𝔼') :
    Extends φ y (patternCut h I (X.map φ)) (patternCut h' I' X) := by
  classical
  refine Extends.of_diagonal (g := fun x ↦ if energyLabel h I (X.map φ) x = 0 then 1 else 0)
    (g' := fun x ↦ if energyLabel h' I' X x = 0 then 1 else 0) (fun f x ↦ ?_) (fun f x ↦ ?_)
    star_patternCut star_patternCut fun z ↦ ?_
  · rw [PatternGap.patternCut, labelCut_apply]; split_ifs <;> simp
  · rw [PatternGap.patternCut, labelCut_apply]; split_ifs <;> simp
  · have h1 : energyLabel h I (X.map φ) (extendEmb φ y z) = 0 ↔ energyLabel h' I' X z = 0 := by
      constructor <;> intro h0 <;> funext b
      · rw [← hs.energyLabel_eq, h0]; rfl
      · by_cases hb : b ∈ Set.range ψ
        · obtain ⟨b, rfl⟩ := hb
          rw [hs.energyLabel_eq, h0]; rfl
        · exact hs.energyLabel_of_notMem X _ hb
    simp only [h1]

variable {J : ℝ} (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
  (hh' : ∀ b x, h' b x = 0 ∨ J ≤ h' b x)

omit [Fintype 𝔼] [Fintype 𝔼'] in
theorem invEnergy (X : Finset 𝔼') : Extends φ y (invEnergy h I (X.map φ) J hJ hh)
    (invEnergy h' I' X J hJ hh') :=
  Extends.of_diagonal (fun f x ↦ invEnergy_apply hJ hh f x) (fun f x ↦ invEnergy_apply hJ hh' f x)
    (isSelfAdjoint_mulOp _ _ _) (isSelfAdjoint_mulOp _ _ _) fun z ↦ by rw [hs.labelEnergy_eq]

variable {T V : OpFamily 𝔼 κ} {T' V' : OpFamily 𝔼' κ}

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem creatorPart (hT : IsExtension φ y T T') (X : Finset 𝔼') :
    Extends φ y (creatorPart h I (X.map φ) (T (X.map φ))) (creatorPart h' I' X (T' X)) :=
  ((hT.extend X).mul (hs.patternCut X)).sub
    (((hs.patternCut X).mul (hT.extend X)).mul (hs.patternCut X))

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] hs in
theorem creatorPart_zero (X : Finset 𝔼) : PatternGap.creatorPart h I X
    (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 0 := by
  simp [PatternGap.creatorPart]

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem creatorMap (hT : IsExtension φ y T T') :
    IsExtension φ y (creatorMap h I T) (creatorMap h' I' T') where
  zero X hX := by
    change PatternGap.creatorPart h I X (T X) + star (PatternGap.creatorPart h I X (T X)) = 0
    rw [hT.zero X hX, creatorPart_zero, star_zero, add_zero]
  extend X := (hs.creatorPart hT X).add (hs.creatorPart hT X).star

omit [Fintype 𝔼] [Fintype 𝔼'] in
theorem generatorMap (hT : IsExtension φ y T T') :
    IsExtension φ y (generatorMap I hJ hh T) (generatorMap I' hJ hh' T') where
  zero X hX := by
    change PatternGap.invEnergy h I X J hJ hh * PatternGap.creatorPart h I X (T X) -
      star (PatternGap.invEnergy h I X J hJ hh * PatternGap.creatorPart h I X (T X)) = 0
    rw [hT.zero X hX, creatorPart_zero, mul_zero, star_zero, sub_zero]
  extend X :=
    ((hs.invEnergy hJ hh hh' X).mul (hs.creatorPart hT X)).sub
      ((hs.invEnergy hJ hh hh' X).mul (hs.creatorPart hT X)).star

omit [Fintype 𝔼] [Fintype 𝔼'] [Fintype B] [Fintype B'] in
theorem diagonalMap (hT : IsExtension φ y T T') :
    IsExtension φ y (diagonalMap h I T) (diagonalMap h' I' T') :=
  hT.sub (hs.creatorMap hT)

theorem stepMap (hT : IsExtension φ y T T') (hV : IsExtension φ y V V') :
    IsExtension φ y (stepMap I hJ hh T V) (stepMap I' hJ hh' T' V') :=
  (hs.generatorMap hJ hh hh' hT).commMap hV

/-- **The effective terms of the large system extend those of the small one.** -/
theorem effectiveTerms (hT : IsExtension φ y T T') :
    IsExtension φ y (effectiveTerms I hJ hh T) (effectiveTerms I' hJ hh' T') := by
  have hc := hs.creatorMap hT
  have hd := hs.diagonalMap hT
  have step := fun {V : OpFamily 𝔼 κ} {V' : OpFamily 𝔼' κ} (hV : IsExtension φ y V V') ↦
    hs.stepMap hJ hh hh' hT hV
  have h2 : IsExtension φ y (secondMap I hJ hh T T) (secondMap I' hJ hh' T' T') := by
    rw [secondMap_apply, secondMap_apply]
    exact step (hd.add (hc.smul (2⁻¹ : ℝ)))
  rw [effectiveTerms_eq_words, effectiveTerms_eq_words]
  exact ((step (hc.smul _)).add (step (step ((hd.smul _).add (hc.smul _))))).add
    ((step (step (step ((hd.smul _).add (hc.smul _))))).add
      (hs.stepMap hJ hh hh' h2 ((hs.creatorMap h2).smul _)))

/-- **The energy in the orders two to four** is that of the small system. -/
theorem expectation_effectiveTerms (hT : IsExtension φ y T T') :
    expectation y (PatternGap.effectiveTerms I hJ hh T) =
      expectation (y ∘ φ) (PatternGap.effectiveTerms I' hJ hh' T') :=
  (hs.effectiveTerms hJ hh hh' hT).expectation_eq

end IsSubsystem

end PatternGap

end LGT

end
