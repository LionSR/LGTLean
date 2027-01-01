/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTwoSteps

/-!
# The effective terms as sums over words, and their symmetries

The effective terms of `LGTLean/Reduction/FluxTwoSteps.lean` are, in the family `T` of the
perturbation, the sum of forms of the degrees two, three and four that are additive in each of
their arguments (`LGT.PatternGap.wordTwo`, `LGT.PatternGap.wordThree`, `LGT.PatternGap.wordFour`,
`LGT.PatternGap.effectiveTerms_eq_words`).

A unitary operator `W` together with a permutation `π` of the sites that carries the energies along
(`LGT.PatternGap.IsEnergySymmetry`) acts on the families by `(φ T)_{π X} = W T_X W^*`
(`LGT.PatternGap.conjFamily`), and the forms are equivariant (`LGT.PatternGap.wordTwo_conjFamily`
and so on). With `π = 1` this gives selection rules, for example from the centre of the gauge group;
with a translation it gives the translation invariance of the effective terms.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ}
  {S T V T₁ T₂ T₃ T₄ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-! ### The operations as linear maps -/

variable (𝔼 κ) in
/-- The families of operators. -/
abbrev OpFamily : Type _ := Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPart_smul (X : Finset 𝔼) (z : ℂ) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    creatorPart h I X (z • A) = z • creatorPart h I X A := by
  simp only [creatorPart, smul_mul_assoc, mul_smul_comm, smul_sub]

variable (h I) in
/-- The creators and their adjoints, as a real linear map on the families. -/
def creatorMap : OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ where
  toFun T := creatorPair h I T
  map_add' _ _ := creatorPair_add
  map_smul' r T := funext fun X ↦ by
    change creatorPart h I X ((r : ℂ) • T X) + star (creatorPart h I X ((r : ℂ) • T X)) =
      (r : ℂ) • creatorPair h I T X
    rw [creatorPart_smul, star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add]
    rfl

variable (I) in
/-- The generator, as a real linear map on the families. -/
def generatorMap (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ where
  toFun T := fluxGenerator I hJ hh T
  map_add' _ _ := fluxGenerator_add hJ hh
  map_smul' r T := funext fun X ↦ by
    change invEnergy h I X J hJ hh * creatorPart h I X ((r : ℂ) • T X) -
      star (invEnergy h I X J hJ hh * creatorPart h I X ((r : ℂ) • T X)) =
        (r : ℂ) • fluxGenerator I hJ hh T X
    rw [creatorPart_smul, mul_smul_comm, star_smul, Complex.star_def, Complex.conj_ofReal,
      ← smul_sub]
    rfl

/-- The commutator of families, as a real bilinear map. -/
def commMap : OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ :=
  LinearMap.mk₂ ℝ commFamily (fun _ _ _ ↦ funext fun Z ↦ commFamily_add_left Z)
    (fun r S V ↦ funext fun Z ↦ by
      simp only [commFamily, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
      split_ifs
      · rw [smul_mul_assoc, mul_smul_comm, smul_sub]
      · rw [smul_zero])
    (fun _ _ _ ↦ funext fun Z ↦ commFamily_add_right Z)
    (fun r S V ↦ funext fun Z ↦ by
      simp only [commFamily, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
      split_ifs
      · rw [smul_mul_assoc, mul_smul_comm, smul_sub]
      · rw [smul_zero])

variable (h I) in
/-- The terms without the creators, as a real linear map on the families. -/
def diagonalMap : OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ := LinearMap.id - creatorMap h I

/-! ### The words -/

section Words

variable (I) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)

/-- The commutator with the generator of a family. -/
def stepMap : OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ :=
  commMap ∘ₗ generatorMap I hJ hh

/-- The terms of the second order after the first step, as a bilinear map. -/
def secondMap : OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ →ₗ[ℝ] OpFamily 𝔼 κ :=
  (stepMap I hJ hh).compl₂ (diagonalMap h I + (2⁻¹ : ℝ) • creatorMap h I)

theorem stepMap_apply (T V : OpFamily 𝔼 κ) :
    stepMap I hJ hh T V = commMap (generatorMap I hJ hh T) V := rfl

theorem secondMap_apply (T V : OpFamily 𝔼 κ) : secondMap I hJ hh T V =
    stepMap I hJ hh T (diagonalMap h I V + (2⁻¹ : ℝ) • creatorMap h I V) := rfl

/-- The form of the second order. -/
def wordTwo (T₁ T₂ : OpFamily 𝔼 κ) : OpFamily 𝔼 κ :=
  stepMap I hJ hh T₁ ((2⁻¹ : ℝ) • creatorMap h I T₂)

/-- The form of the third order. -/
def wordThree (T₁ T₂ T₃ : OpFamily 𝔼 κ) : OpFamily 𝔼 κ :=
  stepMap I hJ hh T₁ (stepMap I hJ hh T₂
    ((2⁻¹ : ℝ) • diagonalMap h I T₃ + (3⁻¹ : ℝ) • creatorMap h I T₃))

/-- The form of the fourth order. -/
def wordFour (T₁ T₂ T₃ T₄ : OpFamily 𝔼 κ) : OpFamily 𝔼 κ :=
  stepMap I hJ hh T₁ (stepMap I hJ hh T₂ (stepMap I hJ hh T₃
    ((6⁻¹ : ℝ) • diagonalMap h I T₄ + (8⁻¹ : ℝ) • creatorMap h I T₄))) +
  stepMap I hJ hh (secondMap I hJ hh T₁ T₂)
    ((2⁻¹ : ℝ) • creatorMap h I (secondMap I hJ hh T₃ T₄))

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
theorem real_smul_apply (r : ℝ) (V : OpFamily 𝔼 κ) (X : Finset 𝔼) : (r • V) X = (r : ℂ) • V X :=
  rfl

theorem secondMap_self (T : OpFamily 𝔼 κ) :
    secondMap I hJ hh T T = secondTerms I hJ hh T := by
  rw [secondMap_apply, map_add, map_smul]
  funext X
  rw [Pi.add_apply, real_smul_apply, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rfl

theorem wordTwo_self (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : wordTwo I hJ hh T T X =
    (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh T) (creatorPair h I T) X := by
  rw [wordTwo, map_smul, real_smul_apply, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rfl

theorem wordThree_self (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : wordThree I hJ hh T T T X =
    (2⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[2] (diagonalPair h I T) X +
      (3⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[2] (creatorPair h I T) X := by
  rw [wordThree, map_add, map_add, map_smul, map_smul, map_smul, map_smul, Pi.add_apply,
    real_smul_apply, real_smul_apply, Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  rfl

theorem wordFour_self (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : wordFour I hJ hh T T T T X =
    (6⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (diagonalPair h I T) X +
      (8⁻¹ : ℂ) • (commFamily (fluxGenerator I hJ hh T))^[3] (creatorPair h I T) X +
    (2⁻¹ : ℂ) • commFamily (fluxGenerator I hJ hh (secondTerms I hJ hh T))
      (creatorPair h I (secondTerms I hJ hh T)) X := by
  rw [wordFour, secondMap_self, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_smul, map_smul, map_smul, Pi.add_apply, Pi.add_apply, real_smul_apply, real_smul_apply,
    real_smul_apply]
  have hs : ∀ F G, stepMap I hJ hh F G = commFamily (fluxGenerator I hJ hh F) G :=
    fun _ _ ↦ rfl
  have hc : creatorMap h I T = creatorPair h I T := rfl
  have hd : diagonalMap h I T = diagonalPair h I T := rfl
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    Complex.ofReal_inv, Complex.ofReal_ofNat, hs, hc, hd]
  rfl

/-- **The effective terms as a sum of words.** -/
theorem effectiveTerms_eq_words (T : OpFamily 𝔼 κ) : effectiveTerms I hJ hh T =
    wordTwo I hJ hh T T + wordThree I hJ hh T T T + wordFour I hJ hh T T T T := by
  funext X
  rw [Pi.add_apply, Pi.add_apply, wordTwo_self, wordThree_self, wordFour_self, effectiveTerms]
  simp only [add_assoc]

end Words

/-! ### Symmetries of the energies -/

/-- **A symmetry of the energies**: a unitary operator `W` whose matrix elements carry the energies
along a permutation `π` of the sites. -/
structure IsEnergySymmetry (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (π : Equiv.Perm 𝔼)
    (σ : Equiv.Perm B) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop where
  mem_unitary : W ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
  support : ∀ b, I (σ b) = (I b).map π.toEmbedding
  energy : ∀ b x y, W (ketL2 y) x ≠ 0 → h (σ b) x = h b y

/-- The action of a symmetry on the families. -/
def conjFamily (π : Equiv.Perm 𝔼) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (T : OpFamily 𝔼 κ) :
    OpFamily 𝔼 κ :=
  fun X ↦ W * T (X.map π.symm.toEmbedding) * star W

variable {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
theorem map_perm_symm (π : Equiv.Perm 𝔼) (X : Finset 𝔼) :
    (X.map π.symm.toEmbedding).map π.toEmbedding = X := by
  ext e; simp

omit [Fintype 𝔼] [Fintype B] [DecidableEq 𝔼] in
theorem map_symm_perm (π : Equiv.Perm 𝔼) (X : Finset 𝔼) :
    (X.map π.toEmbedding).map π.symm.toEmbedding = X := by
  ext e; simp

omit [Fintype B] in
/-- The sum of the family is conjugated. -/
theorem sum_conjFamily (T : OpFamily 𝔼 κ) :
    ∑ X, conjFamily π W T X = W * (∑ X, T X) * star W := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bijective (fun X ↦ X.map π.symm.toEmbedding) ⟨fun X Y hXY ↦ ?_, fun X ↦
    ⟨X.map π.toEmbedding, map_symm_perm π X⟩⟩ (by simp) fun X _ ↦ rfl
  have h1 := congrArg (fun X ↦ X.map π.toEmbedding) hXY
  simpa only [map_perm_symm] using h1

namespace IsEnergySymmetry

variable (hW : IsEnergySymmetry h I π σ W)

include hW

omit [Fintype 𝔼] [Fintype B] in
theorem energyLabel_eq (X : Finset 𝔼) {x y : 𝔼 → κ} (hxy : W (ketL2 y) x ≠ 0) (b : B) :
    energyLabel h I X x (σ b) = energyLabel h I (X.map π.symm.toEmbedding) y b := by
  have h1 : I (σ b) ⊆ X ↔ I b ⊆ X.map π.symm.toEmbedding := by
    rw [hW.support]
    conv_lhs => rw [← map_perm_symm π X]
    exact Finset.map_subset_map
  simp only [energyLabel, h1, hW.energy b x y hxy]

omit [Fintype 𝔼] [Fintype B] in
theorem star_mul_self : star W * W = 1 := (Unitary.mem_iff.1 hW.mem_unitary).1

omit [Fintype 𝔼] [Fintype B] in
theorem mul_star_self : W * star W = 1 := (Unitary.mem_iff.1 hW.mem_unitary).2

omit [Fintype 𝔼] [Fintype B] in
/-- The conjugate of a product. -/
theorem conj_mul (A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    W * (A * A') * star W = (W * A * star W) * (W * A' * star W) := by
  calc _ = W * A * 1 * A' * star W := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← hW.star_mul_self]; simp only [mul_assoc]

omit [Fintype 𝔼] [Fintype B] in
theorem patternCut_conj (X : Finset 𝔼) :
    W * patternCut h I (X.map π.symm.toEmbedding) * star W = patternCut h I X := by
  classical
  have h1 : W * patternCut h I (X.map π.symm.toEmbedding) = patternCut h I X * W := by
    refine ext_ketL2_apply fun x y ↦ ?_
    change W (patternCut h I _ (ketL2 y)) x = labelCut (energyLabel h I X) 0 (W (ketL2 y)) x
    rw [patternCut_ketL2, labelCut_apply]
    by_cases h0 : W (ketL2 y) x = 0
    · rw [h0, ite_self]
      split_ifs
      exacts [h0, by simp]
    · have h2 : energyLabel h I (X.map π.symm.toEmbedding) y = 0 ↔ energyLabel h I X x = 0 := by
        constructor <;> intro h3 <;> funext b
        · have h4 := hW.energyLabel_eq X h0 (σ.symm b)
          rw [Equiv.apply_symm_apply, h3] at h4
          exact h4
        · rw [← hW.energyLabel_eq X h0 b, h3]; rfl
      simp only [h2]
      split_ifs
      exacts [rfl, by simp]
  rw [h1, mul_assoc, hW.mul_star_self, mul_one]

omit [Fintype 𝔼] in
theorem invEnergy_conj (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (X : Finset 𝔼) :
    W * invEnergy h I (X.map π.symm.toEmbedding) J hJ hh * star W = invEnergy h I X J hJ hh := by
  classical
  have h1 : W * invEnergy h I (X.map π.symm.toEmbedding) J hJ hh =
      invEnergy h I X J hJ hh * W := by
    refine ext_ketL2_apply fun x y ↦ ?_
    change W (invEnergy h I _ J hJ hh (ketL2 y)) x = invEnergy h I X J hJ hh (W (ketL2 y)) x
    have h2 : invEnergy h I (X.map π.symm.toEmbedding) J hJ hh (ketL2 y) =
        (((labelEnergy (energyLabel h I (X.map π.symm.toEmbedding) y))⁻¹ : ℝ) : ℂ) • ketL2 y := by
      refine lp.ext (funext fun z ↦ ?_)
      rw [invEnergy_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z = y
      · rw [hz]
      · have h3 : (ketL2 y : ConfigL2 𝔼 κ) z = 0 := by rw [ketL2_apply]; simp [hz]
        rw [h3, mul_zero, mul_zero]
    rw [invEnergy_apply, h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : W (ketL2 y) x = 0
    · rw [h0, mul_zero, mul_zero]
    · have h4 : labelEnergy (energyLabel h I X x) =
          labelEnergy (energyLabel h I (X.map π.symm.toEmbedding) y) := by
        refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
        rw [hW.energyLabel_eq X h0 b]
      rw [h4]
  rw [h1, mul_assoc, hW.mul_star_self, mul_one]

omit [Fintype 𝔼] [Fintype B] in
theorem star_conj (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    star (W * A * star W) = W * star A * star W := by
  rw [star_mul, star_mul, star_star, mul_assoc]

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPart_conj (X : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    creatorPart h I X (W * A * star W) =
      W * creatorPart h I (X.map π.symm.toEmbedding) A * star W := by
  rw [creatorPart, creatorPart, ← hW.patternCut_conj X, mul_sub, sub_mul, hW.conj_mul,
    hW.conj_mul (_ * _), hW.conj_mul (patternCut h I _) A]

omit [Fintype 𝔼] [Fintype B] in
theorem creatorMap_conjFamily (T : OpFamily 𝔼 κ) :
    creatorMap h I (conjFamily π W T) = conjFamily π W (creatorMap h I T) := funext fun X ↦ by
  change creatorPart h I X (W * _ * star W) + star (creatorPart h I X (W * _ * star W)) = W *
    (creatorPart h I _ (T _) + star (creatorPart h I _ (T _))) * star W
  rw [hW.creatorPart_conj, hW.star_conj, mul_add, add_mul]

omit [Fintype 𝔼] in
theorem generatorMap_conjFamily (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (T : OpFamily 𝔼 κ) :
    generatorMap I hJ hh (conjFamily π W T) = conjFamily π W (generatorMap I hJ hh T) :=
  funext fun X ↦ by
    change invEnergy h I X J hJ hh * creatorPart h I X (W * _ * star W) -
      star (invEnergy h I X J hJ hh * creatorPart h I X (W * _ * star W)) = W *
        (invEnergy h I _ J hJ hh * creatorPart h I _ (T _) -
          star (invEnergy h I _ J hJ hh * creatorPart h I _ (T _))) * star W
    rw [hW.creatorPart_conj, ← hW.invEnergy_conj hJ hh X, ← hW.conj_mul, hW.star_conj, mul_sub,
      sub_mul]

omit [Fintype B] in
theorem commMap_conjFamily (S V : OpFamily 𝔼 κ) :
    commMap (conjFamily π W S) (conjFamily π W V) = conjFamily π W (commMap S V) :=
  funext fun Z ↦ by
    change commFamily _ _ Z = W * commFamily S V _ * star W
    have hbij : Function.Bijective fun X : Finset 𝔼 ↦ X.map π.symm.toEmbedding :=
      ⟨fun X Y hXY ↦ by
        have h1 := congrArg (fun X ↦ X.map π.toEmbedding) hXY
        simpa only [map_perm_symm] using h1, fun X ↦ ⟨X.map π.toEmbedding, map_symm_perm π X⟩⟩
    simp only [commFamily, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bijective _ hbij (by simp) fun X _ ↦
      Finset.sum_bijective _ hbij (by simp) fun Y _ ↦ ?_
    have h1 : (X ∪ Y = Z ∧ (X ∩ Y).Nonempty) ↔
        X.map π.symm.toEmbedding ∪ Y.map π.symm.toEmbedding = Z.map π.symm.toEmbedding ∧
          (X.map π.symm.toEmbedding ∩ Y.map π.symm.toEmbedding).Nonempty := by
      rw [← Finset.map_union, ← Finset.map_inter, Finset.map_nonempty,
        hbij.1.eq_iff (a := X ∪ Y) (b := Z)]
    simp only [h1]
    split_ifs
    · rw [mul_sub, sub_mul, hW.conj_mul, hW.conj_mul]; rfl
    · rw [mul_zero, zero_mul]

omit [Fintype 𝔼] [Fintype B] in
theorem diagonalMap_conjFamily (T : OpFamily 𝔼 κ) :
    diagonalMap h I (conjFamily π W T) = conjFamily π W (diagonalMap h I T) := by
  change conjFamily π W T - creatorMap h I (conjFamily π W T) = _
  rw [hW.creatorMap_conjFamily]
  funext X
  change W * _ * star W - W * _ * star W = W * (_ - _) * star W
  rw [mul_sub, sub_mul]
  rfl

omit [Fintype 𝔼] [Fintype B] hW in
theorem conjFamily_add (T V : OpFamily 𝔼 κ) :
    conjFamily π W (T + V) = conjFamily π W T + conjFamily π W V := funext fun X ↦ by
  change W * (_ + _) * star W = _
  rw [mul_add, add_mul]; rfl

omit [Fintype 𝔼] [Fintype B] hW in
theorem conjFamily_smul (r : ℝ) (T : OpFamily 𝔼 κ) :
    conjFamily π W (r • T) = r • conjFamily π W T := funext fun X ↦ by
  change W * (r • _) * star W = r • (W * _ * star W)
  rw [mul_smul_comm, smul_mul_assoc]

variable (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)

theorem stepMap_conjFamily (T V : OpFamily 𝔼 κ) :
    stepMap I hJ hh (conjFamily π W T) (conjFamily π W V) =
      conjFamily π W (stepMap I hJ hh T V) := by
  rw [stepMap_apply, stepMap_apply, hW.generatorMap_conjFamily, hW.commMap_conjFamily]

theorem secondMap_conjFamily (T V : OpFamily 𝔼 κ) :
    secondMap I hJ hh (conjFamily π W T) (conjFamily π W V) =
      conjFamily π W (secondMap I hJ hh T V) := by
  rw [secondMap_apply, secondMap_apply, hW.diagonalMap_conjFamily, hW.creatorMap_conjFamily,
    ← conjFamily_smul, ← conjFamily_add, hW.stepMap_conjFamily]

/-- **The forms are equivariant**: second order. -/
theorem wordTwo_conjFamily :
    wordTwo I hJ hh (conjFamily π W T₁) (conjFamily π W T₂) =
      conjFamily π W (wordTwo I hJ hh T₁ T₂) := by
  rw [wordTwo, wordTwo, hW.creatorMap_conjFamily, ← conjFamily_smul, hW.stepMap_conjFamily]

/-- Third order. -/
theorem wordThree_conjFamily :
    wordThree I hJ hh (conjFamily π W T₁) (conjFamily π W T₂) (conjFamily π W T₃) =
      conjFamily π W (wordThree I hJ hh T₁ T₂ T₃) := by
  rw [wordThree, wordThree, hW.creatorMap_conjFamily, hW.diagonalMap_conjFamily,
    ← conjFamily_smul, ← conjFamily_smul, ← conjFamily_add, hW.stepMap_conjFamily,
    hW.stepMap_conjFamily]

/-- Fourth order. -/
theorem wordFour_conjFamily :
    wordFour I hJ hh (conjFamily π W T₁) (conjFamily π W T₂) (conjFamily π W T₃)
      (conjFamily π W T₄) = conjFamily π W (wordFour I hJ hh T₁ T₂ T₃ T₄) := by
  rw [wordFour, wordFour, hW.creatorMap_conjFamily, hW.diagonalMap_conjFamily,
    ← conjFamily_smul, ← conjFamily_smul, ← conjFamily_add, hW.stepMap_conjFamily,
    hW.stepMap_conjFamily, hW.stepMap_conjFamily, hW.secondMap_conjFamily,
    hW.secondMap_conjFamily, hW.creatorMap_conjFamily, ← conjFamily_smul, hW.stepMap_conjFamily,
    ← conjFamily_add]

/-- **The effective terms are equivariant.** -/
theorem effectiveTerms_conjFamily (T : OpFamily 𝔼 κ) :
    effectiveTerms I hJ hh (conjFamily π W T) =
      conjFamily π W (effectiveTerms I hJ hh T) := by
  rw [effectiveTerms_eq_words, effectiveTerms_eq_words, hW.wordTwo_conjFamily,
    hW.wordThree_conjFamily, hW.wordFour_conjFamily, ← conjFamily_add, ← conjFamily_add]

end IsEnergySymmetry

end PatternGap

end LGT

end
