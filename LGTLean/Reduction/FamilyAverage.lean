/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SymmetricStage

/-!
# The average of a family of local operators over a cyclic symmetry

Let `W` be a symmetry of the energies that moves the sites by `π`, and let the action
`(φ V)_{π X} = W V_X W^*` on a family have finite order, `φ^m V = V`. If the sum `∑_X V_X` commutes
with `W`, the family can be replaced by its average `(1/m) ∑_{k<m} φ^k V`
(`LGT.PatternGap.averageFamily`), which

* is invariant (`LGT.PatternGap.conjFamily_averageFamily`),
* has the same sum (`LGT.PatternGap.sum_averageFamily`),
* consists of self-adjoint operators in the same spaces with the same weight, if the symmetry
  carries the local spaces along (`LGT.PatternGap.IsEnergySymmetry.exists_averageFamily`).

So a decomposition that is not invariant gives an invariant one, whatever its origin.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {J : ℝ} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {V : OpFamily 𝔼 κ}
  {v : Finset 𝔼 → ℝ} {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B}
  {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {m : ℕ} {X : Finset 𝔼} {c a : ℝ}

/-- **The average of a family** over `m` powers of a symmetry. -/
def averageFamily (π : Equiv.Perm 𝔼) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (m : ℕ)
    (V : OpFamily 𝔼 κ) : OpFamily 𝔼 κ :=
  ((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, (conjFamily π W)^[k] V

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem conjFamily_sum {ι : Type*} (s : Finset ι) (T : ι → OpFamily 𝔼 κ) :
    conjFamily π W (∑ i ∈ s, T i) = ∑ i ∈ s, conjFamily π W (T i) := funext fun X ↦ by
  change W * (∑ i ∈ s, T i) _ * star W = _
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rfl

omit [Fintype 𝔼] in
/-- **The average is invariant**, if the action has the order `m` on the family. -/
theorem conjFamily_averageFamily (hV : (conjFamily π W)^[m] V = V) :
    conjFamily π W (averageFamily π W m V) = averageFamily π W m V := by
  rw [averageFamily, IsEnergySymmetry.conjFamily_smul, conjFamily_sum]
  congr 1
  have h1 := Finset.sum_range_succ (fun k ↦ (conjFamily π W)^[k] V) m
  rw [Finset.sum_range_succ', hV] at h1
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id] at h1
  exact add_right_cancel h1

/-- **The average has the same sum**, if the sum commutes with the symmetry. -/
theorem sum_averageFamily (hW : W ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hm : m ≠ 0)
    (hV : Commute W (∑ X, V X)) : ∑ X, averageFamily π W m V X = ∑ X, V X := by
  have h1 : ∀ k, ∑ X, (conjFamily π W)^[k] V X = ∑ X, V X := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', sum_conjFamily, ih, hV.eq, mul_assoc,
        (Unitary.mem_iff.1 hW).2, mul_one]
  have h2 : ∀ X, averageFamily π W m V X =
      ((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, (conjFamily π W)^[k] V X := fun X ↦ by
    rw [averageFamily, Pi.smul_apply, Finset.sum_apply]
  simp only [h2]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_const,
    Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm), one_smul]

omit [DecidableEq 𝔼] in
/-- The weight of the sizes carried along by a permutation of the sites. -/
theorem HasWeight.comp_map [DecidableEq 𝔼] (hv : HasWeight c v a) (π : Equiv.Perm 𝔼) :
    HasWeight c (fun X ↦ v (X.map π.symm.toEmbedding)) a := fun e ↦ by
  refine le_trans (le_of_eq ?_) (hv (π.symm e))
  refine Finset.sum_bij (fun X _ ↦ X.map π.symm.toEmbedding) (fun X hX ↦ ?_)
    (fun X _ Y _ hXY ↦ ?_) (fun X hX ↦ ⟨X.map π.toEmbedding, ?_, map_symm_perm π X⟩) fun X _ ↦ by
      rw [Finset.card_map]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_map_of_mem _ (Finset.mem_filter.1 hX).2⟩
  · have h1 := congrArg (fun X ↦ X.map π.toEmbedding) hXY
    simpa only [map_perm_symm] using h1
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h1 := Finset.mem_map_of_mem π.toEmbedding (Finset.mem_filter.1 hX).2
    simpa using h1

namespace IsEnergySymmetry

variable (hW : IsEnergySymmetry h I π σ W)

include hW

omit [Fintype 𝔼] in
/-- The restrictions to the labels are carried along. -/
theorem labelCut_mul (X : Finset 𝔼) (l : B → ℝ) : labelCut (energyLabel h I X) l * W =
    W * labelCut (energyLabel h I (X.map π.symm.toEmbedding)) fun b ↦ l (σ b) := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  change labelCut (energyLabel h I X) l (W (ketL2 y)) x = W (labelCut _ _ (ketL2 y)) x
  have h1 : labelCut (energyLabel h I (X.map π.symm.toEmbedding)) (fun b ↦ l (σ b)) (ketL2 y) =
      if energyLabel h I (X.map π.symm.toEmbedding) y = fun b ↦ l (σ b) then ketL2 y else 0 := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [labelCut_apply]
    by_cases hz : z = y
    · subst hz
      split_ifs <;> simp
    · have h2 : (ketL2 y : ConfigL2 𝔼 κ) z = 0 := by rw [ketL2_apply]; simp [hz]
      split_ifs <;> simp [h2]
  rw [h1, labelCut_apply]
  by_cases h0 : W (ketL2 y) x = 0
  · rw [h0, ite_self]
    split_ifs
    exacts [h0.symm, by simp]
  · have h2 : energyLabel h I X x = l ↔
        energyLabel h I (X.map π.symm.toEmbedding) y = fun b ↦ l (σ b) := by
      constructor
      · rintro rfl
        exact funext fun b ↦ (hW.energyLabel_eq X h0 b).symm
      · intro h3
        funext b
        have h4 := hW.energyLabel_eq X h0 (σ.symm b)
        rw [h3] at h4
        simpa using h4
    simp only [h2]
    split_ifs
    exacts [rfl, by simp]

omit [Fintype 𝔼] in
/-- **The bound relative to the energy is carried along.** -/
theorem hasEnergyColumn_conj [Fintype B] {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ : ℝ}
    (hA : HasEnergyColumn h I J (X.map π.symm.toEmbedding) A τ) :
    HasEnergyColumn h I J X (W * A * star W) τ := by
  classical
  intro l F
  have hcut : ∀ l, star W * labelCut (energyLabel h I X) l =
      labelCut (energyLabel h I (X.map π.symm.toEmbedding)) (fun b ↦ l (σ b)) * star W :=
    fun l ↦ by
      have h1 := hW.labelCut_mul X l
      calc star W * labelCut (energyLabel h I X) l =
          star W * (labelCut (energyLabel h I X) l * W) * star W := by
            rw [mul_assoc (star W), mul_assoc _ W, hW.mul_star_self, mul_one]
        _ = _ := by rw [h1, ← mul_assoc (star W), hW.star_mul_self, one_mul]
  have hn : ∀ k, ‖labelCut (energyLabel h I X) k * (W * A * star W) *
      labelCut (energyLabel h I X) l‖ ≤
        ‖labelCut (energyLabel h I (X.map π.symm.toEmbedding)) (fun b ↦ k (σ b)) * A *
          labelCut (energyLabel h I (X.map π.symm.toEmbedding)) fun b ↦ l (σ b)‖ := fun k ↦ by
    have h1 : labelCut (energyLabel h I X) k * (W * A * star W) * labelCut (energyLabel h I X) l =
        W * (labelCut (energyLabel h I (X.map π.symm.toEmbedding)) (fun b ↦ k (σ b)) * A *
          labelCut (energyLabel h I (X.map π.symm.toEmbedding)) fun b ↦ l (σ b)) * star W := by
      calc _ = labelCut (energyLabel h I X) k * W * A *
            (star W * labelCut (energyLabel h I X) l) := by simp only [mul_assoc]
        _ = _ := by rw [hcut, hW.labelCut_mul]; simp only [mul_assoc]
    rw [h1]
    have hW1 := norm_le_one_of_mem_unitary hW.mem_unitary
    have hW2 : ‖star W‖ ≤ 1 := by rwa [norm_star]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hW2).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW1)))
  have hinj : Function.Injective fun (k : B → ℝ) (b : B) ↦ k (σ b) := fun k k' hk ↦
    funext fun b ↦ by
    have h1 := congrFun hk (σ.symm b)
    simpa using h1
  have h2 := hA (fun b ↦ l (σ b)) (F.image fun k b ↦ k (σ b))
  rw [Finset.sum_image fun k _ k' _ hk ↦ hinj hk] at h2
  have h3 : labelEnergy (fun b ↦ l (σ b)) = labelEnergy l := Equiv.sum_comp σ fun b ↦ |l b|
  beta_reduce at h2
  rw [h3] at h2
  refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h2
  rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul]
  exact hn k

/-- **The average of a bounded family of self-adjoint operators**, if the symmetry carries the local
spaces along: it is of the same kind, with the same weight. -/
theorem exists_averageFamily [Fintype B]
    (h𝒞 : ∀ X, ∀ A ∈ 𝒞 (X.map π.symm.toEmbedding), W * A * star W ∈ 𝒞 X) (hm : m ≠ 0)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) (hw : HasWeight c v a) :
    (∀ X, IsSelfAdjoint (averageFamily π W m V X)) ∧ ∃ v' : Finset 𝔼 → ℝ,
      IsBoundedFamily h I J 𝒞 (averageFamily π W m V) v' ∧ HasWeight c v' a := by
  classical
  -- the powers
  have key : ∀ k : ℕ, (∀ X, IsSelfAdjoint ((conjFamily π W)^[k] V X)) ∧ ∃ v' : Finset 𝔼 → ℝ,
      IsBoundedFamily h I J 𝒞 ((conjFamily π W)^[k] V) v' ∧ HasWeight c v' a := fun k ↦ by
    induction k with
    | zero => exact ⟨hVs, v, hV, hw⟩
    | succ k ih =>
      obtain ⟨h1, v', h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨fun X ↦ ?_, fun X ↦ v' (X.map π.symm.toEmbedding), ⟨fun X ↦ h𝒞 X _ (h2.mem _),
        fun X ↦ h2.nonneg _, fun X ↦ hW.hasEnergyColumn_conj (h2.column _)⟩, h3.comp_map π⟩
      change star (W * _ * star W) = W * _ * star W
      rw [hW.star_conj, (h1 _).star_eq]
  choose hs v' hb hw' using key
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have happ : ∀ X, averageFamily π W m V X =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range m, (conjFamily π W)^[k] V X := fun X ↦ by
    rw [averageFamily, Pi.smul_apply, Finset.sum_apply]
    rfl
  refine ⟨fun X ↦ ?_, fun X ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, v' k X, ⟨fun X ↦ ?_, fun X ↦ ?_,
    fun X ↦ ?_⟩, fun e ↦ ?_⟩
  · rw [happ]
    exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_sum _ fun k _ ↦ hs k X)
  · rw [happ]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ (hb k).mem X)
  · exact mul_nonneg (inv_nonneg.2 hm0.le) (Finset.sum_nonneg fun k _ ↦ (hb k).nonneg X)
  · rw [happ]
    refine (HasColumn.smul (HasColumn.sum (fun _ ↦ zero_le_one) (Finset.range m)
      fun k _ ↦ (hb k).column X) _).mono fun l ↦ le_of_eq ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hm0.le), ← Finset.sum_mul, mul_assoc]
  · have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) *
        ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, v' k X) =
          (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, ∑ X with e ∈ X, Real.exp (c * X.card) * v' k X := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    rw [h1]
    calc _ ≤ (m : ℝ)⁻¹ * ∑ _k ∈ Finset.range m, a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hw' k e) (inv_nonneg.2 hm0.le)
      _ = a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hm0.ne', one_mul]

end IsEnergySymmetry

end PatternGap

end LGT

end
