/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectivePair

/-!
# The fourth order for couplings that excite a common site

Let `y` be a configuration without energy and let the perturbation be a finite sum of couplings
`t_i` on the sets `s_i`. Suppose that everything that the couplings create from `y` has the same
energy `D`, and some energy inside every `s_j` (for example, all couplings excite one common site),
that `t_i` returns from `t_i y` with the amplitude `q_i`, and that `t_i` creates energy inside `s_i`
from the configurations of `t_j y` for `i ≠ j` (`LGT.PatternGap.IsStar`). With
`v = D⁻¹ (∑_{i j} t_i t_j y - ∑_i q_i y)` and `u = D⁻¹ ∑_i t_i y` the energy of `y` in the orders
two to four is

`-∑ q / D + ⟨u, v⟩ + (∑ q)² / D³ - ⟨E⁻¹ v, v⟩`

(`LGT.PatternGap.IsStar.expectation_eq`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {s : ι → Finset 𝔼} {S : Finset ι} {y : 𝔼 → κ}
  {q : ι → ℝ} {D : ℝ}

/-- **The expectation of a family in one configuration.** -/
def expectation (y : 𝔼 → κ) : OpFamily 𝔼 κ →ₗ[ℝ] ℝ where
  toFun T := ∑ X, (T X (ketL2 y) y).re
  map_add' T T' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ Complex.add_re _ _
  map_smul' c T := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ ↦ Complex.re_ofReal_mul _ _

omit [DecidableEq 𝔼] in
theorem expectation_eq_inner (y : 𝔼 → κ) (T : OpFamily 𝔼 κ) :
    expectation y T = (⟪ketL2 y, (∑ X, T X) (ketL2 y)⟫_ℂ).re := by
  rw [inner_ketL2, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.re_sum]
  rfl

/-- The family of one term. -/
def singleFamily (X : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : OpFamily 𝔼 κ := fun Y ↦
  if X = Y then A else 0

theorem sum_singleFamily (X : Finset 𝔼) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ∑ Y, singleFamily X A Y = A := by simp [singleFamily]

/-- **Couplings that excite `y` to one energy**, with some of it in the support of each of them. -/
structure IsStar (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (y : 𝔼 → κ) (S : Finset ι)
    (t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (s : ι → Finset 𝔼) (q : ι → ℝ) (D : ℝ) : Prop where
  vacuum : ∀ b, h b y = 0
  isSelfAdjoint : ∀ i ∈ S, IsSelfAdjoint (t i)
  pattern : ∀ i ∈ S, patternPart h I (s i) (t i) = 0
  pos : 0 < D
  energy : ∀ i ∈ S, ∀ x, t i (ketL2 y) x ≠ 0 → labelEnergy (energyLabel h I Finset.univ x) = D
  excited : ∀ i ∈ S, ∀ j ∈ S, ∀ x, t i (ketL2 y) x ≠ 0 → energyLabel h I (s j) x ≠ 0
  square : ∀ i ∈ S, patternCut h I (s i) (t i (t i (ketL2 y))) = (q i : ℂ) • ketL2 y
  cross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, t j (ketL2 y) x ≠ 0 →
    patternCut h I (s i) (t i (ketL2 x)) = 0

namespace IsStar

variable (hS : IsStar h I y S t s q D)

include hS

/-- What a coupling creates has the energy `D` inside its support. -/
theorem invEnergy_apply_eq (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) {i : ι} (hi : i ∈ S) :
    invEnergy h I Finset.univ J hJ hh (t i (ketL2 y)) = ((D⁻¹ : ℝ) : ℂ) • t i (ketL2 y) := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [invEnergy_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : t i (ketL2 y) x = 0
  · rw [hx, mul_zero, mul_zero]
  · rw [hS.energy i hi x hx]

end IsStar

omit [Fintype 𝔼] [Fintype B] in
/-- The creators vanish on a vector with energy inside the support. -/
theorem creatorPart_apply_eq_zero {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {φ : ConfigL2 𝔼 κ} (hφ : patternCut h I X φ = 0) : creatorPart h I X A φ = 0 := by
  rw [← creatorPart_mul_patternCut]
  change creatorPart h I X A (patternCut h I X φ) = 0
  rw [hφ, map_zero]

omit [Fintype 𝔼] [Fintype B] in
/-- The adjoint of a creator on a vector with energy inside the support. -/
theorem star_creatorPart_apply {X : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : IsSelfAdjoint A) {φ : ConfigL2 𝔼 κ} (hφ : patternCut h I X φ = 0) :
    star (creatorPart h I X A) φ = patternCut h I X (A φ) := by
  have h1 : star (creatorPart h I X A) =
      patternCut h I X * A - patternCut h I X * A * patternCut h I X := by
    rw [creatorPart, star_sub, star_mul, star_mul, star_mul, star_patternCut, hA.star_eq, mul_assoc]
  rw [h1]
  change patternCut h I X (A φ) - patternCut h I X (A (patternCut h I X φ)) = _
  rw [hφ, map_zero, map_zero, sub_zero]

namespace IsStar

variable (hS : IsStar h I y S t s q D)

include hS

theorem patternCut_apply_eq_zero {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    patternCut h I (s j) (t i (ketL2 y)) = 0 := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [patternCut, labelCut_apply]
  split_ifs with h0
  · by_contra h1
    exact hS.excited i hi j hj x h1 h0
  · rfl

/-- The vector `∑_i t_i y`. -/
theorem patternCut_sum_eq_zero {j : ι} (hj : j ∈ S) :
    patternCut h I (s j) (∑ i ∈ S, t i (ketL2 y)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hS.patternCut_apply_eq_zero hi hj

/-- A coupling does not return from what another one creates. -/
theorem patternCut_apply_eq_zero_of_support {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    {φ : ConfigL2 𝔼 κ} (hφ : ∀ x, φ x ≠ 0 → t j (ketL2 y) x ≠ 0) :
    patternCut h I (s i) (t i φ) = 0 := by
  refine lp.ext (funext fun x ↦ ?_)
  refine (hasSum_apply_ketL2 (patternCut h I (s i) * t i) φ x).unique ?_
  refine (hasSum_zero (α := ℂ) (β := 𝔼 → κ)).congr_fun fun z ↦ ?_
  by_cases hz : φ z = 0
  · rw [hz, zero_mul]
  · change φ z * patternCut h I (s i) (t i (ketL2 z)) x = 0
    rw [hS.cross i hi j hj hij z (hφ z hz)]
    exact mul_zero _

/-- **The return of one coupling**, with a function of the configuration that is one number on what
the coupling creates. -/
theorem patternCut_apply_sum {i : ι} (hi : i ∈ S) {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {g : (𝔼 → κ) → ℂ} (hA : ∀ ψ x, A ψ x = g x * ψ x) {c : ℂ}
    (hc : A (t i (ketL2 y)) = c • t i (ketL2 y)) :
    patternCut h I (s i) (t i (A (∑ j ∈ S, t j (ketL2 y)))) = (c * q i) • ketL2 y := by
  rw [map_sum, map_sum, map_sum, Finset.sum_eq_single i (fun j hj hji ↦
    hS.patternCut_apply_eq_zero_of_support hi hj (Ne.symm hji) fun x hx hx' ↦ hx (by
      rw [hA, hx', mul_zero])) (fun h ↦ absurd hi h), hc, map_smul, map_smul, hS.square i hi,
    smul_smul]

end IsStar

/-! ### The sums of the families -/

section Families

variable (t s S) in
/-- The family of the couplings in `S`. -/
def starFamily : OpFamily 𝔼 κ := ∑ i ∈ S, singleFamily (s i) (t i)

theorem sum_starFamily : ∑ X, starFamily t s S X = ∑ i ∈ S, t i := by
  simp only [starFamily, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_singleFamily _ _

omit [Fintype B] in
theorem sum_creatorPair_starFamily : ∑ X, creatorPair h I (starFamily t s S) X =
    ∑ i ∈ S, (creatorPart h I (s i) (t i) + star (creatorPart h I (s i) (t i))) := by
  have h1 : creatorPair h I (starFamily t s S) =
      ∑ i ∈ S, creatorMap h I (singleFamily (s i) (t i)) := map_sum (creatorMap h I) _ _
  rw [h1]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (s i)]
  · change creatorPart h I (s i) (singleFamily (s i) (t i) (s i)) +
      star (creatorPart h I (s i) (singleFamily (s i) (t i) (s i))) = _
    rw [singleFamily, ite_eq_left rfl]
  · intro X _ hX
    change creatorPart h I X (singleFamily (s i) (t i) X) +
      star (creatorPart h I X (singleFamily (s i) (t i) X)) = 0
    rw [singleFamily, ite_eq_right (Ne.symm hX)]
    simp [creatorPart]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem sum_fluxGenerator_starFamily (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    ∑ X, fluxGenerator I hJ hh (starFamily t s S) X =
      ∑ i ∈ S, (invEnergy h I (s i) J hJ hh * creatorPart h I (s i) (t i) -
        star (invEnergy h I (s i) J hJ hh * creatorPart h I (s i) (t i))) := by
  have h1 : fluxGenerator I hJ hh (starFamily t s S) =
      ∑ i ∈ S, generatorMap I hJ hh (singleFamily (s i) (t i)) := map_sum (generatorMap I hJ hh) _ _
  rw [h1]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (s i)]
  · change invEnergy h I (s i) J hJ hh * creatorPart h I (s i) (singleFamily (s i) (t i) (s i)) -
      star (invEnergy h I (s i) J hJ hh *
        creatorPart h I (s i) (singleFamily (s i) (t i) (s i))) = _
    rw [singleFamily, ite_eq_left rfl]
  · intro X _ hX
    change invEnergy h I X J hJ hh * creatorPart h I X (singleFamily (s i) (t i) X) -
      star (invEnergy h I X J hJ hh * creatorPart h I X (singleFamily (s i) (t i) X)) = 0
    rw [singleFamily, ite_eq_right (Ne.symm hX)]
    simp [creatorPart]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end Families

/-! ### The energy -/

namespace IsStar

variable (hS : IsStar h I y S t s q D)

include hS

/-- The families of the couplings have no elements between the states without energy. -/
theorem patternPart_starFamily (X : Finset 𝔼) : patternPart h I X (starFamily t s S X) = 0 := by
  rw [starFamily, Finset.sum_apply]
  have h1 : ∀ (R : Finset ι), R ⊆ S →
      patternPart h I X (∑ i ∈ R, singleFamily (s i) (t i) X) = 0 := fun R ↦ by
    classical
    induction R using Finset.induction_on with
    | empty => intro _; simp [patternPart]
    | insert i R hi ih =>
      intro hR
      rw [Finset.sum_insert hi, patternPart_add, ih ((Finset.subset_insert _ _).trans hR), add_zero,
        singleFamily]
      split_ifs with hX
      · rw [← hX, hS.pattern i (hR (Finset.mem_insert_self _ _))]
      · simp [patternPart]
  exact h1 S subset_rfl

theorem isSelfAdjoint_starFamily (X : Finset 𝔼) : IsSelfAdjoint (starFamily t s S X) := by
  rw [starFamily, Finset.sum_apply]
  refine isSelfAdjoint_sum _ fun i hi ↦ ?_
  rw [singleFamily]
  split_ifs
  exacts [hS.isSelfAdjoint i hi, IsSelfAdjoint.zero _]

/-- **The energy of the configuration `y` in the orders two to four.** -/
theorem expectation_eq (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (ht : ∀ i ∈ S, t i ∈ 𝒞 (s i)) {u v : ConfigL2 𝔼 κ}
    (hu : u = ((D⁻¹ : ℝ) : ℂ) • ∑ i ∈ S, t i (ketL2 y))
    (hv : v = (∑ i ∈ S, t i) u - (((∑ i ∈ S, q i) / D : ℝ) : ℂ) • ketL2 y)
    (hn : ‖∑ i ∈ S, t i (ketL2 y)‖ ^ 2 = ∑ i ∈ S, q i) :
    expectation y (effectiveTerms I hJ hh (starFamily t s S)) =
      -((∑ i ∈ S, q i) / D) + (⟪u, v⟫_ℂ).re + (∑ i ∈ S, q i) ^ 2 / D ^ 3 -
        (⟪invEnergy h I Finset.univ J hJ hh v, v⟫_ℂ).re := by
  classical
  have hD := hS.pos
  set Q := ∑ i ∈ S, q i with hQ
  have hTm : ∀ X, starFamily t s S X ∈ 𝒞 X := fun X ↦ by
    rw [starFamily, Finset.sum_apply]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [singleFamily]
    split_ifs with hX
    exacts [hX ▸ ht i hi, Submodule.zero_mem _]
  have hTs := hS.isSelfAdjoint_starFamily
  have hTP := hS.patternPart_starFamily
  set k := ∑ i ∈ S, t i (ketL2 y) with hk
  have hTy : (∑ X, starFamily t s S X) (ketL2 y) = k := by
    rw [sum_starFamily, _root_.sum_apply]
  have hadm : ∀ X, IsAdmissible h I X (starFamily t s S X) := fun X ↦
    h𝒞.admissible X _ (hTm X)
  -- the generator and the creators on the configuration
  have hEk : invEnergy h I Finset.univ J hJ hh k = u := by
    rw [hk, map_sum, hu, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hS.invEnergy_apply_eq hJ hh hi
  have h1 : (∑ X, fluxGenerator I hJ hh (starFamily t s S) X) (ketL2 y) = u := by
    rw [sum_fluxGenerator_ketL2 hS.vacuum hJ hh hadm, hTy, hEk]
  have hDu : (D : ℂ) • u = k := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_smul]
  have hPk : patternCut h I Finset.univ k = 0 := by
    refine lp.ext (funext fun x ↦ ?_)
    rw [patternCut, labelCut_apply]
    split_ifs with h0
    · rw [hk, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      by_contra h2
      have h3 := hS.energy i hi x h2
      rw [h0, labelEnergy_zero] at h3
      exact hD.ne h3
    · rfl
  have h2 : (∑ X, creatorPair h I (starFamily t s S) X) (ketL2 y) = (D : ℂ) • u := by
    rw [sum_creatorPair_ketL2 hS.vacuum hadm, hTy, hPk, sub_zero, hDu]
  -- the same on `u`
  have hPu : ∀ i ∈ S, patternCut h I (s i) u = 0 := fun i hi ↦ by
    rw [hu, map_smul, hS.patternCut_sum_eq_zero hi, smul_zero]
  have hone : ∀ i ∈ S, patternCut h I (s i) (t i u) = ((D⁻¹ * q i : ℝ) : ℂ) • ketL2 y :=
    fun i hi ↦ by
      have h3 := hS.patternCut_apply_sum hi (A := 1) (g := fun _ ↦ 1) (c := 1)
        (fun ψ x ↦ (one_mul _).symm) (one_smul _ _).symm
      rw [hu, map_smul, map_smul]
      have h4 : patternCut h I (s i) (t i k) = (q i : ℂ) • ketL2 y := by
        rw [one_mul] at h3
        exact h3
      rw [h4, smul_smul]
      push_cast
      rfl
  have h3 : (∑ X, creatorPair h I (starFamily t s S) X) u =
      ((D * (Q / D ^ 2) : ℝ) : ℂ) • ketL2 y := by
    rw [sum_creatorPair_starFamily, _root_.sum_apply]
    have h4 : ∀ i ∈ S, (creatorPart h I (s i) (t i) + star (creatorPart h I (s i) (t i))) u =
        ((D⁻¹ * q i : ℝ) : ℂ) • ketL2 y := fun i hi ↦ by
      rw [_root_.add_apply, creatorPart_apply_eq_zero (hPu i hi), zero_add,
        star_creatorPart_apply (hS.isSelfAdjoint i hi) (hPu i hi), hone i hi]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, ← hQ]
    congr 2
    field_simp
  have h5 : (∑ X, fluxGenerator I hJ hh (starFamily t s S) X) u =
      -((Q / D ^ 2 : ℝ) : ℂ) • ketL2 y := by
    rw [sum_fluxGenerator_starFamily, _root_.sum_apply]
    have h4 : ∀ i ∈ S, (invEnergy h I (s i) J hJ hh * creatorPart h I (s i) (t i) -
        star (invEnergy h I (s i) J hJ hh * creatorPart h I (s i) (t i))) u =
          -((q i / D ^ 2 : ℝ) : ℂ) • ketL2 y := fun i hi ↦ by
      have hEs : star (invEnergy h I (s i) J hJ hh) = invEnergy h I (s i) J hJ hh :=
        (isSelfAdjoint_mulOp _ _ _).star_eq
      have h6 : patternCut h I (s i) (invEnergy h I (s i) J hJ hh u) = 0 := by
        refine lp.ext (funext fun x ↦ ?_)
        have h7 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ φ x) (hPu i hi)
        rw [patternCut, labelCut_apply, invEnergy_apply]
        change labelCut _ 0 u x = 0 at h7
        rw [labelCut_apply] at h7
        split_ifs at h7 ⊢
        · rw [h7, mul_zero]; rfl
        · rfl
      rw [star_mul, hEs]
      change invEnergy h I (s i) J hJ hh (creatorPart h I (s i) (t i) u) -
        star (creatorPart h I (s i) (t i)) (invEnergy h I (s i) J hJ hh u) = _
      rw [creatorPart_apply_eq_zero (hPu i hi), map_zero, zero_sub,
        star_creatorPart_apply (hS.isSelfAdjoint i hi) h6]
      have h7 := hS.patternCut_apply_sum hi (A := invEnergy h I (s i) J hJ hh)
        (g := fun x ↦ (((labelEnergy (energyLabel h I (s i) x))⁻¹ : ℝ) : ℂ))
        (c := ((D⁻¹ : ℝ) : ℂ)) (fun ψ x ↦ invEnergy_apply hJ hh ψ x) (by
          rw [invEnergy_apply_eq_univ hS.vacuum hJ hh (h𝒞.admissible _ _ (ht i hi)),
            hS.invEnergy_apply_eq hJ hh hi])
      rw [hu, map_smul, map_smul, map_smul, h7, smul_smul, ← neg_smul]
      congr 1
      push_cast
      field_simp
    rw [Finset.sum_congr rfl h4]
    simp only [neg_smul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, Finset.sum_div]
  have hnu : ‖u‖ ^ 2 = Q / D ^ 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hD.le), mul_pow, hn]
    field_simp
  have huy : u y = 0 := by
    have h6 : k y = 0 := by
      have h7 := congrArg (fun φ : ConfigL2 𝔼 κ ↦ φ y) hPk
      change labelCut _ 0 k y = 0 at h7
      rwa [labelCut_apply, ite_eq_left (energyLabel_eq_zero_of_forall hS.vacuum _)] at h7
    rw [hu, lp.coeFn_smul, Pi.smul_apply, h6, smul_zero]
  -- the terms that create nothing
  have hRu : (∑ X, diagonalPair h I (starFamily t s S) X) u = v := by
    have h6 : ∑ X, diagonalPair h I (starFamily t s S) X =
        ∑ X, starFamily t s S X - ∑ X, creatorPair h I (starFamily t s S) X :=
      Finset.sum_sub_distrib _ _
    rw [h6, _root_.sub_apply, h3, sum_starFamily, hv]
    congr 3
    field_simp
  have key := inner_effectiveTerms_ketL2 hS.vacuum h𝒞 hJ hh hTm hTs hTP h1 h2 h5 h3 hnu huy
  rw [expectation_eq_inner, key, hRu]
  congr 2
  · congr 1
    field_simp
  · field_simp

end IsStar

end PatternGap

end LGT

end
