/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyObservable

/-!
# Transformations that are quasi-local in the norm

`LGT.PatternGap.IsQuasiLocal` bounds local operators relative to energies. Without any energies the
bound relative to the energy is a bound of the norm, and the notion becomes that of a transformation
which maps a sum of local operators with exponentially weighted norms to another one
(`LGT.PatternGap.IsNormLocal`).

* `LGT.PatternGap.isNormLocal_exp`: the exponential of a sum of local operators is quasi-local in
  the norm;
* `LGT.PatternGap.IsNormLocal.norm_commutator_le`: let `U` be unitary and quasi-local in the norm,
  and let the local operators `W_X` have the weight `α`. Then the commutator of `U (∑_X W_X) U*`
  with an operator `B` on a set `Y` has at most the norm `2 (1 + r) α |Y| ‖B‖`. The bound is linear
  in the number of the sites of `Y`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}

/-- No energies. -/
abbrev noEnergy : Empty → (𝔼 → κ) → ℝ := fun b _ ↦ b.elim

/-- The supports of no energies. -/
abbrev noSupport : Empty → Finset 𝔼 := fun b ↦ b.elim

/-- **A transformation that is quasi-local in the norm**: `LGT.PatternGap.IsQuasiLocal` without
energies. -/
def IsNormLocal (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c c' r : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  IsQuasiLocal noEnergy noSupport 1 𝒞 c c' r U

omit [Fintype 𝔼] in
/-- Without energies there is one label. -/
theorem labelCut_noEnergy (X : Finset 𝔼) (l : Empty → ℝ) :
    labelCut (energyLabel (κ := κ) noEnergy noSupport X) l = 1 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [labelCut_apply, ite_eq_left (Subsingleton.elim _ _)]
  rfl

omit [Fintype 𝔼] in
/-- Without energies a column bound is a bound of the norm. -/
theorem hasColumn_noEnergy_iff {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {w : ℝ} :
    HasColumn (energyLabel noEnergy noSupport X) 1 T (fun _ ↦ w) ↔ ‖T‖ ≤ w := by
  classical
  constructor
  · intro h
    simpa [labelCut_noEnergy] using h 0 {0}
  · intro h l F
    simp only [labelCut_noEnergy, one_mul, mul_one, Pi.one_apply, Finset.sum_const, nsmul_eq_mul]
    have h1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast Finset.card_le_one_of_subsingleton F
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h

omit [Fintype 𝔼] in
theorem labelEnergy_noEnergy (l : Empty → ℝ) : labelEnergy l = 0 := by
  rw [labelEnergy, Finset.univ_eq_empty, Finset.sum_empty]

omit [Fintype 𝔼] in
theorem hasEnergyColumn_noEnergy_iff {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {w : ℝ} :
    HasEnergyColumn noEnergy noSupport 1 X T w ↔ ‖T‖ ≤ w := by
  rw [← hasColumn_noEnergy_iff (X := X), HasEnergyColumn]
  simp only [labelEnergy_noEnergy, zero_le_one, sup_of_le_right, mul_one]

omit [Fintype 𝔼] in
theorem hasRaise_noEnergy {X : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {w : ℝ}
    (h : ‖T‖ ≤ w) : HasRaise noEnergy noSupport 1 X T w where
  column := hasColumn_noEnergy_iff.2 h
  energy l F := by
    simp only [labelEnergy_noEnergy, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg ((norm_nonneg _).trans h) (le_max_of_le_right zero_le_one)

omit [Fintype 𝔼] in
/-- The spaces of local operators do not depend on the energies. -/
theorem IsLocalSpace.noEnergy {B : Type*} [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    (h𝒞 : IsLocalSpace h I 𝒞) : IsLocalSpace (B := Empty) PatternGap.noEnergy noSupport 𝒞 where
  isClosed := h𝒞.isClosed
  admissible _ _ _ b := b.elim
  star_mem := h𝒞.star_mem
  mul_mem := h𝒞.mul_mem
  commute := h𝒞.commute

/-- **The exponential of a sum of local operators is quasi-local in the norm.** -/
theorem isNormLocal_exp {B : Type*} [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    (h𝒞 : IsLocalSpace h I 𝒞) {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : Finset 𝔼 → ℝ}
    (hS : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (hSo : ∀ X, ‖S X‖ ≤ o X) {c δ s : ℝ}
    (hc : δ ≤ c) (hδ : 0 < δ) (hs : HasWeight c o s) (hs0 : 0 ≤ s)
    (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2) :
    IsNormLocal 𝒞 c (c - δ) (24 * Real.exp 1 * s / δ) (exp (∑ X, S X)) :=
  isQuasiLocal_exp h𝒞.noEnergy one_pos hS hSs (fun X ↦ (norm_nonneg _).trans (hSo X))
    (fun X ↦ hasRaise_noEnergy (hSo X)) hc hδ hs hs0 hsδ

/-- **The inverse of the exponential** of a sum of local operators is quasi-local in the norm, at
every smaller rate. -/
theorem isNormLocal_star_exp {B : Type*} [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    {J : ℝ} (h𝒞 : IsLocalSpace h I 𝒞) {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {o : Finset 𝔼 → ℝ} (hS : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (ho : ∀ X, 0 ≤ o X)
    (hSo : ∀ X, HasRaise h I J X (S X) (o X)) {c ρ δ s r c' : ℝ} (hρ : δ ≤ ρ) (hρc : ρ ≤ c)
    (hδ : 0 < δ) (hs : HasWeight c o s) (hs0 : 0 ≤ s) (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2)
    (hc' : c' ≤ ρ - δ) (hr : 24 * Real.exp 1 * s / δ ≤ r) :
    IsNormLocal 𝒞 ρ c' r (star (exp (∑ X, S X))) := by
  have h2 : star (exp (∑ X, S X)) = exp (∑ X, -S X) := by
    rw [star_exp, star_sum]
    exact congrArg exp (Finset.sum_congr rfl fun X _ ↦ hSs X)
  rw [h2]
  have h3 := isNormLocal_exp h𝒞 (S := fun X ↦ -S X) (o := o)
    (fun X ↦ Submodule.neg_mem _ (hS X)) (fun X ↦ by rw [star_neg, hSs])
    (fun X ↦ by rw [norm_neg]; exact norm_le_of_hasColumn (hSs X) (ho X) (hSo X).column)
    hρ hδ (hs.mono ho hρc le_rfl) hs0 hsδ
  exact IsQuasiLocal.mono h3 hc' hr

/-- **The inverse of `U` is quasi-local in the norm** on every class of local operators that
contains the spaces `𝒞_X`, at the rates between `ℓ` and `c`, with the loss `ℓ` of the rate. -/
def HasLocalInverse (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c ℓ r : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
    IsLocalSpace (B := Empty) noEnergy noSupport 𝒞' → (∀ X, 𝒞 X ≤ 𝒞' X) →
      ∀ ρ, ℓ ≤ ρ → ρ ≤ c → IsNormLocal 𝒞' ρ (ρ - ℓ) r (star U)

theorem HasLocalInverse.mono {c c₁ ℓ ℓ₁ r r₁ : ℝ} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : HasLocalInverse 𝒞 c ℓ r U) (hc : c₁ ≤ c) (hℓ : ℓ ≤ ℓ₁) (hr : r ≤ r₁) :
    HasLocalInverse 𝒞 c₁ ℓ₁ r₁ U := fun 𝒞' h𝒞' hle ρ hρ hρc ↦
  IsQuasiLocal.mono (hU 𝒞' h𝒞' hle ρ (hℓ.trans hρ) (hρc.trans hc)) (by linarith) hr

/-- The steps are undone in the opposite order. -/
theorem HasLocalInverse.mul {c c' ℓ ℓ' r r' : ℝ} {U U' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU' : HasLocalInverse 𝒞 c' ℓ' r' U') (hU : HasLocalInverse 𝒞 c ℓ r U) (hc : c' ≤ c)
    (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') (hr' : 0 ≤ r') :
    HasLocalInverse 𝒞 c' (ℓ + ℓ') (r + r' * (1 + r)) (U' * U) := fun 𝒞' h𝒞' hle ρ hρ hρc ↦ by
  rw [star_mul]
  exact (IsQuasiLocal.mul (hU 𝒞' h𝒞' hle (ρ - ℓ') (by linarith) (by linarith))
    (hU' 𝒞' h𝒞' hle ρ (by linarith) hρc) (by linarith) (by linarith) hr').mono (by linarith)
      (le_of_eq (by ring))

theorem hasLocalInverse_exp {B : Type*} [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    {J : ℝ} {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {o : Finset 𝔼 → ℝ}
    (hS : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X) (ho : ∀ X, 0 ≤ o X)
    (hSo : ∀ X, HasRaise h I J X (S X) (o X)) {c δ ℓ s r : ℝ} (hδ : 0 < δ) (hℓ : δ ≤ ℓ)
    (hs : HasWeight c o s) (hs0 : 0 ≤ s) (hsδ : 12 * Real.exp 1 * s / δ ≤ 1 / 2)
    (hr : 24 * Real.exp 1 * s / δ ≤ r) : HasLocalInverse 𝒞 c ℓ r (exp (∑ X, S X)) :=
  fun 𝒞' h𝒞' hle ρ hρ hρc ↦ by
    have h2 : star (exp (∑ X, S X)) = exp (∑ X, -S X) := by
      rw [star_exp, star_sum]
      exact congrArg exp (Finset.sum_congr rfl fun X _ ↦ hSs X)
    rw [h2]
    have h3 := isNormLocal_exp h𝒞' (S := fun X ↦ -S X) (o := o)
      (fun X ↦ Submodule.neg_mem _ (hle X (hS X))) (fun X ↦ by rw [star_neg, hSs])
      (fun X ↦ by rw [norm_neg]; exact norm_le_of_hasColumn (hSs X) (ho X) (hSo X).column)
      (hℓ.trans hρ) hδ (hs.mono ho hρc le_rfl) hs0 hsδ
    exact IsQuasiLocal.mono h3 (by linarith) hr

/-- **The commutator of a transformed sum of local operators with a local operator**, with a bound
that is linear in the number of the sites. -/
theorem IsNormLocal.norm_commutator_le {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' r α : ℝ}
    (hU : IsNormLocal 𝒞 c c' r U) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hα : 0 ≤ α)
    {W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hW : ∀ X, W X ∈ 𝒞 X)
    (hWs : ∀ X, IsSelfAdjoint (W X)) (hw : HasWeight c (fun X ↦ ‖W X‖) α) {Y : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ X, ¬(X ∩ Y).Nonempty → ∀ T ∈ 𝒞 X, Commute T A) :
    ‖U * (∑ X, W X) * star U * A - A * (U * (∑ X, W X) * star U)‖ ≤
      2 * ((1 + r) * α) * Y.card * ‖A‖ := by
  -- the commutator with a family
  have key : ∀ (T : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (t : Finset 𝔼 → ℝ) (e b : ℝ),
      0 ≤ e → (∀ X, T X ∈ 𝒞 X) → (∀ X, ‖T X‖ ≤ t X) → HasWeight e t b →
      ‖(∑ X, T X) * A - A * ∑ X, T X‖ ≤ 2 * b * Y.card * ‖A‖ := by
    intro T t e b he hT hTt ht
    have ht0 : ∀ X, 0 ≤ t X := fun X ↦ (norm_nonneg _).trans (hTt X)
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ X, ‖T X * A - A * T X‖ ≤
        ∑ y ∈ Y, if y ∈ X then 2 * ‖A‖ * (Real.exp (e * X.card) * t X) else 0 := fun X ↦ by
      have h0 : ∀ y ∈ Y, 0 ≤ if y ∈ X then 2 * ‖A‖ * (Real.exp (e * X.card) * t X) else 0 :=
        fun y _ ↦ by
          have := ht0 X
          split_ifs <;> positivity
      by_cases hXY : (X ∩ Y).Nonempty
      · obtain ⟨y, hy⟩ := hXY
        refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_inter.1 hy).2)
        rw [ite_eq_left (Finset.mem_inter.1 hy).1]
        have h2 : t X ≤ Real.exp (e * X.card) * t X :=
          le_mul_of_one_le_left (ht0 X) (Real.one_le_exp (by positivity))
        calc _ ≤ ‖T X‖ * ‖A‖ + ‖A‖ * ‖T X‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ = 2 * ‖A‖ * ‖T X‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hTt X).trans h2) (by positivity)
      · rw [(hA X hXY _ (hT X)).eq, sub_self, norm_zero]
        exact Finset.sum_nonneg h0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
    rw [Finset.sum_comm]
    calc ∑ y ∈ Y, ∑ X, (if y ∈ X then 2 * ‖A‖ * (Real.exp (e * X.card) * t X) else 0)
        ≤ ∑ _y ∈ Y, 2 * ‖A‖ * b := Finset.sum_le_sum fun y _ ↦ by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (ht y) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨W', w', h1, -, -, h2, h3⟩ := hU ∅ W (fun X ↦ ‖W X‖) α hα
    ⟨hW, fun _ ↦ norm_nonneg _, fun X ↦ hasEnergyColumn_noEnergy_iff.2 le_rfl⟩ hWs
    (fun X hX ↦ absurd (Finset.empty_subset X) hX) hw
  have h4 := key W _ c α hc hW (fun _ ↦ le_rfl) hw
  have h5 := key W' w' c' (r * α) hc' h1.mem
    (fun X ↦ hasEnergyColumn_noEnergy_iff.1 (h1.column X)) h2
  have h6 : U * (∑ X, W X) * star U * A - A * (U * (∑ X, W X) * star U) =
      ((∑ X, W X) * A - A * ∑ X, W X) + ((∑ X, W' X) * A - A * ∑ X, W' X) := by
    rw [h3]; noncomm_ring
  rw [h6]
  exact (norm_add_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq (by ring)))

end PatternGap

end LGT

end
