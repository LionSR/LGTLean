/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SymmetricStage

/-!
# Two patterns that are different locally

Let `p₀`, `p₁` be the two configurations without energy, and let `W` be a symmetry of the energies
that exchanges them and moves the sites, such as the translation by one step for the two
alternating fillings of a ring. An invariant family of local operators, `W T_X W^* = T_{π X}`, has
on a small set `X` two values `c_X(p₀)`, `c_X(p₁)` on the patterns, which are different in general,
so `LGT.PatternGap.IsPatternSpace.scalar` does not hold. This file moves the difference to other
sets (`LGT.PatternGap.IsBalancedPair.hasSplitting`).

Let `d_i`, `i ∈ 𝔸`, be functions of the configuration in small cells, with `d_i = s_i` on `p₀` and
`d_i = -s_i` on `p₁`, `s_i = ± 1`, and let the symmetry permute the `d_i` transitively and change
the signs `s_i`. Let the sum `∑_i d_i` be a sum of functions `g_z` on small sets, the stars, that
vanish where there is no energy. With `δ_X = (c_X(p₀) - c_X(p₁)) / 2` and the mean `D_X` of the
functions `s_i d_i` of the cells in `X`,

* `T_X - (c_X(p₀) + c_X(p₁)) / 2 - δ_X D_X` vanishes between the patterns on `X`;
* `∑_X δ_X D_X = ∑_i γ_i d_i` with `γ_i = s_i ∑_{X ⊇ cell i} δ_X / #X`, and `δ_{π X} = -δ_X`, so
  that `γ_i = γ` does not depend on `i`;
* `γ ∑_i d_i = γ ∑_z g_z`, and these terms vanish on the patterns.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ} {X : Finset 𝔼}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : OpFamily 𝔼 κ} {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B}
  {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-! ### Functions of the configuration as operators -/

/-- Multiplication by a function with values in `[-1, 1]`, and zero for the other functions. -/
def unitDiagonal (f : (𝔼 → κ) → ℝ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := by
  classical
  exact if hf : ∀ x, |f x| ≤ 1 then mulOp f 1 hf else 0

section UnitDiagonal

variable {f f' : (𝔼 → κ) → ℝ}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem unitDiagonal_apply (hf : ∀ x, |f x| ≤ 1) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    unitDiagonal f ψ x = (f x : ℂ) * ψ x := by
  rw [unitDiagonal, dite_eq_left hf]
  rfl

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem unitDiagonal_ketL2 (hf : ∀ x, |f x| ≤ 1) (y : 𝔼 → κ) :
    unitDiagonal f (ketL2 y) = (f y : ℂ) • ketL2 y := by
  classical
  refine lp.ext (funext fun z ↦ ?_)
  rw [unitDiagonal_apply hf, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z = y
  · rw [hz]
  · have h3 : (ketL2 y : ConfigL2 𝔼 κ) z = 0 := by rw [ketL2_apply]; simp [hz]
    rw [h3, mul_zero, mul_zero]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem norm_unitDiagonal_le (hf : ∀ x, |f x| ≤ 1) :
    ‖(unitDiagonal f : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ ≤ 1 := by
  rw [unitDiagonal, dite_eq_left hf]
  exact norm_mulOp_le f 1 hf zero_le_one

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem isSelfAdjoint_unitDiagonal (hf : ∀ x, |f x| ≤ 1) :
    IsSelfAdjoint (unitDiagonal f : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  refine (lp.inner_eq_tsum _ _).trans (Eq.trans (tsum_congr fun x ↦ ?_) (lp.inner_eq_tsum _ _).symm)
  change ⟪unitDiagonal f ψ x, φ x⟫_ℂ = ⟪ψ x, unitDiagonal f φ x⟫_ℂ
  rw [unitDiagonal_apply hf, unitDiagonal_apply hf, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  ring

omit [Fintype 𝔼] [Fintype B] in
theorem commute_labelCut_unitDiagonal (hf : ∀ x, |f x| ≤ 1) (X : Finset 𝔼) (l : B → ℝ) :
    Commute (labelCut (energyLabel h I X) l)
      (unitDiagonal f : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change labelCut (energyLabel h I X) l (unitDiagonal f ψ) x =
    unitDiagonal f (labelCut (energyLabel h I X) l ψ) x
  rw [labelCut_apply, unitDiagonal_apply hf, unitDiagonal_apply hf, labelCut_apply]
  split_ifs
  exacts [rfl, (mul_zero _).symm]

omit [Fintype 𝔼] in
/-- The bound relative to the energy. -/
theorem hasEnergyColumn_unitDiagonal (hJ : 0 < J) (hf : ∀ x, |f x| ≤ 1) (X : Finset 𝔼) :
    HasEnergyColumn h I J X (unitDiagonal f : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) J⁻¹ := by
  classical
  intro l F
  have h1 : ∀ k, (1 : (B → ℝ) → ℝ) k * ‖labelCut (energyLabel h I X) k *
      (unitDiagonal f : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) * labelCut (energyLabel h I X) l‖ ≤
        if k = l then 1 else 0 := fun k ↦ by
    rw [Pi.one_apply, one_mul, (commute_labelCut_unitDiagonal hf X k).eq, mul_assoc]
    split_ifs with hk
    · subst hk
      rw [labelCut_mul_self]
      exact (norm_mul_le _ _).trans (mul_le_one₀ (norm_unitDiagonal_le hf) (norm_nonneg _)
        (norm_labelCut_le _))
    · rw [labelCut_mul_of_ne hk, mul_zero, norm_zero]
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans ?_
  rw [Finset.sum_ite_eq']
  have h2 : 1 ≤ J⁻¹ * max (labelEnergy l) J := by
    calc (1 : ℝ) = J⁻¹ * J := (inv_mul_cancel₀ hJ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.2 hJ.le)
  split_ifs
  exacts [h2, zero_le_one.trans h2]

omit [Fintype 𝔼] [Fintype B] in
/-- The symmetry carries the functions along. -/
theorem IsEnergySymmetry.conj_unitDiagonal (hW : IsEnergySymmetry h I π σ W)
    (hf : ∀ x, |f x| ≤ 1) (hf' : ∀ x, |f' x| ≤ 1)
    (hff : ∀ x y, W (ketL2 y) x ≠ 0 → f' x = f y) :
    W * unitDiagonal f * star W = unitDiagonal f' := by
  have h1 : W * unitDiagonal f = unitDiagonal f' * W := by
    refine ext_ketL2_apply fun x y ↦ ?_
    change W (unitDiagonal f (ketL2 y)) x = unitDiagonal f' (W (ketL2 y)) x
    rw [unitDiagonal_apply hf', unitDiagonal_ketL2 hf, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    by_cases h0 : W (ketL2 y) x = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hff x y h0]
  rw [h1, mul_assoc, hW.mul_star_self, mul_one]

end UnitDiagonal

omit [Fintype 𝔼] [Fintype B] in
/-- An operator that commutes with the restriction to the patterns has no creators. -/
theorem creatorPart_eq_zero {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : Commute (patternCut h I X) A) : creatorPart h I X A = 0 := by
  rw [creatorPart, hA.eq, mul_assoc, patternCut_mul_self, sub_self]

omit [Fintype 𝔼] [Fintype B] in
theorem creatorPart_sub (A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    creatorPart h I X (A - A') = creatorPart h I X A - creatorPart h I X A' := by
  simp only [creatorPart, sub_mul, mul_sub]
  abel

omit [Fintype 𝔼] [Fintype B] in
theorem IsEnergySymmetry.excitedPart_conj (hW : IsEnergySymmetry h I π σ W) (X : Finset 𝔼)
    (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    excitedPart h I X (W * A * star W) =
      W * excitedPart h I (X.map π.symm.toEmbedding) A * star W := by
  rw [excitedPart, excitedPart, ← hW.patternCut_conj X, mul_add, mul_sub, mul_sub, add_mul, sub_mul,
    sub_mul, hW.conj_mul, hW.conj_mul (_ * _), hW.conj_mul (patternCut h I _) A]

omit [Fintype 𝔼] [Fintype B] in
/-- The diagonal elements of a conjugated operator. -/
theorem IsEnergySymmetry.conj_apply_self (hW : IsEnergySymmetry h I π σ W) {p q : 𝔼 → κ} {z : ℂ}
    (hz : ‖z‖ = 1) (hpq : W (ketL2 q) = z • ketL2 p) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    (W * A * star W) (ketL2 p) p = A (ketL2 q) q := by
  have h1 : star W (ketL2 p) = z⁻¹ • ketL2 q := by
    have h2 : star W (W (ketL2 q)) = ketL2 q := DFunLike.congr_fun hW.star_mul_self _
    have h3 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
    rw [← h2, hpq, map_smul, smul_smul, inv_mul_cancel₀ h3, one_smul]
  have h4 : ⟪ketL2 p, W (A (star W (ketL2 p)))⟫_ℂ = ⟪star W (ketL2 p), A (star W (ketL2 p))⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left W _ _).symm
  have h5 : (W * A * star W) (ketL2 p) p = ⟪ketL2 p, W (A (star W (ketL2 p)))⟫_ℂ :=
    (inner_ketL2 p _).symm
  rw [h5, h4, h1, map_smul, inner_smul_left, inner_smul_right, inner_ketL2, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_inv, hz]
  simp

/-! ### The data -/

/-- **The functions that distinguish two patterns**: functions `d_i` of cells of sites, their signs,
and functions `g_z` of the stars. -/
structure BalanceData (𝔼 κ 𝔸 Z : Type*) where
  /-- The sites on which `d_i` depends. -/
  cell : 𝔸 → Finset 𝔼
  /-- The functions of the cells. -/
  d : 𝔸 → (𝔼 → κ) → ℝ
  /-- The value of `d_i` on the first pattern. -/
  sign : 𝔸 → ℝ
  /-- The sites on which `g_z` depends. -/
  star : Z → Finset 𝔼
  /-- The functions of the stars. -/
  g : Z → (𝔼 → κ) → ℝ

variable {𝔸 Z : Type*} [Fintype 𝔸] [Fintype Z]

/-- The mean of the functions `s_i d_i` of the cells in `X`. -/
def BalanceData.mean (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (X : Finset 𝔼) (x : 𝔼 → κ) : ℝ :=
  (∑ i with 𝔇.cell i ⊆ X, 𝔇.sign i * 𝔇.d i x) / Finset.card {i | 𝔇.cell i ⊆ X}

/-- **Two patterns that a symmetry exchanges and local functions distinguish**, as in the module
docstring. Every site is in at most `m` stars, and a star has at most `s₀` sites. -/
structure IsBalancedPair (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ)
    (π : Equiv.Perm 𝔼) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (p₀ p₁ : 𝔼 → κ)
    (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (ρ : Equiv.Perm 𝔸) (ζ : Equiv.Perm Z) (m s₀ : ℕ) : Prop where
  /-- The patterns have no energy. -/
  energy_zero : ∀ b, h b p₀ = 0
  energy_one : ∀ b, h b p₁ = 0
  /-- A configuration without energy in a small set is one of the patterns there. -/
  eq_or_eq : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₀ e) ∨ ∀ e ∈ X, x e = p₁ e
  /-- The operators of a small set are diagonal between the patterns, with the value of the
  pattern. -/
  apply_zero : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₀ e) → patternCut h I X (A (ketL2 x)) = A (ketL2 p₀) p₀ • ketL2 x
  apply_one : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₁ e) → patternCut h I X (A (ketL2 x)) = A (ketL2 p₁) p₁ • ketL2 x
  /-- The patterns agree on the sets without cells. -/
  eq_of_no_cell : ∀ X, 𝒞 X ≠ ⊥ → (∀ i, ¬𝔇.cell i ⊆ X) → ∀ e ∈ X, p₀ e = p₁ e
  /-- The symmetry exchanges the patterns. -/
  map_zero : ∃ z : ℂ, ‖z‖ = 1 ∧ W (ketL2 p₀) = z • ketL2 p₁
  map_one : ∃ z : ℂ, ‖z‖ = 1 ∧ W (ketL2 p₁) = z • ketL2 p₀
  /-- The local spaces contain the constants and the functions of the cells. -/
  one_mem : ∀ X, 𝒞 X ≠ ⊥ → 1 ∈ 𝒞 X
  cell_mem : ∀ X, 𝒞 X ≠ ⊥ → ∀ i, 𝔇.cell i ⊆ X → unitDiagonal (𝔇.d i) ∈ 𝒞 X
  cell_nonempty : ∀ i, (𝔇.cell i).Nonempty
  abs_d_le : ∀ i x, |𝔇.d i x| ≤ 1
  d_local : ∀ i x y, (∀ e ∈ 𝔇.cell i, x e = y e) → 𝔇.d i x = 𝔇.d i y
  d_zero : ∀ i, 𝔇.d i p₀ = 𝔇.sign i
  d_one : ∀ i, 𝔇.d i p₁ = -𝔇.sign i
  sign_mul_self : ∀ i, 𝔇.sign i * 𝔇.sign i = 1
  /-- The symmetry permutes the cells and changes the signs. -/
  cell_map : ∀ i, 𝔇.cell (ρ i) = (𝔇.cell i).map π.toEmbedding
  d_map : ∀ i x y, W (ketL2 y) x ≠ 0 → 𝔇.d (ρ i) x = 𝔇.d i y
  sign_map : ∀ i, 𝔇.sign (ρ i) = -𝔇.sign i
  transitive : ∀ i j, ∃ n : ℕ, ρ^[n] i = j
  /-- The sum of the functions of the cells is that of the functions of the stars. -/
  sum_eq : ∀ x, ∑ i, 𝔇.d i x = ∑ z, 𝔇.g z x
  abs_g_le : ∀ z x, |𝔇.g z x| ≤ 1
  star_mem : ∀ z, unitDiagonal (𝔇.g z) ∈ 𝒞 (𝔇.star z)
  g_eq_zero : ∀ z x, (∀ b, I b ⊆ 𝔇.star z → h b x = 0) → 𝔇.g z x = 0
  star_map : ∀ z, 𝔇.star (ζ z) = (𝔇.star z).map π.toEmbedding
  g_map : ∀ z x y, W (ketL2 y) x ≠ 0 → 𝔇.g (ζ z) x = 𝔇.g z y
  star_card : ∀ z, (𝔇.star z).card ≤ s₀
  star_count : ∀ e, Finset.card {z | e ∈ 𝔇.star z} ≤ m

variable {p₀ p₁ : 𝔼 → κ} {𝔇 : BalanceData 𝔼 κ 𝔸 Z} {ρ : Equiv.Perm 𝔸} {ζ : Equiv.Perm Z}
  {m s₀ : ℕ}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem map_symm_subset_iff [DecidableEq 𝔼] {Y : Finset 𝔼} :
    Y ⊆ X.map π.symm.toEmbedding ↔ Y.map π.toEmbedding ⊆ X := by
  conv_rhs => rw [← map_perm_symm π X]
  exact Finset.map_subset_map.symm

namespace IsBalancedPair

variable (hp : IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀)

include hp

/-! ### The mean of the functions of the cells -/

omit [Fintype 𝔼] [Fintype B] in
theorem abs_mean_le (X : Finset 𝔼) (x : 𝔼 → κ) : |𝔇.mean X x| ≤ 1 := by
  rw [BalanceData.mean, abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans
    (le_of_eq (by rw [nsmul_eq_mul, mul_one])))
  have h1 : |𝔇.sign i| = 1 := by
    rcases mul_self_eq_one_iff.1 (hp.sign_mul_self i) with h1 | h1 <;> rw [h1] <;> simp
  rw [abs_mul, h1, one_mul]
  exact hp.abs_d_le i x

omit [Fintype 𝔼] [Fintype B] in
theorem mean_eq_one {i : 𝔸} (hi : 𝔇.cell i ⊆ X) {x : 𝔼 → κ} (hx : ∀ e ∈ X, x e = p₀ e) :
    𝔇.mean X x = 1 := by
  have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ 𝔇.cell i ⊆ X), 𝔇.sign i * 𝔇.d i x = 1 :=
    fun i hi ↦ by
    rw [hp.d_local i x p₀ fun e he ↦ hx e ((Finset.mem_filter.1 hi).2 he), hp.d_zero,
      hp.sign_mul_self]
  rw [BalanceData.mean, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, by simpa using hi⟩).ne')

omit [Fintype 𝔼] [Fintype B] in
theorem mean_eq_neg_one {i : 𝔸} (hi : 𝔇.cell i ⊆ X) {x : 𝔼 → κ} (hx : ∀ e ∈ X, x e = p₁ e) :
    𝔇.mean X x = -1 := by
  have h1 : ∀ i ∈ Finset.univ.filter (fun i ↦ 𝔇.cell i ⊆ X), 𝔇.sign i * 𝔇.d i x = -1 :=
    fun i hi ↦ by
    rw [hp.d_local i x p₁ fun e he ↦ hx e ((Finset.mem_filter.1 hi).2 he), hp.d_one, mul_neg,
      hp.sign_mul_self]
  rw [BalanceData.mean, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one,
    neg_div]
  rw [div_self (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, by simpa using hi⟩).ne')]

omit [Fintype 𝔼] [Fintype B] in
theorem mean_mem (hX : 𝒞 X ≠ ⊥) : unitDiagonal (𝔇.mean X) ∈ 𝒞 X := by
  have h1 : (unitDiagonal (𝔇.mean X) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) =
      ∑ i with 𝔇.cell i ⊆ X, ((𝔇.sign i / Finset.card {i | 𝔇.cell i ⊆ X} : ℝ) : ℂ) •
        unitDiagonal (𝔇.d i) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [unitDiagonal_apply (hp.abs_mean_le X), _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply,
      BalanceData.mean, Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = _ * (unitDiagonal (𝔇.d i) ψ x)
    rw [unitDiagonal_apply (hp.abs_d_le i)]
    push_cast
    ring
  rw [h1]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (hp.cell_mem X hX i (Finset.mem_filter.1 hi).2)

omit [Fintype 𝔼] [Fintype B] in
theorem cell_subset_iff (i : 𝔸) (X : Finset 𝔼) :
    𝔇.cell (ρ i) ⊆ X ↔ 𝔇.cell i ⊆ X.map π.symm.toEmbedding := by
  rw [hp.cell_map, map_symm_subset_iff]

omit [Fintype 𝔼] [Fintype B] in
theorem card_cells (X : Finset 𝔼) : Finset.card {i | 𝔇.cell i ⊆ X} =
    Finset.card {i | 𝔇.cell i ⊆ X.map π.symm.toEmbedding} := by
  refine (Finset.card_equiv ρ fun i ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hp.cell_subset_iff i X).symm

omit [Fintype 𝔼] [Fintype B] in
/-- The symmetry changes the sign of the mean. -/
theorem mean_map (X : Finset 𝔼) {x y : 𝔼 → κ} (hxy : W (ketL2 y) x ≠ 0) :
    -𝔇.mean X x = 𝔇.mean (X.map π.symm.toEmbedding) y := by
  rw [BalanceData.mean, BalanceData.mean, hp.card_cells X, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine (Finset.sum_equiv ρ (fun i ↦ ?_) fun i _ ↦ ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hp.cell_subset_iff i X).symm
  · rw [hp.d_map i x y hxy, hp.sign_map]
    ring

/-! ### Moving the difference to the stars -/

omit [Fintype B] in
/-- **The difference of the two patterns moves to the stars.** If `δ_{π X} = -δ_X`, then
`∑_X δ_X D_X = γ ∑_z g_z` with `|γ| ≤ max_e ∑_{X ∋ e} |δ_X|`. -/
theorem exists_balance {δ : Finset 𝔼 → ℝ} (hδ : ∀ X, δ (X.map π.symm.toEmbedding) = -δ X) :
    ∃ γ : ℝ, (∀ x, ∑ X, δ X * 𝔇.mean X x = γ * ∑ z, 𝔇.g z x) ∧
      ∀ θ, 0 ≤ θ → (∀ e, ∑ X with e ∈ X, |δ X| ≤ θ) → |γ| ≤ θ := by
  classical
  let γ : 𝔸 → ℝ := fun i ↦ 𝔇.sign i *
    ∑ X with 𝔇.cell i ⊆ X, δ X / Finset.card {i | 𝔇.cell i ⊆ X}
  have h1 : ∀ i, γ (ρ i) = γ i := fun i ↦ by
    simp only [γ, hp.sign_map]
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_bij (fun X _ ↦ X.map π.symm.toEmbedding) (fun X hX ↦ ?_)
      (fun X _ Y _ hXY ↦ ?_) (fun X hX ↦ ⟨X.map π.toEmbedding, ?_, map_symm_perm π X⟩)
      fun X _ ↦ ?_
    · have h2 := (Finset.mem_filter.1 hX).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp.cell_subset_iff i X).1 h2⟩
    · have h2 := congrArg (fun X ↦ X.map π.toEmbedding) hXY
      simpa only [map_perm_symm] using h2
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp.cell_subset_iff i _).2 ?_⟩
      rw [map_symm_perm]
      exact (Finset.mem_filter.1 hX).2
    · rw [hδ, ← hp.card_cells X, neg_div]
  have h2 : ∀ i j, γ i = γ j := fun i j ↦ by
    obtain ⟨n, rfl⟩ := hp.transitive i j
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h1, ← ih]
  have h3 : ∀ x, ∑ X, δ X * 𝔇.mean X x = ∑ i, γ i * 𝔇.d i x := fun x ↦ by
    simp only [γ, BalanceData.mean, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm' (t' := Finset.univ)
      (s' := fun i ↦ Finset.univ.filter fun X ↦ 𝔇.cell i ⊆ X) fun X i ↦ by simp]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun X _ ↦ ?_
    ring
  rcases isEmpty_or_nonempty 𝔸 with h0 | ⟨⟨i₀⟩⟩
  · refine ⟨0, fun x ↦ ?_, fun θ hθ _ ↦ by rwa [abs_zero]⟩
    rw [h3, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
  · refine ⟨γ i₀, fun x ↦ ?_, fun θ _ hθe ↦ ?_⟩
    · rw [h3, ← hp.sum_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i i₀]
    · obtain ⟨e, he⟩ := hp.cell_nonempty i₀
      have h4 : |𝔇.sign i₀| = 1 := by
        rcases mul_self_eq_one_iff.1 (hp.sign_mul_self i₀) with h1 | h1 <;> rw [h1] <;> simp
      rw [show γ i₀ = _ from rfl, abs_mul, h4, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_trans
        (Finset.sum_le_sum fun X hX ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (t := Finset.univ.filter fun X ↦ e ∈ X) (fun X hX ↦ ?_) fun X _ _ ↦ abs_nonneg (δ X)))
        (hθe e))
      · rw [abs_div, Nat.abs_cast]
        refine div_le_self (abs_nonneg _) ?_
        exact_mod_cast Finset.card_pos.2 ⟨i₀, by simpa using hX⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hX).2 he⟩

end IsBalancedPair

end PatternGap

end LGT

end
