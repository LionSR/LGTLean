/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LowStatesSubspace
import LGTLean.Reduction.PatternBasis
import LGTLean.Reduction.PatternVacua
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

With the recursion for invariant families this gives the stability of the two ground states and of
the gap above them (`LGT.PatternGap.exists_isGappedGroundSpaceOn_of_balancedPair`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.LocalCutoff LGT.UniformTrotter Filter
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
  exact (LinearMap.mkContinuous_norm_le _ (abs_nonneg 1) _).trans_eq abs_one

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
      exact (norm_mul_le _ _).trans ((mul_le_mul (norm_unitDiagonal_le hf) (norm_labelCut_le _)
        (norm_nonneg _) zero_le_one).trans (one_mul _).le)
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

/-! ### The values on the patterns -/

/-- Half the sum of the values of an operator on the two patterns, for the small sets. -/
def halfSum (p₀ p₁ : 𝔼 → κ) (n₀ : ℕ) (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : ℝ :=
  if X.card < n₀ then ((T X (ketL2 p₀) p₀).re + (T X (ketL2 p₁) p₁).re) / 2 else 0

/-- Half the difference of the values of an operator on the two patterns, for the small sets. -/
def halfDiff (p₀ p₁ : 𝔼 → κ) (n₀ : ℕ) (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : ℝ :=
  if X.card < n₀ then ((T X (ketL2 p₀) p₀).re - (T X (ketL2 p₁) p₁).re) / 2 else 0

/-- The operator without its values on the patterns: `T_X - α_X - δ_X D_X`. -/
def reducedTerm (p₀ p₁ : 𝔼 → κ) (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (n₀ : ℕ) (T : OpFamily 𝔼 κ)
    (X : Finset 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T X - (((halfSum p₀ p₁ n₀ T X : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) +
    ((halfDiff p₀ p₁ n₀ T X : ℝ) : ℂ) • unitDiagonal (𝔇.mean X))

/-- The terms on the stars. -/
def starTerm (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (γ : ℝ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (γ : ℂ) • ∑ z with 𝔇.star z = X, unitDiagonal (𝔇.g z)

omit [Fintype 𝔼] in
/-- The value on a pattern is bounded by the size relative to the energy. -/
theorem abs_value_le {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ : ℝ} {p : 𝔼 → κ}
    (hJ : 0 ≤ J) (hA : HasEnergyColumn h I J X A τ) (hp : ∀ b, h b p = 0) :
    |(A (ketL2 p) p).re| ≤ τ * J := by
  classical
  have h1 : energyLabel h I X p = 0 := funext fun b ↦ by
    rw [energyLabel]
    split_ifs
    exacts [hp b, rfl]
  have h2 : patternPart h I X A (ketL2 p) p = A (ketL2 p) p := by
    change patternCut h I X (A (patternCut h I X (ketL2 p))) p = _
    rw [patternCut_ketL2, ite_eq_left h1, patternCut, labelCut_apply, ite_eq_left h1]
  rw [← h2]
  refine (Complex.abs_re_le_norm _).trans ((lp.norm_apply_le_norm two_ne_zero _ p).trans ?_)
  refine ((patternPart h I X A).le_opNorm _).trans ?_
  have h3 : ‖(ketL2 p : ConfigL2 𝔼 κ)‖ = 1 := by
    have h4 : ⟪(ketL2 p : ConfigL2 𝔼 κ), ketL2 p⟫_ℂ = 1 := by rw [inner_ketL2, ketL2_apply]; simp
    have h5 := inner_self_eq_norm_sq (𝕜 := ℂ) (ketL2 p : ConfigL2 𝔼 κ)
    rw [h4, RCLike.one_re] at h5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5.symm
  rw [h3, mul_one]
  exact norm_patternPart_le hJ hA

section Values

variable {τ : ℝ}

omit [Fintype 𝔼] in
theorem abs_halfSum_le (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hT : HasEnergyColumn h I J X (T X) τ)
    (h₀ : ∀ b, h b p₀ = 0) (h₁ : ∀ b, h b p₁ = 0) : |halfSum p₀ p₁ n₀ T X| ≤ τ * J := by
  rw [halfSum]
  split_ifs
  · have h1 := abs_le.1 (abs_value_le hJ hT h₀)
    have h2 := abs_le.1 (abs_value_le hJ hT h₁)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rw [abs_zero]; positivity

omit [Fintype 𝔼] in
theorem abs_halfDiff_le (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hT : HasEnergyColumn h I J X (T X) τ)
    (h₀ : ∀ b, h b p₀ = 0) (h₁ : ∀ b, h b p₁ = 0) : |halfDiff p₀ p₁ n₀ T X| ≤ τ * J := by
  rw [halfDiff]
  split_ifs
  · have h1 := abs_le.1 (abs_value_le hJ hT h₀)
    have h2 := abs_le.1 (abs_value_le hJ hT h₁)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · rw [abs_zero]; positivity

end Values

namespace IsBalancedPair

variable (hp : IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀)

include hp

omit [Fintype 𝔼] [Fintype B] in
/-- The values of an invariant family: the symmetry exchanges the patterns. -/
theorem value_map (hW : IsEnergySymmetry h I π σ W) (hT : conjFamily π W T = T) (X : Finset 𝔼) :
    T X (ketL2 p₀) p₀ = T (X.map π.symm.toEmbedding) (ketL2 p₁) p₁ ∧
      T X (ketL2 p₁) p₁ = T (X.map π.symm.toEmbedding) (ketL2 p₀) p₀ := by
  obtain ⟨z₀, hz₀, h₀⟩ := hp.map_zero
  obtain ⟨z₁, hz₁, h₁⟩ := hp.map_one
  have h1 : W * T (X.map π.symm.toEmbedding) * star W = T X := congrFun hT X
  exact ⟨by rw [← hW.conj_apply_self hz₁ h₁, h1], by rw [← hW.conj_apply_self hz₀ h₀, h1]⟩

omit [Fintype 𝔼] [Fintype B] in
theorem halfDiff_map (hW : IsEnergySymmetry h I π σ W) (hT : conjFamily π W T = T)
    (X : Finset 𝔼) :
    halfDiff p₀ p₁ n₀ T (X.map π.symm.toEmbedding) = -halfDiff p₀ p₁ n₀ T X := by
  obtain ⟨h1, h2⟩ := hp.value_map hW hT X
  rw [halfDiff, halfDiff, Finset.card_map, h1, h2]
  split_ifs <;> ring

omit [Fintype 𝔼] [Fintype B] in
theorem halfSum_map (hW : IsEnergySymmetry h I π σ W) (hT : conjFamily π W T = T)
    (X : Finset 𝔼) :
    halfSum p₀ p₁ n₀ T (X.map π.symm.toEmbedding) = halfSum p₀ p₁ n₀ T X := by
  obtain ⟨h1, h2⟩ := hp.value_map hW hT X
  rw [halfSum, halfSum, Finset.card_map, h1, h2]
  split_ifs <;> ring

omit [Fintype 𝔼] [Fintype B] in
theorem reducedTerm_eq_zero (hT : T X = 0) : reducedTerm p₀ p₁ 𝔇 n₀ T X = 0 := by
  have h1 : halfSum p₀ p₁ n₀ T X = 0 := by simp [halfSum, hT]
  have h2 : halfDiff p₀ p₁ n₀ T X = 0 := by simp [halfDiff, hT]
  rw [reducedTerm, h1, h2, hT]
  simp

omit [Fintype 𝔼] [Fintype B] in
theorem reducedTerm_mem (hT : T X ∈ 𝒞 X) : reducedTerm p₀ p₁ 𝔇 n₀ T X ∈ 𝒞 X := by
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hT
    rw [hp.reducedTerm_eq_zero hT]
    exact zero_mem _
  · exact Submodule.sub_mem _ hT (Submodule.add_mem _ (Submodule.smul_mem _ _ (hp.one_mem X h0))
      (Submodule.smul_mem _ _ (hp.mean_mem h0)))

omit [Fintype 𝔼] [Fintype B] in
theorem isSelfAdjoint_reducedTerm (hT : IsSelfAdjoint (T X)) :
    IsSelfAdjoint (reducedTerm p₀ p₁ 𝔇 n₀ T X) :=
  hT.sub ((IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _)).add
    (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_unitDiagonal (hp.abs_mean_le X))))

omit [Fintype 𝔼] in
theorem hasEnergyColumn_reducedTerm {τ : ℝ} (hJ : 0 < J) (hτ : 0 ≤ τ)
    (hT : HasEnergyColumn h I J X (T X) τ) :
    HasEnergyColumn h I J X (reducedTerm p₀ p₁ 𝔇 n₀ T X) (3 * τ) := by
  have h1 := HasColumn.add (HasColumn.add hT (HasColumn.smul (hasEnergyColumn_one hJ (h := h)
    (I := I) (X := X)) (-(halfSum p₀ p₁ n₀ T X : ℂ))) fun _ ↦ zero_le_one)
    (HasColumn.smul (hasEnergyColumn_unitDiagonal hJ (hp.abs_mean_le X) X (h := h) (I := I))
      (-(halfDiff p₀ p₁ n₀ T X : ℂ))) fun _ ↦ zero_le_one
  have h2 : reducedTerm p₀ p₁ 𝔇 n₀ T X = T X + -(halfSum p₀ p₁ n₀ T X : ℂ) • 1 +
      -(halfDiff p₀ p₁ n₀ T X : ℂ) • unitDiagonal (𝔇.mean X) := by
    rw [reducedTerm, neg_smul, neg_smul]
    abel
  rw [h2]
  refine h1.mono fun l ↦ ?_
  rw [norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hJ.le.trans (le_max_right _ _))
  have h3 : |halfSum p₀ p₁ n₀ T X| * J⁻¹ ≤ τ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hJ]
    exact abs_halfSum_le hJ.le hτ hT hp.energy_zero hp.energy_one
  have h4 : |halfDiff p₀ p₁ n₀ T X| * J⁻¹ ≤ τ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hJ]
    exact abs_halfDiff_le hJ.le hτ hT hp.energy_zero hp.energy_one
  linarith

/-- **The reduced operator of a small set vanishes between the patterns.** -/
theorem patternPart_reducedTerm (hX : X.card < n₀) (hT : T X ∈ 𝒞 X) (hTs : IsSelfAdjoint (T X)) :
    patternPart h I X (reducedTerm p₀ p₁ 𝔇 n₀ T X) = 0 := by
  classical
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hT
    rw [hp.reducedTerm_eq_zero hT]
    simp [patternPart]
  have hreal : ∀ p : 𝔼 → κ, ((T X (ketL2 p) p).re : ℂ) = T X (ketL2 p) p := fun p ↦ by
    refine Complex.conj_eq_iff_re.1 ?_
    have h1 := star_ketL2_apply (T X) p p
    rw [hTs.star_eq] at h1
    exact h1.symm
  refine ext_ketL2_apply fun x y ↦ ?_
  change patternCut h I X (reducedTerm p₀ p₁ 𝔇 n₀ T X (patternCut h I X (ketL2 y))) x = 0
  rw [patternCut_ketL2]
  split_ifs with hy
  swap
  · rw [_root_.map_zero, _root_.map_zero]; rfl
  have hy' : ∀ b, I b ⊆ X → h b y = 0 := fun b hb ↦ by
    have h1 := congrFun hy b
    rwa [energyLabel, ite_eq_left hb] at h1
  have hcut : patternCut h I X (ketL2 y) = ketL2 y := by rw [patternCut_ketL2, ite_eq_left hy]
  -- the value on the pattern
  have key : ∀ a : ℂ, patternCut h I X (T X (ketL2 y)) = a • ketL2 y →
      a = (halfSum p₀ p₁ n₀ T X : ℂ) + (halfDiff p₀ p₁ n₀ T X : ℂ) * (𝔇.mean X y : ℂ) →
      patternCut h I X (reducedTerm p₀ p₁ 𝔇 n₀ T X (ketL2 y)) x = 0 := fun a ha ha' ↦ by
    have h1 : reducedTerm p₀ p₁ 𝔇 n₀ T X (ketL2 y) = T X (ketL2 y) -
        ((halfSum p₀ p₁ n₀ T X : ℂ) • ketL2 y + (halfDiff p₀ p₁ n₀ T X : ℂ) •
          unitDiagonal (𝔇.mean X) (ketL2 y)) := rfl
    rw [h1, unitDiagonal_ketL2 (hp.abs_mean_le X), smul_smul, ← add_smul, ← ha', map_sub, map_smul,
      hcut, ha, sub_self]
    rfl
  have hsum : (halfSum p₀ p₁ n₀ T X : ℂ) =
      (T X (ketL2 p₀) p₀ + T X (ketL2 p₁) p₁) / 2 := by
    rw [halfSum, ite_eq_left hX, ← hreal p₀, ← hreal p₁]
    push_cast
    simp
  have hdiff : (halfDiff p₀ p₁ n₀ T X : ℂ) =
      (T X (ketL2 p₀) p₀ - T X (ketL2 p₁) p₁) / 2 := by
    rw [halfDiff, ite_eq_left hX, ← hreal p₀, ← hreal p₁]
    push_cast
    simp
  by_cases hcell : ∃ i, 𝔇.cell i ⊆ X
  · obtain ⟨i, hi⟩ := hcell
    rcases hp.eq_or_eq X hX h0 y hy' with h1 | h1
    · refine key _ (hp.apply_zero X hX _ hT y hy' h1) ?_
      rw [hsum, hdiff, hp.mean_eq_one hi h1]
      push_cast; ring
    · refine key _ (hp.apply_one X hX _ hT y hy' h1) ?_
      rw [hsum, hdiff, hp.mean_eq_neg_one hi h1]
      push_cast; ring
  · push Not at hcell
    have h1 := hp.eq_of_no_cell X h0 hcell
    have h2 : ∀ e ∈ X, y e = p₀ e := by
      rcases hp.eq_or_eq X hX h0 y hy' with h2 | h2
      exacts [h2, fun e he ↦ (h2 e he).trans (h1 e he).symm]
    have h3 := hp.apply_zero X hX _ hT y hy' h2
    have h4 := hp.apply_one X hX _ hT y hy' fun e he ↦ (h2 e he).trans (h1 e he)
    have h5 : T X (ketL2 p₀) p₀ = T X (ketL2 p₁) p₁ := by
      have h6 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ψ y) (h3.symm.trans h4)
      simpa [ketL2_apply] using h6
    refine key _ h3 ?_
    rw [hsum, hdiff, h5]
    ring

omit [Fintype 𝔼] [Fintype B] in
theorem conj_reducedTerm (hW : IsEnergySymmetry h I π σ W) (hT : conjFamily π W T = T) :
    conjFamily π W (reducedTerm p₀ p₁ 𝔇 n₀ T) = reducedTerm p₀ p₁ 𝔇 n₀ T := funext fun X ↦ by
  have hm := hp.abs_mean_le X
  have h1 : W * unitDiagonal (𝔇.mean (X.map π.symm.toEmbedding)) * star W =
      -unitDiagonal (𝔇.mean X) := by
    rw [hW.conj_unitDiagonal (f' := fun x ↦ -𝔇.mean X x) (hp.abs_mean_le _)
      (fun x ↦ by rw [abs_neg]; exact hm x) fun x y hxy ↦ hp.mean_map X hxy]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    change _ = -(unitDiagonal (𝔇.mean X) ψ x)
    rw [unitDiagonal_apply fun x ↦ by rw [abs_neg]; exact hm x, unitDiagonal_apply hm]
    push_cast; ring
  change W * (T _ - ((halfSum p₀ p₁ n₀ T (X.map π.symm.toEmbedding) : ℂ) • 1 +
    (halfDiff p₀ p₁ n₀ T (X.map π.symm.toEmbedding) : ℂ) • unitDiagonal _)) * star W = _
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, h1, mul_one, hW.mul_star_self, hp.halfSum_map hW hT, hp.halfDiff_map hW hT,
    reducedTerm]
  have h2 : W * T (X.map π.symm.toEmbedding) * star W = T X := congrFun hT X
  rw [h2]
  push_cast
  rw [neg_smul, smul_neg, neg_neg]

omit [Fintype 𝔼] [Fintype B] in
theorem conj_starTerm (hW : IsEnergySymmetry h I π σ W) (γ : ℝ) :
    conjFamily π W (starTerm 𝔇 γ) = starTerm 𝔇 γ := funext fun X ↦ by
  change W * ((γ : ℂ) • _) * star W = _
  rw [starTerm, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_equiv ζ (fun z ↦ ?_) fun z _ ↦
    hW.conj_unitDiagonal (hp.abs_g_le z) (hp.abs_g_le _) (hp.g_map z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp.star_map]
  constructor <;> intro h1
  · rw [h1, map_perm_symm]
  · rw [← h1, map_symm_perm]

omit [Fintype 𝔼] [Fintype B] in
theorem starTerm_mul_patternCut (γ : ℝ) (X : Finset 𝔼) :
    starTerm 𝔇 γ X * patternCut h I X = 0 := by
  classical
  rw [starTerm, smul_mul_assoc, Finset.sum_mul, Finset.sum_eq_zero, smul_zero]
  intro z hz
  have hzX := (Finset.mem_filter.1 hz).2
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change unitDiagonal (𝔇.g z) (patternCut h I X ψ) x = 0
  rw [unitDiagonal_apply (hp.abs_g_le z), patternCut, labelCut_apply]
  split_ifs with hx
  · rw [hp.g_eq_zero z x fun b hb ↦ ?_, Complex.ofReal_zero, zero_mul]
    have h1 := congrFun hx b
    rwa [energyLabel, ite_eq_left (hzX ▸ hb)] at h1
  · rw [mul_zero]

omit [Fintype 𝔼] in
theorem hasEnergyColumn_starTerm (hJ : 0 < J) {γ θ : ℝ} (hγ : |γ| ≤ J * θ) (X : Finset 𝔼) :
    HasEnergyColumn h I J X (starTerm 𝔇 γ X) (Finset.card {z | 𝔇.star z = X} * θ) := by
  have h1 := HasColumn.smul (HasColumn.sum (ℓ := energyLabel h I X) (g := 1)
    (fun _ ↦ zero_le_one) (Finset.univ.filter fun z ↦ 𝔇.star z = X)
    fun z _ ↦ hasEnergyColumn_unitDiagonal hJ (hp.abs_g_le z) X) (γ : ℂ)
  refine h1.mono fun l ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hJ.le.trans (le_max_right _ _))
  have h2 : |γ| * J⁻¹ ≤ θ := by rw [← div_eq_mul_inv, div_le_iff₀ hJ]; linarith
  calc |γ| * (Finset.card {z | 𝔇.star z = X} : ℝ) * J⁻¹ =
        Finset.card {z | 𝔇.star z = X} * (|γ| * J⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

omit [Fintype B] in
theorem hasWeight_starTerm {c κ₀ θ : ℝ} (hc : 0 ≤ c) (hcκ : c ≤ κ₀) (hθ : 0 ≤ θ) :
    HasWeight c (fun X ↦ Finset.card {z | 𝔇.star z = X} * θ) (m * Real.exp (κ₀ * s₀) * θ) :=
  fun e ↦ by
  classical
  have h1 : ∑ X with e ∈ X, Real.exp (c * X.card) * (Finset.card {z | 𝔇.star z = X} * θ) =
      ∑ z with e ∈ 𝔇.star z, Real.exp (c * (𝔇.star z).card) * θ := by
    have h2 : ∀ X : Finset 𝔼, Real.exp (c * X.card) * (Finset.card {z | 𝔇.star z = X} * θ) =
        ∑ z with 𝔇.star z = X, Real.exp (c * (𝔇.star z).card) * θ := fun X ↦ by
      rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.1 hz).2], Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun X _ ↦ h2 X]
    rw [Finset.sum_comm' (t' := Finset.univ.filter fun z ↦ e ∈ 𝔇.star z)
      (s' := fun z ↦ {𝔇.star z}) fun X z ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h3, rfl⟩; exact ⟨rfl, h3⟩
        · rintro ⟨rfl, h3⟩; exact ⟨h3, rfl⟩]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_singleton _ _
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp (κ₀ * s₀) * θ) fun z _ ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hθ).trans ?_
  · exact mul_le_mul hcκ (by exact_mod_cast hp.star_card z) (Nat.cast_nonneg _) (hc.trans hcκ)
  · rw [nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.star_count e) (by positivity)

/-- **The splitting for two patterns that are different locally**, with the constant
`C_s = 3 + m e^{κ₀ s₀}`. -/
theorem hasSplitting (hW : IsEnergySymmetry h I π σ W) (h𝒞 : IsPatternSpace h I 𝒞 0) (hJ : 0 < J)
    (hn₀ : 0 < n₀) (κ₀ : ℝ) :
    HasSplitting h I J 𝒞 n₀ (3 + m * Real.exp (κ₀ * s₀)) κ₀ fun T ↦ conjFamily π W T = T := by
  classical
  intro T τ c θ hT hTs hTi hc hcκ hw
  have hτ0 := hT.nonneg
  obtain ⟨γ, hγ, hγb⟩ := hp.exists_balance (δ := halfDiff p₀ p₁ n₀ T) (hp.halfDiff_map hW hTi)
  have hθ : ∀ e : 𝔼, 0 ≤ θ := fun e ↦ (Finset.sum_nonneg fun X _ ↦
    mul_nonneg (Real.exp_pos _).le (hτ0 X)).trans (hw e)
  have hγθ : |γ| ≤ J * max θ 0 := hγb _ (mul_nonneg hJ.le (le_max_right _ _)) fun e ↦ by
    have h1 : ∑ X with e ∈ X, J * (Real.exp (c * X.card) * τ X) ≤ J * max θ 0 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hw e).trans (le_max_left _ _)) hJ.le
    refine (Finset.sum_le_sum fun X _ ↦ ?_).trans h1
    refine (abs_halfDiff_le hJ.le (hτ0 X) (hT.column X) hp.energy_zero hp.energy_one).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hτ0 X) (Real.one_le_exp
      (by positivity))) hJ.le
  let G := reducedTerm p₀ p₁ 𝔇 n₀ T
  let N := fun X ↦ excitedPart h I X (G X)
  have hGi : conjFamily π W G = G := hp.conj_reducedTerm hW hTi
  have hNi : conjFamily π W N = N := funext fun X ↦ by
    change W * excitedPart h I _ (G _) * star W = _
    rw [← hW.excitedPart_conj]
    exact congrArg _ (congrFun hGi X)
  have hcr : ∀ X, creatorPart h I X (G X) = creatorPart h I X (T X) := fun X ↦ by
    change creatorPart h I X (T X - _) = _
    rw [creatorPart_sub, sub_eq_self]
    refine creatorPart_eq_zero ?_
    exact ((Commute.one_right _).smul_right _).add_right
      ((commute_labelCut_unitDiagonal (hp.abs_mean_le X) X 0).smul_right _)
  have hparts : ∀ X, T X = ((halfSum p₀ p₁ n₀ T X : ℝ) : ℂ) •
      (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + ((halfDiff p₀ p₁ n₀ T X : ℝ) : ℂ) •
        unitDiagonal (𝔇.mean X) + (patternPart h I X (G X) + (creatorPart h I X (T X) +
          star (creatorPart h I X (T X))) + N X) := fun X ↦ by
    rw [← hcr, parts_add (hp.isSelfAdjoint_reducedTerm (hTs X))]
    exact (add_sub_cancel _ _).symm
  have hstars : ∑ X, ((halfDiff p₀ p₁ n₀ T X : ℝ) : ℂ) • unitDiagonal (𝔇.mean X) =
      ∑ X, starTerm 𝔇 γ X := by
    have h1 : ∑ X, starTerm 𝔇 γ X = (γ : ℂ) • ∑ z, unitDiagonal (𝔇.g z) := by
      simp only [starTerm]
      rw [← Finset.smul_sum, Finset.sum_fiberwise]
    rw [h1]
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    change _ = (γ : ℂ) * (∑ z, unitDiagonal (𝔇.g z)) ψ x
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have h2 := congrArg (fun r : ℝ ↦ (r : ℂ) * ψ x) (hγ x)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h2
    rw [Finset.sum_mul] at h2
    refine Eq.trans (Finset.sum_congr rfl fun X _ ↦ ?_) (h2.trans ?_)
    · change _ * (unitDiagonal (𝔇.mean X) ψ x) = _
      rw [unitDiagonal_apply (hp.abs_mean_le X), mul_assoc]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun z _ ↦ (unitDiagonal_apply (hp.abs_g_le z) ψ x).symm
  refine ⟨∑ X, halfSum p₀ p₁ n₀ T X, ∑ X, patternPart h I X (G X), N + starTerm 𝔇 γ,
    fun X ↦ 3 * τ X + Finset.card {z | 𝔇.star z = X} * max θ 0, ?_, ?_, ?_, ⟨fun X ↦ ?_, fun X ↦ ?_,
      fun X ↦ ?_⟩, fun X ↦ ?_, fun X ↦ ?_, fun e ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun X _ ↦ hparts X]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hstars]
    push_cast
    rw [Finset.sum_smul]
    abel
  · refine norm_sum_large_le hc hJ.le hn₀ hτ0 (fun X hX ↦
      hp.patternPart_reducedTerm hX (hT.mem X) (hTs X)) (fun X ↦ ?_) hw
    by_cases hX : X.card < n₀
    · rw [show patternPart h I X (G X) = 0 from
        hp.patternPart_reducedTerm hX (hT.mem X) (hTs X), norm_zero]
      exact mul_nonneg (hτ0 X) hJ.le
    · have h1 : G X = T X := by
        change T X - _ = _
        rw [halfSum, halfDiff, ite_eq_right hX, ite_eq_right hX]
        simp
      rw [h1]
      exact norm_patternPart_le hJ.le (hT.column X)
  · change conjFamily π W (N + starTerm 𝔇 γ) = _
    rw [IsEnergySymmetry.conjFamily_add, hNi, hp.conj_starTerm hW]
  · refine Submodule.add_mem _ (h𝒞.excitedPart_mem (hp.reducedTerm_mem (hT.mem X)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z hz ↦ ?_))
    rw [← (Finset.mem_filter.1 hz).2]
    exact hp.star_mem z
  · exact add_nonneg (mul_nonneg (by norm_num) (hτ0 X))
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  · exact (HasColumn.add (hasEnergyColumn_excitedPart hJ.le (mul_nonneg (by norm_num) (hτ0 X))
      (hp.hasEnergyColumn_reducedTerm hJ (hτ0 X) (hT.column X)))
      (hp.hasEnergyColumn_starTerm hJ hγθ X) fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (add_mul _ _ _).symm
  · exact (isSelfAdjoint_excitedPart (hp.isSelfAdjoint_reducedTerm (hTs X))).add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_sum _ fun z _ ↦
        isSelfAdjoint_unitDiagonal (hp.abs_g_le z)))
  · change (excitedPart h I X _ + starTerm 𝔇 γ X) * _ = 0
    rw [add_mul, excitedPart_mul_patternCut, hp.starTerm_mul_patternCut, add_zero]
  · have h1 := ((hw.const_mul (r := 3) (by norm_num)).add
      (hp.hasWeight_starTerm hc hcκ (le_max_right θ 0))) e
    rw [max_eq_left (hθ e)] at h1 ⊢
    refine h1.trans (le_of_eq ?_)
    ring

end IsBalancedPair

/-- **The low states above two patterns that are different locally.** For all `κ₀ > 0`, `m`, `s₀`
there are `a₀ > 0` and `C ≥ 0` with `C a₀ ≤ 1 / 4` and the following property. Let the energies
`h_b` with values in `{0} ∪ [J, ∞)` vanish on the two configurations `p₀`, `p₁` only, let `W` be a
symmetry of the energies that moves the sites and exchanges the patterns, and let the conditions of
`LGT.PatternGap.IsBalancedPair` hold for the sets with fewer than `n₀` sites, with at most `m` stars
at a site and at most `s₀` sites in a star. Let `V_X ∈ 𝒞_X` be self-adjoint and invariant, `W V_X
W^* = V_{π X}`, of the size `a ≤ a₀`. The space `F` and the lower bound `Δ₀` of `H₀ = ∑_b h_b` are
as in `LGT.PatternGap.exists_isGappedGroundSpaceOn`, and `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`. Then `H₀ +
∑_X V_X` has on `F` two orthonormal eigenvectors with eigenvalues in `[E₀, E₀ + 2 η]` and is at
least `E₀ + (1 - C a) Δ₀` on the vectors that are orthogonal to both; the energy inside `X₀` of a
vector `w` in their span is at most `e^{κ₀ |X₀|} (C a J + 6 η) ‖w‖²`. Both lie in every closed
subspace that contains the functions of the two patterns and is invariant under all `𝒞_X` and the
phases of `H₀`, for example a sector of a symmetry. Their span has an orthonormal basis `φ_i` with
`‖φ_i - U* 1_{p_i}‖ ≤ 4 η / ((1 - C a) Δ₀)`, where `U` is unitary and nearly local with the size
`C a` (`LGT.PatternGap.IsNearlyLocal`). -/
theorem exists_isGappedGroundSpaceOn_of_balancedPair {κ₀ : ℝ} (hκ : 0 < κ₀) (m s₀ : ℕ) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B 𝔸 Z : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Fintype B] [Fintype 𝔸] [Fintype Z] {h : B → (𝔼 → κ) → ℝ}
      {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {p₀ p₁ : 𝔼 → κ} {𝔇 : BalanceData 𝔼 κ 𝔸 Z} {ρ : Equiv.Perm 𝔸} {ζ : Equiv.Perm Z}
      {V : OpFamily 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 0 → IsEnergySymmetry h I π σ W →
      IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀ →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → conjFamily π W V = V →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      p₀ ≠ p₁ → (∀ x, (∀ b, h b x = 0) → x = p₀ ∨ x = p₁) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → ketL2 p₀ ∈ F → ketL2 p₁ ∈ F →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, χ p₀ = 0 → χ p₁ = 0 → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : Fin 2 → ConfigL2 𝔼 κ) (E : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2) ∧
        ((∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → ∀ F' : Submodule ℂ (ConfigL2 𝔼 κ),
          IsClosed (F' : Set (ConfigL2 𝔼 κ)) → ketL2 p₀ ∈ F' → ketL2 p₁ ∈ F' →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F', T ψ ∈ F') →
          (∀ s, ∀ ψ ∈ F', phase (fun x ↦ ∑ b, h b x) s ψ ∈ F') → ∀ i, Ψ i ∈ F') ∧
        ((∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (φ : Fin 2 → ConfigL2 𝔼 κ), U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
            IsNearlyLocal 𝒞 (C * a) U ∧ Orthonormal ℂ φ ∧
            (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
            ∀ i, ‖φ i - star U (ketL2 (![p₀, p₁] i))‖ ≤ 4 * η / ((1 - C * a) * Δ₀)) := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_of_splitting hκ
    (Cs := 3 + m * Real.exp (κ₀ * s₀)) (by
      have h1 : 0 ≤ (m : ℝ) * Real.exp (κ₀ * s₀) := by positivity
      linarith)
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B 𝔸 Z _ _ _ _ _ h I J n₀ 𝒞 π σ W p₀ p₁ 𝔇 ρ ζ V v a hJ hn₀ hh hI h𝒞 hW hp hV hVs hVi hw
    ha0 ha F d' S D Δ₀ η hne hpat hFc hF₀ hF₁ hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  obtain ⟨U, E, hT⟩ := H hJ hn₀ hh hI h𝒞 hW (hp.hasSplitting hW h𝒞 hJ hn₀ κ₀) hV hVs hVi hw ha0 ha
  rw [← hη] at hT
  have hr1 : C * a ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ha hC).trans hCa
  have hinj : Function.Injective ![p₀, p₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [rfl, (hne hij).elim, (hne hij.symm).elim, rfl]
  have hpat' : ∀ x, (∀ b, h b x = 0) ↔ ∃ i, ![p₀, p₁] i = x := fun x ↦
    ⟨fun hx ↦ (hpat x hx).elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h1 ↦ ⟨1, h1.symm⟩, by
      rintro ⟨i, rfl⟩ b
      fin_cases i
      exacts [hp.energy_zero b, hp.energy_one b]⟩
  obtain ⟨Ψ, E', h1, h2, heF, hlow⟩ := hT.exists_isGappedGroundSpaceOn_window hκ hJ hh
    (mul_nonneg hC ha0) hr1 h𝒞 hV.mem hVs hinj hpat' hFc
    (fun i ↦ by fin_cases i; exacts [hF₀, hF₁]) hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀
    (fun χ hχ hχp ↦ hgap χ hχ (hχp 0) (hχp 1)) hηΔ
  refine ⟨Ψ, E', _, h1, h2, fun hcut F' hFc' hF₀' hF₁' hF𝒞' hphase' ↦ ?_, fun hcut ↦ ?_⟩
  swap
  · obtain ⟨φ, h3, h4, h5⟩ := h1.exists_orthonormal_near hD hDmono hDex hcut
      (by rw [hη]; positivity) hηΔ (orthonormal_star_ketL2 hT.mem_unitary hinj) heF hlow
    exact ⟨U, φ, hT.mem_unitary, hT.isNearlyLocal, h3, h4, h5⟩
  -- the low states of the smaller subspace
  obtain ⟨Ψ₂, E₂, h3, -⟩ := hT.exists_isGappedGroundSpaceOn_window (F := F ⊓ F') hκ hJ hh
    (mul_nonneg hC ha0) hr1 h𝒞 hV.mem hVs hinj hpat' (hFc.inter hFc')
    (fun i ↦ by fin_cases i; exacts [⟨hF₀, hF₀'⟩, ⟨hF₁, hF₁'⟩])
    (fun X T hT' ψ hψ ↦ ⟨hF𝒞 X T hT' ψ hψ.1, hF𝒞' X T hT' ψ hψ.2⟩)
    (fun s ψ hψ ↦ ⟨hphase s ψ hψ.1, hphase' s ψ hψ.2⟩) hd' hdd (fun ψ hψ ↦ hFS ψ hψ.1) hD hDmono
    hDex hΔ₀ (fun χ hχ hχp ↦ hgap χ hχ.1 (hχp 0) (hχp 1)) hηΔ
  exact fun i ↦ (h1.mem_of_le hD hDmono hDex hcut hηΔ h3 inf_le_left i).2

end PatternGap

end LGT

end
