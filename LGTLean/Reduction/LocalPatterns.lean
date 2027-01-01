/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.SymmetricStage

/-!
# Families of local operators and two patterns on every small set

The configurations without energy of the local terms `h_b` need not come from global patterns. On
the ring with an odd number of cells an alternating filling does not close, but on every set `X`
that is smaller than the ring there are exactly two alternating fillings. This file splits an
invariant family of local operators, `W T_X W^* = T_{π X}`, with **two patterns `P_X(0)`, `P_X(1)`
for every small set `X`** (`LGT.PatternGap.IsLocallyBalanced`).

Let `d_i`, `i ∈ 𝔸`, be functions of the configuration in small cells, with opposite values `± 1` on
the two patterns of every small `X` that contains the cell, and let the symmetry permute the `d_i`
transitively. Let `∑_i d_i` be a sum of functions `g_z` on small sets, the stars, that vanish where
there is no energy. With the values `v_X(0)`, `v_X(1)` of `T_X` on the two patterns let

`α_X = (v_X(0) + v_X(1)) / 2`, `c_{X,i} = d_i(P_X(0)) (v_X(0) - v_X(1)) / (2 #X)`,

`#X` the number of the cells in `X`. They do not change if the two patterns of `X` are exchanged. So

* `T_X - α_X - ∑_i c_{X,i} d_i` vanishes between the patterns on `X`;
* `c_{π X, ρ i} = c_{X,i}`, and `γ = ∑_X c_{X,i}` does not depend on `i`;
* `∑_X ∑_i c_{X,i} d_i = γ ∑_z g_z`, and these terms vanish on the patterns.

This is `LGT.PatternGap.IsLocallyBalanced.hasSplitting`. No configuration that is without energy
everywhere is needed. The case of two global patterns is in `LGTLean/Reduction/PatternBalance.lean`.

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

/-- **Two patterns on every small set that local functions distinguish**, as in the module
docstring. The signs of the data are not used. Every site is in at most `m` stars, and a star has at
most `s₀` sites. -/
structure IsLocallyBalanced (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ)
    (π : Equiv.Perm 𝔼) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (P : Finset 𝔼 → Bool → 𝔼 → κ)
    (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (ρ : Equiv.Perm 𝔸) (ζ : Equiv.Perm Z) (m s₀ : ℕ) : Prop where
  /-- The patterns of a set have no energy there. -/
  energy_zero : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ a b, I b ⊆ X → h b (P X a) = 0
  /-- A configuration without energy in a small set is one of its patterns there. -/
  eq_or_eq : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    ∃ a, ∀ e ∈ X, x e = P X a e
  /-- The operators of a small set are diagonal between its patterns, with the value of the
  pattern. -/
  apply_eq : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, ∀ a x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = P X a e) →
      patternCut h I X (A (ketL2 x)) = A (ketL2 (P X a)) (P X a) • ketL2 x
  /-- The patterns agree on the sets without cells. -/
  eq_of_no_cell : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → (∀ i, ¬𝔇.cell i ⊆ X) →
    ∀ e ∈ X, P X false e = P X true e
  /-- The functions of the cells have opposite values `± 1` on the patterns. -/
  d_mul_self : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ i, 𝔇.cell i ⊆ X →
    𝔇.d i (P X false) * 𝔇.d i (P X false) = 1
  d_true : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ i, 𝔇.cell i ⊆ X →
    𝔇.d i (P X true) = -𝔇.d i (P X false)
  /-- The symmetry maps a pattern to a configuration, up to a phase. -/
  map_pattern : ∀ X a, ∃ (y : 𝔼 → κ) (z : ℂ), ‖z‖ = 1 ∧ W (ketL2 (P X a)) = z • ketL2 y
  /-- The local spaces contain the constants and the functions of the cells. -/
  one_mem : ∀ X, 𝒞 X ≠ ⊥ → 1 ∈ 𝒞 X
  cell_mem : ∀ X, 𝒞 X ≠ ⊥ → ∀ i, 𝔇.cell i ⊆ X → unitDiagonal (𝔇.d i) ∈ 𝒞 X
  cell_nonempty : ∀ i, (𝔇.cell i).Nonempty
  abs_d_le : ∀ i x, |𝔇.d i x| ≤ 1
  d_local : ∀ i x y, (∀ e ∈ 𝔇.cell i, x e = y e) → 𝔇.d i x = 𝔇.d i y
  /-- The symmetry permutes the cells transitively. -/
  cell_map : ∀ i, 𝔇.cell (ρ i) = (𝔇.cell i).map π.toEmbedding
  d_map : ∀ i x y, W (ketL2 y) x ≠ 0 → 𝔇.d (ρ i) x = 𝔇.d i y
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

variable {P : Finset 𝔼 → Bool → 𝔼 → κ} {𝔇 : BalanceData 𝔼 κ 𝔸 Z} {ρ : Equiv.Perm 𝔸}
  {ζ : Equiv.Perm Z} {m s₀ : ℕ}

/-! ### The values on the patterns -/

/-- The value of `T_X` on a pattern of `X`. -/
def patternValue (P : Finset 𝔼 → Bool → 𝔼 → κ) (T : OpFamily 𝔼 κ) (X : Finset 𝔼) (a : Bool) : ℝ :=
  (T X (ketL2 (P X a)) (P X a)).re

/-- The mean of the two values, for the small sets. -/
def meanValue (P : Finset 𝔼 → Bool → 𝔼 → κ) (n₀ : ℕ) (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : ℝ :=
  if X.card < n₀ then (patternValue P T X false + patternValue P T X true) / 2 else 0

/-- The coefficient of `d_i` in the difference of the two values, for the small sets. It does not
change if the two patterns are exchanged. -/
def cellCoeff (P : Finset 𝔼 → Bool → 𝔼 → κ) (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (n₀ : ℕ)
    (T : OpFamily 𝔼 κ) (X : Finset 𝔼) (i : 𝔸) : ℝ :=
  if X.card < n₀ ∧ 𝔇.cell i ⊆ X then 𝔇.d i (P X false) *
    ((patternValue P T X false - patternValue P T X true) / 2) /
      Finset.card {i | 𝔇.cell i ⊆ X} else 0

/-- The operator without its values on the patterns. -/
def balancedTerm (P : Finset 𝔼 → Bool → 𝔼 → κ) (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (n₀ : ℕ)
    (T : OpFamily 𝔼 κ) (X : Finset 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  T X - (((meanValue P n₀ T X : ℝ) : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) +
    ∑ i, ((cellCoeff P 𝔇 n₀ T X i : ℝ) : ℂ) • unitDiagonal (𝔇.d i))

/-- The terms on the stars. -/
def starTerm (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (γ : ℝ) (X : Finset 𝔼) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  (γ : ℂ) • ∑ z with 𝔇.star z = X, unitDiagonal (𝔇.g z)

omit [Fintype 𝔼] in
/-- The value on a pattern is bounded by the size relative to the energy. -/
theorem abs_value_le {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ : ℝ} {p : 𝔼 → κ}
    (hJ : 0 ≤ J) (hA : HasEnergyColumn h I J X A τ) (hp : ∀ b, I b ⊆ X → h b p = 0) :
    |(A (ketL2 p) p).re| ≤ τ * J := by
  classical
  have h1 : energyLabel h I X p = 0 := funext fun b ↦ by
    rw [energyLabel]
    split_ifs with hb
    exacts [hp b hb, rfl]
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

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem map_symm_subset_iff [DecidableEq 𝔼] {Y : Finset 𝔼} :
    Y ⊆ X.map π.symm.toEmbedding ↔ Y.map π.toEmbedding ⊆ X := by
  conv_rhs => rw [← map_perm_symm π X]
  exact Finset.map_subset_map.symm

namespace IsLocallyBalanced

variable (hp : IsLocallyBalanced h I 𝒞 n₀ π W P 𝔇 ρ ζ m s₀)

include hp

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
theorem patternValue_eq_zero (hT : T X = 0) (a : Bool) : patternValue P T X a = 0 := by
  simp [patternValue, hT]

omit [Fintype 𝔼] in
theorem abs_patternValue_le {τ : ℝ} (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hX : X.card < n₀) (hTm : T X ∈ 𝒞 X)
    (hT : HasEnergyColumn h I J X (T X) τ) (a : Bool) : |patternValue P T X a| ≤ τ * J := by
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hTm
    rw [hp.patternValue_eq_zero hTm, abs_zero]
    positivity
  · exact abs_value_le hJ hT (hp.energy_zero X hX h0 a)

omit [Fintype 𝔼] in
theorem abs_meanValue_le {τ : ℝ} (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hTm : T X ∈ 𝒞 X)
    (hT : HasEnergyColumn h I J X (T X) τ) : |meanValue P n₀ T X| ≤ τ * J := by
  rw [meanValue]
  split_ifs with hX
  · have h1 := abs_le.1 (hp.abs_patternValue_le hJ hτ hX hTm hT false)
    have h2 := abs_le.1 (hp.abs_patternValue_le hJ hτ hX hTm hT true)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rw [abs_zero]; positivity

omit [Fintype 𝔼] in
theorem abs_cellCoeff_le {τ : ℝ} (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hTm : T X ∈ 𝒞 X)
    (hT : HasEnergyColumn h I J X (T X) τ) (i : 𝔸) : |cellCoeff P 𝔇 n₀ T X i| ≤
      if 𝔇.cell i ⊆ X then τ * J / Finset.card {i | 𝔇.cell i ⊆ X} else 0 := by
  rw [cellCoeff]
  by_cases hi : 𝔇.cell i ⊆ X
  · rw [ite_eq_left hi]
    split_ifs with hX
    · have h1 := abs_le.1 (hp.abs_patternValue_le hJ hτ hX.1 hTm hT false)
      have h2 := abs_le.1 (hp.abs_patternValue_le hJ hτ hX.1 hTm hT true)
      rw [abs_div, Nat.abs_cast, abs_mul]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h3 : |(patternValue P T X false - patternValue P T X true) / 2| ≤ τ * J :=
        abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      exact (mul_le_mul (hp.abs_d_le i _) h3 (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    · rw [abs_zero]; positivity
  · rw [ite_eq_right fun h ↦ hi h.2, abs_zero, ite_eq_right hi]

omit [Fintype 𝔼] in
theorem sum_abs_cellCoeff_le {τ : ℝ} (hJ : 0 ≤ J) (hτ : 0 ≤ τ) (hTm : T X ∈ 𝒞 X)
    (hT : HasEnergyColumn h I J X (T X) τ) : ∑ i, |cellCoeff P 𝔇 n₀ T X i| ≤ τ * J := by
  refine (Finset.sum_le_sum fun i _ ↦ hp.abs_cellCoeff_le hJ hτ hTm hT i).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Finset.card {i | 𝔇.cell i ⊆ X}) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]; positivity
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h0.ne')).le

/-! ### The balanced terms -/

omit [Fintype 𝔼] [Fintype B] in
theorem balancedTerm_eq_zero (hT : T X = 0) : balancedTerm P 𝔇 n₀ T X = 0 := by
  have h1 : meanValue P n₀ T X = 0 := by simp [meanValue, hp.patternValue_eq_zero hT]
  have h2 : ∀ i, cellCoeff P 𝔇 n₀ T X i = 0 := fun i ↦ by
    simp [cellCoeff, hp.patternValue_eq_zero hT]
  rw [balancedTerm, h1, hT]
  simp [h2]

omit [Fintype 𝔼] [Fintype B] in
theorem balancedTerm_mem (hT : T X ∈ 𝒞 X) : balancedTerm P 𝔇 n₀ T X ∈ 𝒞 X := by
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hT
    rw [hp.balancedTerm_eq_zero hT]
    exact zero_mem _
  · refine Submodule.sub_mem _ hT (Submodule.add_mem _ (Submodule.smul_mem _ _ (hp.one_mem X h0))
      (Submodule.sum_mem _ fun i _ ↦ ?_))
    by_cases hi : 𝔇.cell i ⊆ X
    · exact Submodule.smul_mem _ _ (hp.cell_mem X h0 i hi)
    · rw [cellCoeff, ite_eq_right fun h ↦ hi h.2, Complex.ofReal_zero, zero_smul]
      exact zero_mem _

omit [Fintype 𝔼] [Fintype B] in
theorem isSelfAdjoint_balancedTerm (hT : IsSelfAdjoint (T X)) :
    IsSelfAdjoint (balancedTerm P 𝔇 n₀ T X) :=
  hT.sub ((IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _)).add
    (isSelfAdjoint_sum _ fun i _ ↦
      IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_unitDiagonal (hp.abs_d_le i))))

omit [Fintype 𝔼] in
theorem hasEnergyColumn_balancedTerm {τ : ℝ} (hJ : 0 < J) (hτ : 0 ≤ τ) (hTm : T X ∈ 𝒞 X)
    (hT : HasEnergyColumn h I J X (T X) τ) :
    HasEnergyColumn h I J X (balancedTerm P 𝔇 n₀ T X) (3 * τ) := by
  have h1 := HasColumn.add (HasColumn.add hT (HasColumn.smul (hasEnergyColumn_one hJ (h := h)
    (I := I) (X := X)) (-(meanValue P n₀ T X : ℂ))) fun _ ↦ zero_le_one)
    (HasColumn.sum (ℓ := energyLabel h I X) (g := 1) (fun _ ↦ zero_le_one) Finset.univ fun i _ ↦
      HasColumn.smul (hasEnergyColumn_unitDiagonal hJ (hp.abs_d_le i) X (h := h) (I := I))
        (-(cellCoeff P 𝔇 n₀ T X i : ℂ))) fun _ ↦ zero_le_one
  have h2 : balancedTerm P 𝔇 n₀ T X = T X + -(meanValue P n₀ T X : ℂ) • 1 +
      ∑ i, -(cellCoeff P 𝔇 n₀ T X i : ℂ) • unitDiagonal (𝔇.d i) := by
    simp only [balancedTerm, neg_smul, Finset.sum_neg_distrib]
    abel
  rw [h2]
  refine h1.mono fun l ↦ ?_
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hJ.le.trans (le_max_right _ _))
  have h3 : |meanValue P n₀ T X| * J⁻¹ ≤ τ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hJ]
    exact hp.abs_meanValue_le hJ.le hτ hTm hT
  have h4 : (∑ i, |cellCoeff P 𝔇 n₀ T X i|) * J⁻¹ ≤ τ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hJ]
    exact hp.sum_abs_cellCoeff_le hJ.le hτ hTm hT
  linarith

omit [Fintype 𝔼] [Fintype B] in
/-- The sum of the functions of the cells on a pattern. -/
theorem sum_cellCoeff_mul (hX : X.card < n₀) (h0 : 𝒞 X ≠ ⊥) {i₀ : 𝔸} (hi₀ : 𝔇.cell i₀ ⊆ X)
    {a : Bool} {y : 𝔼 → κ} (hy : ∀ e ∈ X, y e = P X a e) :
    meanValue P n₀ T X + ∑ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i y = patternValue P T X a := by
  set δ := (patternValue P T X false - patternValue P T X true) / 2 with hδ
  set N := ((Finset.card {i | 𝔇.cell i ⊆ X} : ℕ) : ℝ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i₀, by simpa using hi₀⟩).ne'
  have h1 : ∀ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i y =
      if 𝔇.cell i ⊆ X then (if a then -δ else δ) / N else 0 := fun i ↦ by
    rw [cellCoeff]
    by_cases hi : 𝔇.cell i ⊆ X
    · rw [ite_eq_left ⟨hX, hi⟩, ite_eq_left hi, hp.d_local i y (P X a) fun e he ↦ hy e (hi he)]
      have h2 := hp.d_mul_self X hX h0 i hi
      cases a
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_mul_eq_mul_div, mul_right_comm, h2, one_mul]
      · simp only [ite_true]
        rw [hp.d_true X hX h0 i hi, div_mul_eq_mul_div, mul_neg, mul_right_comm, h2, one_mul]
    · rw [ite_eq_right fun h ↦ hi h.2, ite_eq_right hi, zero_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hN0, meanValue, ite_eq_left hX]
  cases a
  · simp only [Bool.false_eq_true, ite_false, hδ]; ring
  · simp only [ite_true, hδ]; ring

omit [Fintype 𝔼] [Fintype B] in
/-- Without a cell in `X` the two values are the same. -/
theorem patternValue_eq_of_no_cell (hX : X.card < n₀) (hT : T X ∈ 𝒞 X)
    (hcell : ∀ i, ¬𝔇.cell i ⊆ X) : T X (ketL2 (P X false)) (P X false) =
      T X (ketL2 (P X true)) (P X true) := by
  classical
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hT
    rw [hT]; rfl
  have h1 := hp.eq_of_no_cell X hX h0 hcell
  have hy := hp.energy_zero X hX h0 false
  have h3 := hp.apply_eq X hX _ hT false _ hy fun e _ ↦ rfl
  have h4 := hp.apply_eq X hX _ hT true _ hy h1
  have h6 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ψ (P X false)) (h3.symm.trans h4)
  simpa [ketL2_apply] using h6

/-- **The balanced operator of a small set vanishes between the patterns.** -/
theorem patternPart_balancedTerm (hX : X.card < n₀) (hT : T X ∈ 𝒞 X)
    (hTs : IsSelfAdjoint (T X)) : patternPart h I X (balancedTerm P 𝔇 n₀ T X) = 0 := by
  classical
  by_cases h0 : 𝒞 X = ⊥
  · rw [h0, Submodule.mem_bot] at hT
    rw [hp.balancedTerm_eq_zero hT]
    simp [patternPart]
  have hreal : ∀ p : 𝔼 → κ, ((T X (ketL2 p) p).re : ℂ) = T X (ketL2 p) p := fun p ↦ by
    refine Complex.conj_eq_iff_re.1 ?_
    have h1 := star_ketL2_apply (T X) p p
    rw [hTs.star_eq] at h1
    exact h1.symm
  refine ext_ketL2_apply fun x y ↦ ?_
  change patternCut h I X (balancedTerm P 𝔇 n₀ T X (patternCut h I X (ketL2 y))) x = 0
  rw [patternCut_ketL2]
  split_ifs with hy
  swap
  · rw [_root_.map_zero, _root_.map_zero]; rfl
  have hy' : ∀ b, I b ⊆ X → h b y = 0 := fun b hb ↦ by
    have h1 := congrFun hy b
    rwa [energyLabel, ite_eq_left hb] at h1
  have hcut : patternCut h I X (ketL2 y) = ketL2 y := by rw [patternCut_ketL2, ite_eq_left hy]
  obtain ⟨a, ha⟩ := hp.eq_or_eq X hX h0 y hy'
  have h1 : balancedTerm P 𝔇 n₀ T X (ketL2 y) = T X (ketL2 y) -
      ((meanValue P n₀ T X + ∑ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i y : ℝ) : ℂ) • ketL2 y := by
    change T X (ketL2 y) - ((meanValue P n₀ T X : ℂ) • ketL2 y +
      (∑ i, ((cellCoeff P 𝔇 n₀ T X i : ℝ) : ℂ) • unitDiagonal (𝔇.d i)) (ketL2 y)) = _
    rw [_root_.sum_apply, Complex.ofReal_add, Complex.ofReal_sum, add_smul, Finset.sum_smul]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((cellCoeff P 𝔇 n₀ T X i : ℝ) : ℂ) • (unitDiagonal (𝔇.d i) (ketL2 y)) = _
    rw [unitDiagonal_ketL2 (hp.abs_d_le i), smul_smul, Complex.ofReal_mul]
  have h2 : meanValue P n₀ T X + ∑ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i y =
      patternValue P T X a := by
    by_cases hcell : ∃ i, 𝔇.cell i ⊆ X
    · obtain ⟨i, hi⟩ := hcell
      exact hp.sum_cellCoeff_mul hX h0 hi ha
    · push Not at hcell
      have h3 := congrArg Complex.re (hp.patternValue_eq_of_no_cell hX hT hcell)
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [cellCoeff, ite_eq_right fun h ↦ hcell i h.2, zero_mul], add_zero, meanValue,
        ite_eq_left hX]
      change patternValue P T X false = patternValue P T X true at h3
      cases a <;> rw [h3] <;> ring
  rw [h1, h2, map_sub, map_smul, hcut, hp.apply_eq X hX _ hT a y hy' ha, patternValue, hreal,
    sub_self]
  rfl

/-! ### The symmetry -/

omit [Fintype 𝔼] [Fintype B] in
/-- The symmetry maps every pattern of a set to a pattern of the image. -/
theorem exists_map_pattern (hW : IsEnergySymmetry h I π σ W) (hTi : conjFamily π W T = T)
    (hTm : T X ∈ 𝒞 X) (hX : X.card < n₀) (h0 : 𝒞 X ≠ ⊥)
    (h0' : 𝒞 (X.map π.symm.toEmbedding) ≠ ⊥) (a : Bool) :
    ∃ a', T X (ketL2 (P X a')) (P X a') = T (X.map π.symm.toEmbedding)
        (ketL2 (P (X.map π.symm.toEmbedding) a)) (P (X.map π.symm.toEmbedding) a) ∧
      ∀ i, 𝔇.cell (ρ i) ⊆ X →
        𝔇.d (ρ i) (P X a') = 𝔇.d i (P (X.map π.symm.toEmbedding) a) := by
  classical
  set Y := X.map π.symm.toEmbedding with hY
  have hYc : Y.card < n₀ := by rwa [hY, Finset.card_map]
  obtain ⟨y, z, hz, hWy⟩ := hp.map_pattern Y a
  have hne : W (ketL2 (P Y a)) y ≠ 0 := by
    rw [hWy, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    exact norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have hyf : ∀ b, I b ⊆ X → h b y = 0 := fun b hb ↦ by
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [hW.energy b y _ hne]
    refine hp.energy_zero Y hYc h0' a b ?_
    rw [hY, map_symm_subset_iff, ← hW.support]
    exact hb
  obtain ⟨a', ha'⟩ := hp.eq_or_eq X hX h0 y hyf
  refine ⟨a', ?_, fun i hi ↦ ?_⟩
  · have h1 : W * T Y * star W = T X := congrFun hTi X
    rw [← hW.conj_apply_self hz hWy, h1]
    have h2 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ψ y) (hp.apply_eq X hX _ hTm a' y hyf ha')
    have h3 : energyLabel h I X y = 0 := funext fun b ↦ by
      rw [energyLabel]
      split_ifs with hb
      exacts [hyf b hb, rfl]
    simp only [patternCut, labelCut_apply, ite_eq_left h3, lp.coeFn_smul, Pi.smul_apply,
      ketL2_apply, smul_eq_mul, mul_one, ite_true] at h2
    exact h2.symm
  · rw [← hp.d_map i y _ hne]
    exact (hp.d_local (ρ i) y _ fun e he ↦ ha' e (hi he)).symm

omit [Fintype 𝔼] [Fintype B] in
/-- **The mean value and the coefficients are invariant.** -/
theorem coeff_map (hW : IsEnergySymmetry h I π σ W) (hTi : conjFamily π W T = T)
    (hTm : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    meanValue P n₀ T (X.map π.symm.toEmbedding) = meanValue P n₀ T X ∧
      ∀ i, cellCoeff P 𝔇 n₀ T X (ρ i) = cellCoeff P 𝔇 n₀ T (X.map π.symm.toEmbedding) i := by
  classical
  set Y := X.map π.symm.toEmbedding with hY
  have hYX : Y.card = X.card := Finset.card_map _
  have hcard := hp.card_cells X
  by_cases hX : X.card < n₀
  swap
  · refine ⟨?_, fun i ↦ ?_⟩
    · rw [meanValue, meanValue, hYX, ite_eq_right hX, ite_eq_right hX]
    · rw [cellCoeff, cellCoeff, hYX, ite_eq_right fun h ↦ hX h.1, ite_eq_right fun h ↦ hX h.1]
  have hYc : Y.card < n₀ := hYX ▸ hX
  have h1 : W * T Y * star W = T X := congrFun hTi X
  have hzero : 𝒞 X = ⊥ ∨ 𝒞 Y = ⊥ → T X = 0 ∧ T Y = 0 := by
    rintro (h0 | h0)
    · have h2 : T X = 0 := by have := hTm X; rwa [h0, Submodule.mem_bot] at this
      refine ⟨h2, ?_⟩
      have h3 : star W * (W * T Y * star W) * W = T Y := by
        rw [mul_assoc W, ← mul_assoc (star W), hW.star_mul_self, one_mul, mul_assoc,
          hW.star_mul_self, mul_one]
      rw [← h3, h1, h2, mul_zero, zero_mul]
    · have h2 : T Y = 0 := by have := hTm Y; rwa [h0, Submodule.mem_bot] at this
      exact ⟨by rw [← h1, h2, mul_zero, zero_mul], h2⟩
  by_cases hbot : 𝒞 X = ⊥ ∨ 𝒞 Y = ⊥
  · obtain ⟨h2, h3⟩ := hzero hbot
    simp [meanValue, cellCoeff, hp.patternValue_eq_zero h2, hp.patternValue_eq_zero h3]
  push Not at hbot
  obtain ⟨a, ha, had⟩ := hp.exists_map_pattern hW hTi (hTm X) hX hbot.1 hbot.2 false
  obtain ⟨a', ha', had'⟩ := hp.exists_map_pattern hW hTi (hTm X) hX hbot.1 hbot.2 true
  replace ha : patternValue P T X a = patternValue P T Y false := congrArg Complex.re ha
  replace ha' : patternValue P T X a' = patternValue P T Y true := congrArg Complex.re ha'
  have hcells : ∀ i, 𝔇.cell (ρ i) ⊆ X → a' = !a := fun i hi ↦ by
    have hi' := (hp.cell_subset_iff i X).1 hi
    by_contra h2
    have h3 : a' = a := by revert h2; cases a <;> cases a' <;> simp
    have h4 := had' i hi
    rw [h3, had i hi, hp.d_true Y hYc hbot.2 i hi'] at h4
    have h5 := hp.d_mul_self Y hYc hbot.2 i hi'
    have h6 : 𝔇.d i (P Y false) = 0 := by linarith
    rw [h6] at h5
    simp at h5
  constructor
  · rw [meanValue, meanValue, ite_eq_left hYc, ite_eq_left hX]
    by_cases hcell : ∃ i, 𝔇.cell i ⊆ X
    · obtain ⟨i, hi⟩ := hcell
      obtain ⟨i, rfl⟩ := ρ.surjective i
      have h2 := hcells i hi
      subst h2
      rw [← ha, ← ha']
      cases a <;> simp [add_comm]
    · push Not at hcell
      have h2 : patternValue P T X false = patternValue P T X true :=
        congrArg Complex.re (hp.patternValue_eq_of_no_cell hX (hTm X) hcell)
      have h3 : ∀ c, patternValue P T X c = patternValue P T X true := fun c ↦ by
        cases c
        exacts [h2, rfl]
      rw [← ha, ← ha', h3 a, h3 a', h3 false]
  · intro i
    rw [cellCoeff, cellCoeff]
    by_cases hi : 𝔇.cell (ρ i) ⊆ X
    · have hi' := (hp.cell_subset_iff i X).1 hi
      have h2 := hcells i hi
      subst h2
      rw [ite_eq_left ⟨hX, hi⟩, ite_eq_left ⟨hYc, hi'⟩, hcard, ← ha, ← ha', ← had i hi]
      cases a
      · rfl
      · rw [hp.d_true X hX hbot.1 _ hi]
        simp only [Bool.not_true]
        congr 1
        ring
    · rw [ite_eq_right fun h ↦ hi h.2,
        ite_eq_right fun h ↦ hi ((hp.cell_subset_iff i X).2 h.2)]

omit [Fintype 𝔼] [Fintype B] in
theorem conj_balancedTerm (hW : IsEnergySymmetry h I π σ W) (hTi : conjFamily π W T = T)
    (hTm : ∀ X, T X ∈ 𝒞 X) :
    conjFamily π W (balancedTerm P 𝔇 n₀ T) = balancedTerm P 𝔇 n₀ T := funext fun X ↦ by
  obtain ⟨h1, h2⟩ := hp.coeff_map hW hTi hTm X
  have h3 : W * T (X.map π.symm.toEmbedding) * star W = T X := congrFun hTi X
  change W * (T _ - (_ • 1 + ∑ i, _ • unitDiagonal _)) * star W = _
  rw [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    hW.mul_star_self, h1, h3, balancedTerm, Finset.mul_sum, Finset.sum_mul]
  congr 2
  refine Finset.sum_equiv ρ (fun _ ↦ by simp) fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, h2 i,
    hW.conj_unitDiagonal (hp.abs_d_le i) (hp.abs_d_le (ρ i)) (hp.d_map i)]

/-- **The difference of the two patterns moves to the stars.** -/
theorem exists_balance (hW : IsEnergySymmetry h I π σ W) (hTi : conjFamily π W T = T)
    (hTm : ∀ X, T X ∈ 𝒞 X) :
    ∃ γ : ℝ, (∀ x, ∑ X, ∑ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i x = γ * ∑ z, 𝔇.g z x) ∧
      ∀ θ, 0 ≤ θ → (∀ e, ∑ X with e ∈ X, ∑ i, |cellCoeff P 𝔇 n₀ T X i| ≤ θ) → |γ| ≤ θ := by
  classical
  let γ : 𝔸 → ℝ := fun i ↦ ∑ X, cellCoeff P 𝔇 n₀ T X i
  have h1 : ∀ i, γ (ρ i) = γ i := fun i ↦ by
    simp only [γ]
    rw [Finset.sum_congr rfl fun X _ ↦ (hp.coeff_map hW hTi hTm X).2 i]
    exact Finset.sum_bij (fun X _ ↦ X.map π.symm.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
      (fun X _ Y _ hXY ↦ Finset.map_injective _ hXY)
      (fun X _ ↦ ⟨X.map π.toEmbedding, Finset.mem_univ _, map_symm_perm π X⟩) fun _ _ ↦ rfl
  have h2 : ∀ i j, γ i = γ j := fun i j ↦ by
    obtain ⟨n, rfl⟩ := hp.transitive i j
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h1, ← ih]
  have h3 : ∀ x, ∑ X, ∑ i, cellCoeff P 𝔇 n₀ T X i * 𝔇.d i x = ∑ i, γ i * 𝔇.d i x := fun x ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  rcases isEmpty_or_nonempty 𝔸 with h0 | ⟨⟨i₀⟩⟩
  · refine ⟨0, fun x ↦ ?_, fun θ hθ _ ↦ by rwa [abs_zero]⟩
    rw [h3, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
  · refine ⟨γ i₀, fun x ↦ ?_, fun θ _ hθe ↦ ?_⟩
    · rw [h3, ← hp.sum_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [h2 i i₀]
    · obtain ⟨e, he⟩ := hp.cell_nonempty i₀
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hθe e))
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun X _ ↦ ?_
      split_ifs with heX
      · exact Finset.single_le_sum (f := fun i ↦ |cellCoeff P 𝔇 n₀ T X i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
      · rw [cellCoeff, ite_eq_right fun h ↦ heX (h.2 he), abs_zero]

/-! ### The splitting -/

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

/-- **The splitting for two patterns on every small set**, with the constant
`C_s = 3 + m e^{κ₀ s₀}`. -/
theorem hasSplitting (hW : IsEnergySymmetry h I π σ W) (h𝒞 : IsPatternSpace h I 𝒞 0) (hJ : 0 < J)
    (hn₀ : 0 < n₀) (κ₀ : ℝ) :
    HasSplitting h I J 𝒞 n₀ (3 + m * Real.exp (κ₀ * s₀)) κ₀ fun T ↦ conjFamily π W T = T := by
  classical
  intro T τ c θ hT hTs hTi hc hcκ hw
  have hτ0 := hT.nonneg
  obtain ⟨γ, hγ, hγb⟩ := hp.exists_balance hW hTi hT.mem
  have hθ : ∀ e : 𝔼, 0 ≤ θ := fun e ↦ (Finset.sum_nonneg fun X _ ↦
    mul_nonneg (Real.exp_pos _).le (hτ0 X)).trans (hw e)
  have hγθ : |γ| ≤ J * max θ 0 := hγb _ (mul_nonneg hJ.le (le_max_right _ _)) fun e ↦ by
    have h1 : ∑ X with e ∈ X, J * (Real.exp (c * X.card) * τ X) ≤ J * max θ 0 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hw e).trans (le_max_left _ _)) hJ.le
    refine (Finset.sum_le_sum fun X _ ↦ ?_).trans h1
    refine (hp.sum_abs_cellCoeff_le hJ.le (hτ0 X) (hT.mem X) (hT.column X)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hτ0 X) (Real.one_le_exp
      (by positivity))) hJ.le
  let G := balancedTerm P 𝔇 n₀ T
  let N := fun X ↦ excitedPart h I X (G X)
  have hGi : conjFamily π W G = G := hp.conj_balancedTerm hW hTi hT.mem
  have hNi : conjFamily π W N = N := funext fun X ↦ by
    change W * excitedPart h I _ (G _) * star W = _
    rw [← hW.excitedPart_conj]
    exact congrArg _ (congrFun hGi X)
  have hcr : ∀ X, creatorPart h I X (G X) = creatorPart h I X (T X) := fun X ↦ by
    change creatorPart h I X (T X - _) = _
    rw [creatorPart_sub, sub_eq_self]
    refine creatorPart_eq_zero ?_
    exact ((Commute.one_right _).smul_right _).add_right (Commute.sum_right _ _ _ fun i _ ↦
      (commute_labelCut_unitDiagonal (hp.abs_d_le i) X 0).smul_right _)
  have hparts : ∀ X, T X = ((meanValue P n₀ T X : ℝ) : ℂ) •
      (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) + ∑ i, ((cellCoeff P 𝔇 n₀ T X i : ℝ) : ℂ) •
        unitDiagonal (𝔇.d i) + (patternPart h I X (G X) + (creatorPart h I X (T X) +
          star (creatorPart h I X (T X))) + N X) := fun X ↦ by
    rw [← hcr, parts_add (hp.isSelfAdjoint_balancedTerm (hTs X))]
    exact (add_sub_cancel _ _).symm
  have hstars : ∑ X, ∑ i, ((cellCoeff P 𝔇 n₀ T X i : ℝ) : ℂ) • unitDiagonal (𝔇.d i) =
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
    · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ * (unitDiagonal (𝔇.d i) ψ x) = _
      rw [unitDiagonal_apply (hp.abs_d_le i), mul_assoc]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun z _ ↦ (unitDiagonal_apply (hp.abs_g_le z) ψ x).symm
  refine ⟨∑ X, meanValue P n₀ T X, ∑ X, patternPart h I X (G X), N + starTerm 𝔇 γ,
    fun X ↦ 3 * τ X + Finset.card {z | 𝔇.star z = X} * max θ 0, ?_, ?_, ?_, ⟨fun X ↦ ?_, fun X ↦ ?_,
      fun X ↦ ?_⟩, fun X ↦ ?_, fun X ↦ ?_, fun e ↦ ?_⟩
  · rw [Finset.sum_congr rfl fun X _ ↦ hparts X]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hstars]
    push_cast
    rw [Finset.sum_smul]
    abel
  · refine norm_sum_large_le hc hJ.le hn₀ hτ0 (fun X hX ↦
      hp.patternPart_balancedTerm hX (hT.mem X) (hTs X)) (fun X ↦ ?_) hw
    by_cases hX : X.card < n₀
    · rw [show patternPart h I X (G X) = 0 from
        hp.patternPart_balancedTerm hX (hT.mem X) (hTs X), norm_zero]
      exact mul_nonneg (hτ0 X) hJ.le
    · have h1 : G X = T X := by
        change T X - _ = _
        simp [meanValue, cellCoeff, hX]
      rw [h1]
      exact norm_patternPart_le hJ.le (hT.column X)
  · change conjFamily π W (N + starTerm 𝔇 γ) = _
    rw [IsEnergySymmetry.conjFamily_add, hNi, hp.conj_starTerm hW]
  · refine Submodule.add_mem _ (h𝒞.excitedPart_mem (hp.balancedTerm_mem (hT.mem X)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z hz ↦ ?_))
    rw [← (Finset.mem_filter.1 hz).2]
    exact hp.star_mem z
  · exact add_nonneg (mul_nonneg (by norm_num) (hτ0 X))
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  · exact (HasColumn.add (hasEnergyColumn_excitedPart hJ.le (mul_nonneg (by norm_num) (hτ0 X))
      (hp.hasEnergyColumn_balancedTerm hJ (hτ0 X) (hT.mem X) (hT.column X)))
      (hp.hasEnergyColumn_starTerm hJ hγθ X) fun _ ↦ zero_le_one).mono
        fun l ↦ le_of_eq (add_mul _ _ _).symm
  · exact (isSelfAdjoint_excitedPart (hp.isSelfAdjoint_balancedTerm (hTs X))).add
      (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_sum _ fun z _ ↦
        isSelfAdjoint_unitDiagonal (hp.abs_g_le z)))
  · change (excitedPart h I X _ + starTerm 𝔇 γ X) * _ = 0
    rw [add_mul, excitedPart_mul_patternCut, hp.starTerm_mul_patternCut, add_zero]
  · have h1 := ((hw.const_mul (r := 3) (by norm_num)).add
      (hp.hasWeight_starTerm hc hcκ (le_max_right θ 0))) e
    rw [max_eq_left (hθ e)] at h1 ⊢
    refine h1.trans (le_of_eq ?_)
    ring

end IsLocallyBalanced

end PatternGap

end LGT

end
