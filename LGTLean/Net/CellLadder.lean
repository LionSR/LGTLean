/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinFlipSum
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The spin ladder of the functions that vanish on constant cells

Let `A` be a finite set of spins 1/2 and let a family of cells, subsets of `A`, be given. The
*cell scars* with eigenvalue `z` are the functions of the spin configurations that are eigenvectors
of `X = Σ_a σˣ_a` and vanish on every configuration that is constant on some cell
(`ManyBody.cellScars`). No structure of the family of cells is assumed.

The operator `L = (Z + E - F) / 2`, where `Z = Σ_a σᶻ_a` and `E`, `F` raise and lower one spin,
lowers the eigenvalue of `X` by two. It maps cell scars to cell scars
(`ManyBody.ladderDown_mem_cellScars`), because at a configuration that is constant on a cell one of
`E ψ` and `F ψ` vanishes term by term, and then the other one does by the eigenvalue equation. Since
`X`, `L` and the opposite operator form an `sl₂` triple, `L` is injective on the cell scars with a
positive eigenvalue. Hence the dimensions of the spaces of cell scars increase towards the
eigenvalue zero, `dim (z = m + 2) ≤ dim (z = m)` for `m ≥ 0`
(`ManyBody.finrank_cellScars_add_two_le`), and are symmetric (`ManyBody.finrank_cellScars_neg`). In
particular, every cell scar with an even eigenvalue implies one with the eigenvalue zero
(`ManyBody.cellScars_ne_bot_of_le`).

A cell scar with the largest eigenvalue `m` has an amplitude on a configuration with `(|A| - m) / 2`
spins up. A lower bound for the number of spins up is therefore an upper bound for the eigenvalue
(`ManyBody.cellScars_eq_bot`).

The file mentions no gauge theory and is to be moved to QICLean.

## Main definitions

* `ManyBody.cellScars`, `ManyBody.ladderDown`, `ManyBody.ladderUp`.

## Main results

* `ManyBody.finrank_cellScars_add_two_le`, `ManyBody.finrank_cellScars_neg`,
  `ManyBody.cellScars_eq_bot`.
-/

open Finset

noncomputable section

namespace ManyBody

variable {A : Type*} [DecidableEq A] [Fintype A]

/-! ### Raising and lowering one spin -/

/-- The operator that raises one spin, `E = Σ_a σ⁺_a`. -/
def raiseSum : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := ∑ a ∈ σ, ψ (σ.erase a)
  map_add' ψ φ := by
    funext σ
    simp [sum_add_distrib]
  map_smul' z ψ := by
    funext σ
    simp [mul_sum]

/-- The operator that lowers one spin, `F = Σ_a σ⁻_a`. -/
def lowerSum : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := ∑ a ∈ σᶜ, ψ (insert a σ)
  map_add' ψ φ := by
    funext σ
    simp [sum_add_distrib]
  map_smul' z ψ := by
    funext σ
    simp [mul_sum]

/-- The number of spins up minus the number of spins down, `Z = Σ_a σᶻ_a`. -/
def spinSum : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := ((#σ : ℂ) - #σᶜ) * ψ σ
  map_add' ψ φ := by
    funext σ
    simp [mul_add]
  map_smul' z ψ := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [Fintype A] in
theorem raiseSum_apply (ψ : Finset A → ℂ) (σ : Finset A) :
    raiseSum ψ σ = ∑ a ∈ σ, ψ (σ.erase a) :=
  rfl

theorem lowerSum_apply (ψ : Finset A → ℂ) (σ : Finset A) :
    lowerSum ψ σ = ∑ a ∈ σᶜ, ψ (insert a σ) :=
  rfl

theorem spinSum_apply (ψ : Finset A → ℂ) (σ : Finset A) :
    spinSum ψ σ = ((#σ : ℂ) - #σᶜ) * ψ σ :=
  rfl

theorem flipSum_eq_add (ψ : Finset A → ℂ) : flipSum ψ = raiseSum ψ + lowerSum ψ :=
  funext fun σ ↦ flipSum_apply_eq ψ σ

/-- `[E, F] = Z`. -/
theorem raiseSum_lowerSum_sub (ψ : Finset A → ℂ) :
    raiseSum (lowerSum ψ) - lowerSum (raiseSum ψ) = spinSum ψ :=
  funext fun σ ↦ sum_erase_sum_insert_sub ψ σ

private theorem card_compl_sub (σ : Finset A) : (#σᶜ : ℂ) = Fintype.card A - #σ := by
  have h := card_compl_add_card σ
  rw [← h]
  push_cast
  ring

/-- `[Z, E] = 2 E`. -/
theorem spinSum_raiseSum (ψ : Finset A → ℂ) :
    spinSum (raiseSum ψ) - raiseSum (spinSum ψ) = (2 : ℂ) • raiseSum ψ := by
  funext σ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spinSum_apply, raiseSum_apply, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a ha ↦ ?_
  have h := card_erase_add_one ha
  rw [card_compl_sub, card_compl_sub, ← h]
  push_cast
  ring

/-- `[Z, F] = -2 F`. -/
theorem spinSum_lowerSum (ψ : Finset A → ℂ) :
    spinSum (lowerSum ψ) - lowerSum (spinSum ψ) = (-2 : ℂ) • lowerSum ψ := by
  funext σ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spinSum_apply, lowerSum_apply, mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a ha ↦ ?_
  have h := card_insert_of_notMem (mem_compl.mp ha)
  rw [card_compl_sub, card_compl_sub, h]
  push_cast
  ring

/-! ### The ladder of the sum of the spin flips -/

/-- **The operator that lowers the eigenvalue of `X`**, `L = (Z + E - F) / 2`. -/
def ladderDown : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) :=
  (2 : ℂ)⁻¹ • (spinSum + raiseSum - lowerSum)

/-- **The operator that raises the eigenvalue of `X`**, `R = (Z - E + F) / 2`. -/
def ladderUp : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) :=
  (2 : ℂ)⁻¹ • (spinSum - raiseSum + lowerSum)

theorem ladderDown_apply (ψ : Finset A → ℂ) :
    ladderDown ψ = (2 : ℂ)⁻¹ • (spinSum ψ + raiseSum ψ - lowerSum ψ) :=
  rfl

theorem ladderUp_apply (ψ : Finset A → ℂ) :
    ladderUp ψ = (2 : ℂ)⁻¹ • (spinSum ψ - raiseSum ψ + lowerSum ψ) :=
  rfl

/-- `[X, L] = -2 L`. -/
theorem flipSum_ladderDown (ψ : Finset A → ℂ) :
    flipSum (ladderDown ψ) = ladderDown (flipSum ψ) - (2 : ℂ) • ladderDown ψ := by
  have h1 := raiseSum_lowerSum_sub ψ
  have h2 := spinSum_raiseSum ψ
  have h3 := spinSum_lowerSum ψ
  simp only [flipSum_eq_add, ladderDown_apply, map_add, map_sub, map_smul]
  funext σ
  replace h1 := congrFun h1 σ
  replace h2 := congrFun h2 σ
  replace h3 := congrFun h3 σ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linear_combination -h1 - (2 : ℂ)⁻¹ * h2 - (2 : ℂ)⁻¹ * h3

/-- `[X, R] = 2 R`. -/
theorem flipSum_ladderUp (ψ : Finset A → ℂ) :
    flipSum (ladderUp ψ) = ladderUp (flipSum ψ) + (2 : ℂ) • ladderUp ψ := by
  have h1 := raiseSum_lowerSum_sub ψ
  have h2 := spinSum_raiseSum ψ
  have h3 := spinSum_lowerSum ψ
  simp only [flipSum_eq_add, ladderUp_apply, map_add, map_sub, map_smul]
  funext σ
  replace h1 := congrFun h1 σ
  replace h2 := congrFun h2 σ
  replace h3 := congrFun h3 σ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  linear_combination h1 - (2 : ℂ)⁻¹ * h2 - (2 : ℂ)⁻¹ * h3

/-- `[R, L] = X`. -/
theorem ladderUp_ladderDown_sub (ψ : Finset A → ℂ) :
    ladderUp (ladderDown ψ) - ladderDown (ladderUp ψ) = flipSum ψ := by
  have h2 := spinSum_raiseSum ψ
  have h3 := spinSum_lowerSum ψ
  simp only [flipSum_eq_add, ladderUp_apply, ladderDown_apply, map_add, map_sub, map_smul]
  funext σ
  replace h2 := congrFun h2 σ
  replace h3 := congrFun h3 σ
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h3 ⊢
  linear_combination (2 : ℂ)⁻¹ * h2 - (2 : ℂ)⁻¹ * h3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The operators `X`, `R`, `L` form an `sl₂` triple.** -/
theorem isSl2Triple_flipSum [Nonempty A] :
    IsSl2Triple (L := Module.End ℂ (Finset A → ℂ)) flipSum ladderUp ladderDown where
  h_ne_zero h := by
    -- `X` does not annihilate the constant function
    have h1 := congrFun (LinearMap.congr_fun h fun _ ↦ 1) ∅
    simp [flipSum_apply] at h1
  lie_e_f := LinearMap.ext fun ψ ↦ by
    rw [Ring.lie_def]
    exact ladderUp_ladderDown_sub ψ
  lie_h_e_nsmul := LinearMap.ext fun ψ ↦ by
    rw [Ring.lie_def]
    change flipSum (ladderUp ψ) - ladderUp (flipSum ψ) = (2 • ladderUp) ψ
    rw [flipSum_ladderUp, add_sub_cancel_left, two_smul, two_smul, LinearMap.add_apply]
  lie_h_f_nsmul := LinearMap.ext fun ψ ↦ by
    rw [Ring.lie_def]
    change flipSum (ladderDown ψ) - ladderDown (flipSum ψ) = -(2 • ladderDown) ψ
    rw [flipSum_ladderDown, sub_sub_cancel_left, two_smul, two_smul, LinearMap.add_apply]

/-! ### Cell scars -/

variable {ι : Type*} (cell : ι → Finset A)

/-- **The cell scars**: the eigenvectors of the sum of the spin flips that vanish on every
configuration constant on a cell. -/
def cellScars (z : ℂ) : Submodule ℂ (Finset A → ℂ) where
  carrier := {ψ | flipSum ψ = z • ψ ∧ VanishesOnConstant cell ψ}
  zero_mem' := ⟨by simp, fun _ _ _ ↦ rfl⟩
  add_mem' h h' := ⟨by rw [map_add, h.1, h'.1, smul_add], fun b σ hσ ↦ by
    rw [Pi.add_apply, h.2 b σ hσ, h'.2 b σ hσ, add_zero]⟩
  smul_mem' a ψ h := ⟨by rw [map_smul, h.1, smul_comm], fun b σ hσ ↦ by
    rw [Pi.smul_apply, h.2 b σ hσ, smul_zero]⟩

variable {cell}

theorem mem_cellScars {z : ℂ} {ψ : Finset A → ℂ} :
    ψ ∈ cellScars cell z ↔ flipSum ψ = z • ψ ∧ VanishesOnConstant cell ψ :=
  Iff.rfl

/-- **Raising or lowering one spin of a cell scar** gives zero on the configurations constant on a
cell. -/
theorem raiseSum_lowerSum_eq_zero {z : ℂ} {ψ : Finset A → ℂ} (h : ψ ∈ cellScars cell z) {b : ι}
    {σ : Finset A} (hσ : Disjoint (cell b) σ ∨ cell b ⊆ σ) :
    raiseSum ψ σ = 0 ∧ lowerSum ψ σ = 0 := by
  have h1 : raiseSum ψ σ + lowerSum ψ σ = 0 := by
    rw [← Pi.add_apply, ← flipSum_eq_add, h.1, Pi.smul_apply, h.2 b σ hσ, smul_zero]
  rcases hσ with hσ | hσ
  · have h2 : raiseSum ψ σ = 0 := sum_eq_zero fun a _ ↦
      h.2 b _ (.inl (hσ.mono_right (erase_subset _ _)))
    exact ⟨h2, by rwa [h2, zero_add] at h1⟩
  · have h2 : lowerSum ψ σ = 0 := sum_eq_zero fun a _ ↦
      h.2 b _ (.inr (hσ.trans (subset_insert _ _)))
    exact ⟨by rwa [h2, add_zero] at h1, h2⟩

/-- **The ladder operator maps cell scars to cell scars** and lowers the eigenvalue by two. -/
theorem ladderDown_mem_cellScars {z : ℂ} {ψ : Finset A → ℂ} (h : ψ ∈ cellScars cell z) :
    ladderDown ψ ∈ cellScars cell (z - 2) := by
  refine ⟨by rw [flipSum_ladderDown, h.1, map_smul, sub_smul], fun b σ hσ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := raiseSum_lowerSum_eq_zero h hσ
  simp [ladderDown_apply, spinSum_apply, h1, h2, h.2 b σ hσ]

/-- The opposite operator raises the eigenvalue by two. -/
theorem ladderUp_mem_cellScars {z : ℂ} {ψ : Finset A → ℂ} (h : ψ ∈ cellScars cell z) :
    ladderUp ψ ∈ cellScars cell (z + 2) := by
  refine ⟨by rw [flipSum_ladderUp, h.1, map_smul, add_smul], fun b σ hσ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := raiseSum_lowerSum_eq_zero h hσ
  simp [ladderUp_apply, spinSum_apply, h1, h2, h.2 b σ hσ]

/-- **The ladder operator is injective for positive eigenvalues.** -/
theorem eq_zero_of_ladderDown_eq_zero {m : ℕ} (hm : 0 < m) {ψ : Finset A → ℂ}
    (h : flipSum ψ = (m : ℂ) • ψ) (h0 : ladderDown ψ = 0) : ψ = 0 := by
  by_contra hne
  rcases isEmpty_or_nonempty A with hA | hA
  · have h1 : flipSum ψ = 0 := by
      funext σ
      simp [flipSum_apply]
    rw [h1, eq_comm, smul_eq_zero] at h
    exact h.elim (fun h ↦ by simp at h; omega) hne
  have h1 : (isSl2Triple_flipSum (A := A)).symm.HasPrimitiveVectorWith ψ (-(m : ℂ)) :=
    { ne_zero := hne
      lie_h := by
        change -flipSum ψ = _
        rw [h, neg_smul]
      lie_e := h0 }
  obtain ⟨n, hn⟩ := h1.exists_nat
  have h2 : ((m + n : ℕ) : ℂ) = 0 := by
    push_cast
    rw [← hn]
    ring
  have := Nat.cast_eq_zero.mp h2
  omega

/-- **The spaces of cell scars increase towards the eigenvalue zero.** -/
theorem finrank_cellScars_add_two_le (cell : ι → Finset A) (m : ℕ) :
    Module.finrank ℂ (cellScars cell ((m + 2 : ℕ) : ℂ)) ≤
      Module.finrank ℂ (cellScars cell (m : ℂ)) := by
  have h1 : ((m + 2 : ℕ) : ℂ) - 2 = m := by
    push_cast
    ring
  refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.restrict ladderDown
    (p := cellScars cell ((m + 2 : ℕ) : ℂ)) (q := cellScars cell (m : ℂ))
      fun ψ h ↦ h1 ▸ ladderDown_mem_cellScars h) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ h
  exact Subtype.ext (eq_zero_of_ladderDown_eq_zero (Nat.succ_pos _) ψ.property.1
    (congrArg Subtype.val h))

/-- The sign `(-1)^{|σ|}`. -/
private def signFlip (ψ : Finset A → ℂ) (σ : Finset A) : ℂ :=
  (-1) ^ #σ * ψ σ

omit [DecidableEq A] [Fintype A] in
private theorem signFlip_signFlip (ψ : Finset A → ℂ) : signFlip (signFlip ψ) = ψ := by
  funext σ
  rw [signFlip, signFlip, ← mul_assoc, ← mul_pow]
  simp

private theorem signFlip_mem {z : ℂ} {ψ : Finset A → ℂ} (h : ψ ∈ cellScars cell z) :
    signFlip ψ ∈ cellScars cell (-z) := by
  refine ⟨funext fun σ ↦ ?_, fun b σ hσ ↦ by rw [signFlip, h.2 b σ hσ, mul_zero]⟩
  have h1 := congrFun h.1 σ
  rw [flipSum_apply] at h1 ⊢
  have h2 (a : A) : signFlip ψ (symmDiff σ {a}) = -((-1) ^ #σ * ψ (symmDiff σ {a})) := by
    rw [signFlip]
    by_cases ha : a ∈ σ
    · rw [symmDiff_singleton_of_mem ha, ← card_erase_add_one ha, pow_succ]
      ring
    · rw [symmDiff_singleton_of_notMem ha, card_insert_of_notMem ha, pow_succ]
      ring
  rw [sum_congr rfl fun a _ ↦ h2 a, sum_neg_distrib, ← mul_sum, h1]
  simp only [Pi.smul_apply, smul_eq_mul, signFlip]
  ring

/-- **The spaces of cell scars with opposite eigenvalues** are isomorphic: `ψ ↦ (-1)^{|σ|} ψ(σ)`. -/
def cellScarsNeg (cell : ι → Finset A) (z : ℂ) : cellScars cell z ≃ₗ[ℂ] cellScars cell (-z) where
  toFun ψ := ⟨signFlip ψ.val, signFlip_mem ψ.property⟩
  map_add' ψ φ := Subtype.ext (funext fun σ ↦ mul_add _ _ _)
  map_smul' c ψ := Subtype.ext (funext fun σ ↦ mul_left_comm _ _ _)
  invFun ψ := ⟨signFlip ψ.val, by simpa using signFlip_mem ψ.property⟩
  left_inv ψ := Subtype.ext (signFlip_signFlip _)
  right_inv ψ := Subtype.ext (signFlip_signFlip _)

theorem finrank_cellScars_neg (cell : ι → Finset A) (z : ℂ) :
    Module.finrank ℂ (cellScars cell (-z)) = Module.finrank ℂ (cellScars cell z) :=
  (cellScarsNeg cell z).finrank_eq.symm

/-- **The dimension of the space of cell scars decreases with the distance from the eigenvalue
zero** in steps of two. -/
theorem finrank_cellScars_add_two_mul_le (cell : ι → Finset A) (m k : ℕ) :
    Module.finrank ℂ (cellScars cell ((m + 2 * k : ℕ) : ℂ)) ≤
      Module.finrank ℂ (cellScars cell (m : ℂ)) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (finrank_cellScars_add_two_le cell (m + 2 * k)).trans ih

/-- **A cell scar with an eigenvalue `m` implies one with every eigenvalue** `m - 2k`,
`0 ≤ k ≤ m`. In particular an even eigenvalue implies zero modes. -/
theorem cellScars_ne_bot_of_le {m : ℕ} (h : cellScars cell (m : ℂ) ≠ ⊥) {k : ℕ} (hk : k ≤ m) :
    cellScars cell ((m : ℂ) - 2 * k) ≠ ⊥ := by
  have key (j : ℕ) (hj : 2 * j ≤ m) : cellScars cell ((m - 2 * j : ℕ) : ℂ) ≠ ⊥ := by
    have h1 := finrank_cellScars_add_two_mul_le cell (m - 2 * j) j
    rw [Nat.sub_add_cancel hj] at h1
    exact Submodule.one_le_finrank_iff.mp ((Submodule.one_le_finrank_iff.mpr h).trans h1)
  rcases le_total (2 * k) m with hkm | hkm
  · have h1 := key k hkm
    push_cast [Nat.cast_sub hkm] at h1
    exact h1
  · have h1 := key (m - k) (by omega)
    rw [← Submodule.one_le_finrank_iff, ← finrank_cellScars_neg, Submodule.one_le_finrank_iff] at h1
    convert h1 using 2
    rw [Nat.cast_sub (by omega : 2 * (m - k) ≤ m)]
    push_cast [Nat.cast_sub hk]
    ring

/-! ### Bounds for the eigenvalue -/

/-- **The support of a highest vector**: a nonzero eigenvector with the eigenvalue `m` that the
operator `R` annihilates has an amplitude on a configuration with `d` spins up, `2 d + m = |A|`. -/
theorem exists_card_of_ladderUp_eq_zero {m : ℂ} {ψ : Finset A → ℂ} (h : flipSum ψ = m • ψ)
    (h0 : ladderUp ψ = 0) (hne : ψ ≠ 0) :
    ∃ σ, ψ σ ≠ 0 ∧ 2 * (#σ : ℂ) + m = Fintype.card A := by
  obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.mp hne
  -- a configuration of the support with the smallest number of spins up
  obtain ⟨σ, hσ, hmin⟩ := exists_min_image (univ.filter fun σ ↦ ψ σ ≠ 0) card
    ⟨σ₀, mem_filter.mpr ⟨mem_univ _, hσ₀⟩⟩
  have hσ := (mem_filter.mp hσ).2
  refine ⟨σ, hσ, ?_⟩
  have h1 : raiseSum ψ σ = 0 := sum_eq_zero fun a ha ↦ by
    by_contra hc
    have := hmin _ (mem_filter.mpr ⟨mem_univ _, hc⟩)
    have := card_erase_lt_of_mem ha
    omega
  have h2 := congrFun h σ
  have h3 := congrFun h0 σ
  rw [flipSum_eq_add] at h2
  simp only [ladderUp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1,
    spinSum_apply, Pi.zero_apply, card_compl_sub] at h2 h3
  have h4 : (2 * (#σ : ℂ) + m - Fintype.card A) * ψ σ = 0 := by linear_combination 2 * h3 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hσ)

/-- **An upper bound for the eigenvalue of a cell scar.** If every configuration on which a cell
scar with a nonnegative integer eigenvalue does not vanish has at least `n` spins up, then there are
no cell scars with an eigenvalue `m > |A| - 2n`. -/
theorem cellScars_eq_bot {n : ℕ} (h : ∀ (m : ℕ), ∀ ψ ∈ cellScars cell (m : ℂ), ∀ σ, ψ σ ≠ 0 →
    n ≤ #σ) {m : ℕ} (hm : Fintype.card A < m + 2 * n) : cellScars cell (m : ℂ) = ⊥ := by
  -- downward induction, beginning at an eigenvalue larger than the number of spins
  have key (j : ℕ) : ∀ m : ℕ, Fintype.card A < m + 2 * n → Fintype.card A < m + 2 * j →
      cellScars cell (m : ℂ) = ⊥ := by
    induction j with
    | zero =>
      intro m _ hm
      refine (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_
      by_contra hne
      obtain ⟨k, -, hk⟩ := exists_eq_of_flipSum_eq hψ.1 hne
      have h1 : ((m + 2 * k : ℕ) : ℂ) = (Fintype.card A : ℕ) := by
        push_cast
        linear_combination hk
      have := Nat.cast_injective h1
      omega
    | succ j ih =>
      intro m hmn hm
      refine (Submodule.eq_bot_iff _).mpr fun ψ hψ ↦ ?_
      by_contra hne
      have h1 := ladderUp_mem_cellScars hψ
      have h2 := ih (m + 2) (by omega) (by omega)
      push_cast at h2
      rw [h2, Submodule.mem_bot] at h1
      obtain ⟨σ, hσ, h3⟩ := exists_card_of_ladderUp_eq_zero hψ.1 h1 hne
      have h4 : ((2 * #σ + m : ℕ) : ℂ) = (Fintype.card A : ℕ) := by exact_mod_cast h3
      have := Nat.cast_injective h4
      have := h m ψ hψ σ hσ
      omega
  exact key (Fintype.card A + 1) m hm (by omega)

end ManyBody

end
