/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Subgroups
import LGTLean.Net.IntegerGaussian.Pinning

/-!
# Gaussian sums over pinned height fields with a displacement on every link

Let `B` be a real matrix with rows indexed by a finite set `κ`, columns by a finite set `ι`, and
linearly independent columns. In the applications a row is a link and `B k` is the vector of
weighted height differences. For a real vector `r` on `κ` the weight of `k ∈ ℤ^ι` is

`rowWeight B r k = exp (-π |B k - r|²)`.

The vector `r` is prescribed link by link and need not be of the form `B x`. For subgroups `M ≤ N`
of `ℤ^ι` we prove

`∑_{k ∈ M} rowWeight B r k / ∑_{k ∈ M} rowWeight B 0 k ≤ ∑_{k ∈ N} rowWeight B r k / ∑_{k ∈ N}
rowWeight B 0 k`.

In particular this applies to the group `pinGroup D` of fields that vanish on a set `D`, which
decreases when `D` grows. The component of `r` orthogonal to the columns of `B` contributes a
constant factor at most one, and the remaining sums are Gaussian sums with precision `BᵀB` and a
real displacement, to which `ManyBody.IntegerGaussian.subgroupRatio_mono` applies.

The comparison is that of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 954–971. The
statements mention no gauge field; they are kept here while the choice between pinned subgroups
and eliminating the pinned coordinates is unsettled. If `B` is a discrete gradient that vanishes
on constants, a reference height must be removed before these statements apply.

## Main definitions

* `ManyBody.IntegerGaussian.pinGroup`: the fields that vanish on `D`.
* `ManyBody.IntegerGaussian.rowWeight`: the weight displayed above.

## Main results

* `ManyBody.IntegerGaussian.rowWeight_ratio_mono`,
  `ManyBody.IntegerGaussian.pinned_rowWeight_ratio_le`: the comparison.
* `ManyBody.IntegerGaussian.pinnedWeight_correlation`: pinning on `D` and on `E` are positively
  correlated.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι κ : Type*}

/-- The subgroup of `ℤ^ι` of the height fields that vanish on `D`. -/
def pinGroup (D : Finset ι) : AddSubgroup (ι → ℤ) where
  carrier := {x | Pinned D x}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  neg_mem' := by
    intro x hx i hi
    rw [Pi.neg_apply, hx i hi, neg_zero]

theorem pinGroup_antitone : Antitone (pinGroup (ι := ι)) := by
  intro D E h x hx i hi
  exact hx i (h hi)

@[simp] theorem pinGroup_empty : pinGroup (∅ : Finset ι) = ⊤ := by
  ext x
  exact iff_of_true (fun i hi ↦ (Finset.notMem_empty i hi).elim) (AddSubgroup.mem_top x)

/-- Vanishing on `D ∪ E` means vanishing on `D` and on `E`. -/
theorem pinGroup_union (D E : Finset ι) [DecidableEq ι] :
    pinGroup (D ∪ E) = pinGroup D ⊓ pinGroup E := by
  ext x
  change (∀ i ∈ D ∪ E, x i = 0) ↔ (∀ i ∈ D, x i = 0) ∧ (∀ i ∈ E, x i = 0)
  simp [or_imp, forall_and]

variable [Fintype ι] {A : Matrix ι ι ℝ}

/-- The centred Gaussian sum over `pinGroup D` is the sum of the weights restricted to the fields
that vanish on `D`. -/
theorem subgroupMass_pinGroup [DecidableEq ι] (A : Matrix ι ι ℝ) (D : Finset ι) :
    subgroupMass (pinGroup D) A 0 = ∑' k, pinnedWeight D A k := by
  unfold subgroupMass
  rw [offset_zero]
  refine (_root_.tsum_subtype (pinGroup D : Set (ι → ℤ)) (wt A)).trans ?_
  exact tsum_congr fun k ↦ by
    by_cases h : k ∈ pinGroup D
    · rw [Set.indicator_of_mem h, pinnedWeight, ite_eq_left (show ∀ i ∈ D, k i = 0 from h)]
    · rw [Set.indicator_of_notMem h, pinnedWeight, ite_eq_right (show ¬ ∀ i ∈ D, k i = 0 from h)]

/-- Under the centred integer Gaussian of any positive definite precision, the events that the
field vanishes on `D` and that it vanishes on `E` are positively correlated. This case of
arXiv:1502.04796v3, lines 980–1002, needs no sign assumption on the off-diagonal entries of the
precision. -/
theorem pinnedWeight_correlation [DecidableEq ι] (hA : A.PosDef) (D E : Finset ι) :
    ((∑' k, pinnedWeight D A k) / mass A) * ((∑' k, pinnedWeight E A k) / mass A) ≤
      (∑' k, pinnedWeight (D ∪ E) A k) / mass A := by
  have h := subgroupMass_correlation (pinGroup D) (pinGroup E) hA le_top le_top
  rw [← pinGroup_union, subgroupMass_pinGroup, subgroupMass_pinGroup, subgroupMass_pinGroup,
    subgroupMass_top, offset_zero] at h
  exact h

variable [Fintype κ] {B : Matrix κ ι ℝ}

/-- The weight `exp (-π |B k - r|²)` with a separate real displacement `r` for each row of `B`. In
the notation of arXiv:1502.04796v3, lines 954–971, the group of lattice points is the image under
`B` of the allowed configurations. -/
def rowWeight (B : Matrix κ ι ℝ) (r : κ → ℝ) (k : ι → ℤ) : ℝ :=
  let v := B *ᵥ embed k - r
  Real.exp (-π * (v ⬝ᵥ v))

/-- If the columns of `B` are linearly independent, `BᵀB` is positive definite. -/
theorem gram_posDef_of_injective (hB : Function.Injective B.mulVec) :
    (Bᵀ * B).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self B hB

/-- If `x` solves the normal equation `BᵀB x = Bᵀ r`, then `rowWeight B r k` is
`exp (-π |B x - r|²)` times the Gaussian weight of `k` with precision `BᵀB` and displacement `x`. -/
theorem rowWeight_eq (B : Matrix κ ι ℝ) {r : κ → ℝ} {x : ι → ℝ}
    (hx : (Bᵀ * B) *ᵥ x = Bᵀ *ᵥ r) (k : ι → ℤ) :
    rowWeight B r k = Real.exp (-π * ((B *ᵥ x - r) ⬝ᵥ (B *ᵥ x - r))) *
      offset (Bᵀ * B) x k := by
  let v := B *ᵥ x - r
  let y := embed k - x
  have hv : Bᵀ *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sub, mulVec_mulVec, hx, sub_self]
  have hxy : B *ᵥ embed k - r = v + B *ᵥ y := by
    unfold v y
    rw [mulVec_sub]
    abel
  have hz : (B *ᵥ y) ⬝ᵥ v = 0 := by
    rw [← vecMul_transpose B y, ← dotProduct_mulVec, hv, dotProduct_zero]
  have hg : (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (Bᵀ * B) *ᵥ y := by
    rw [← mulVec_mulVec, dotProduct_mulVec y Bᵀ, vecMul_transpose]
  change Real.exp (-π * ((B *ᵥ embed k - r) ⬝ᵥ (B *ᵥ embed k - r))) =
    Real.exp (-π * (v ⬝ᵥ v)) * Real.exp (-π * (y ⬝ᵥ (Bᵀ * B) *ᵥ y))
  rw [hxy, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm v (B *ᵥ y), hz, hg, zero_add, add_zero, mul_add, Real.exp_add]

/-- If the columns of `B` are linearly independent, `rowWeight B r` is a positive multiple of a
Gaussian weight with precision `BᵀB` and a real displacement. -/
theorem exists_rowWeight_eq (hB : Function.Injective B.mulVec) (r : κ → ℝ) :
    ∃ (x : ι → ℝ) (c : ℝ), 0 < c ∧
      ∀ k, rowWeight B r k = c * offset (Bᵀ * B) x k := by
  classical
  have h := (gram_posDef_of_injective hB).det_pos.ne'
  let x := (Bᵀ * B)⁻¹ *ᵥ Bᵀ *ᵥ r
  have hx : (Bᵀ * B) *ᵥ x = Bᵀ *ᵥ r := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
  exact ⟨x, _, Real.exp_pos _, rowWeight_eq B hx⟩

theorem summable_rowWeight (hB : Function.Injective B.mulVec) (r : κ → ℝ) :
    Summable (rowWeight B r) := by
  obtain ⟨x, c, _, he⟩ := exists_rowWeight_eq hB r
  rw [funext he]
  exact (summable_offset (gram_posDef_of_injective hB) x).mul_left c

theorem sum_rowWeight_pos (M : AddSubgroup (ι → ℤ)) (hB : Function.Injective B.mulVec)
    (r : κ → ℝ) : 0 < ∑' k : M, rowWeight B r k :=
  ((summable_rowWeight hB r).subtype (· ∈ M)).tsum_pos
    (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Let the columns of `B` be linearly independent and `M ≤ N`. The quotient of the sums of
`rowWeight B r` and `rowWeight B 0` over `M` is at most the same quotient over `N`, for every `r`.
This is the comparison in arXiv:1502.04796v3, lines 954–971, for the images of `M` and `N` under
`B`. -/
theorem rowWeight_ratio_mono {M N : AddSubgroup (ι → ℤ)}
    (hB : Function.Injective B.mulVec) (h : M ≤ N) (r : κ → ℝ) :
    (∑' k : M, rowWeight B r k) / (∑' k : M, rowWeight B 0 k) ≤
      (∑' k : N, rowWeight B r k) / (∑' k : N, rowWeight B 0 k) := by
  obtain ⟨x, c, hc, he⟩ := exists_rowWeight_eq hB r
  have h0 (k : ι → ℤ) : rowWeight B 0 k = offset (Bᵀ * B) 0 k := by
    simpa only [mulVec_zero, sub_zero, dotProduct_zero, mul_zero, Real.exp_zero, one_mul]
      using rowWeight_eq B (r := 0) (x := 0) (by rw [mulVec_zero, mulVec_zero]) k
  simp_rw [he, h0, tsum_mul_left, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (subgroupRatio_mono (gram_posDef_of_injective hB) h x) hc.le

/-- For `D ⊆ E`, the quotient of the sums of `rowWeight B r` and `rowWeight B 0` over the fields
that vanish on `E` is at most the same quotient over the fields that vanish on `D`. See
arXiv:1502.04796v3, lines 954–971. -/
theorem pinned_rowWeight_ratio_le (hB : Function.Injective B.mulVec)
    {D E : Finset ι} (h : D ⊆ E) (r : κ → ℝ) :
    (∑' k : pinGroup E, rowWeight B r k) / (∑' k : pinGroup E, rowWeight B 0 k) ≤
      (∑' k : pinGroup D, rowWeight B r k) / (∑' k : pinGroup D, rowWeight B 0 k) :=
  rowWeight_ratio_mono hB (pinGroup_antitone h) r

end ManyBody.IntegerGaussian
