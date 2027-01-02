/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.TableSize

/-!
# The kernel of a band matrix from the kernel of a small matrix

Let `M` be an `n × n` matrix over a commutative ring, of bandwidth `w` and with units on its
outermost upper diagonal (`IsBand w M d`), and let `n = m + w`. The first `m` equations of
`M v = 0` determine `v` from its first `w` coordinates: if `z` are these coordinates, the others
are `table h M d *ᵥ z`, where `table` is computed by forward substitution. The resulting vector is
`extend h M d z`. The last `w` equations then read `shoot h M d *ᵥ z = 0`, with a `w × w` matrix.
Hence

  `M v = 0 ↔ ∃ z, shoot h M d *ᵥ z = 0 ∧ extend h M d z = v`,

and `z` is unique, being the vector `seed h v` of the first `w` coordinates of `v`.

## Main definitions

* `ManyBody.Band.seed`, `ManyBody.Band.extend`, `ManyBody.Band.extendLin`: restriction to the first
  `w` coordinates and the solution of the first `m` equations with given first `w` coordinates.

## Main results

* `ManyBody.Band.IsBand.action`: the first `m` coordinates of `M (extend z)` vanish and the last
  `w` are `shoot *ᵥ z`.
* `ManyBody.Band.IsBand.kernel_iff`: the description of the kernel.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {R : Type*} [CommRing R] {n m w : ℕ} (h : n = m + w)
  (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Fin n → R)

/-- The first `w` coordinates of a vector of length `n = m + w`. -/
def seed (v : Fin n → R) (j : Fin w) := v (columns h (.inr j))

/-- The vector with first `w` coordinates `z` and remaining coordinates `table h M d *ᵥ z`. If `M`
is a band matrix with units on the outermost upper diagonal, it solves the first `m` equations of
`M v = 0`. -/
def extend (z : Fin w → R) : Fin n → R :=
  Sum.elim (table h M d *ᵥ z) z ∘ (columns h).symm

theorem extend_left (z : Fin w → R) (i : Fin m) :
    extend h M d z (columns h (.inl i)) = (table h M d *ᵥ z) i := by simp [extend]

theorem extend_right (z : Fin w → R) (i : Fin w) :
    extend h M d z (columns h (.inr i)) = z i := by simp [extend]

theorem seed_extend (z : Fin w → R) : seed h (extend h M d z) = z :=
  funext (extend_right h M d z)

/-- The map `extend h M d` as a linear map. -/
def extendLin : (Fin w → R) →ₗ[R] Fin n → R where
  toFun := extend h M d
  map_add' x y := by
    ext i
    obtain ⟨i, rfl⟩ := (columns h).surjective i
    cases i <;> simp [extend_left, extend_right, mulVec_add]
  map_smul' c x := by
    ext i
    obtain ⟨i, rfl⟩ := (columns h).surjective i
    cases i <;> simp [extend_left, extend_right, mulVec_smul]

/-- The matrix with rotated columns acts on the rotated vector as `M` does on the vector, up to the
splitting of the rows. -/
theorem rotated_mulVec (v : Fin n → R) :
    rotated h M *ᵥ (v ∘ columns h) = (M *ᵥ v) ∘ rows h := by
  rw [rotated, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

variable {M d}

namespace IsBand

variable (hM : IsBand w M d)
include hM

/-- The table solves `B X = -A`, where `(B, A)` are the first `m` rows of the matrix with rotated
columns. -/
theorem table_eq :
    (rotated h M).toBlocks₁₁ * table h M d = -(rotated h M).toBlocks₁₂ :=
  (hM.lowerBand h).mul_forward _

/-- The vector `extend h M d z` satisfies the first `m` equations of `M v = 0`; the last `w`
coordinates of its image are `shoot h M d *ᵥ z`. -/
theorem action (z : Fin w → R) :
    (M *ᵥ extend h M d z) ∘ rows h = Sum.elim (0 : Fin m → R) (shoot h M d *ᵥ z) := by
  rw [← rotated_mulVec]
  have hi : extend h M d z ∘ columns h ∘ Sum.inl = table h M d *ᵥ z :=
    funext (extend_left h M d z)
  have hj : extend h M d z ∘ columns h ∘ Sum.inr = z := seed_extend h M d z
  conv_lhs => lhs; rw [← Matrix.fromBlocks_toBlocks (rotated h M)]
  rw [Matrix.fromBlocks_mulVec, Function.comp_assoc, Function.comp_assoc _ _ Sum.inr, hi, hj,
    mulVec_mulVec, hM.table_eq h, neg_mulVec, neg_add_cancel, shoot, add_mulVec, mulVec_mulVec]

/-- The vector `extend h M d z` lies in the kernel of `M` if and only if `z` lies in the kernel of
the `w × w` residual matrix. -/
theorem extend_zero_iff (z : Fin w → R) :
    M *ᵥ extend h M d z = 0 ↔ shoot h M d *ᵥ z = 0 := by
  constructor
  · intro hz
    have he := hM.action h z
    rw [hz] at he
    exact funext fun j ↦ (congrFun he (.inr j)).symm
  intro hz
  have he := hM.action h z
  rw [hz] at he
  ext i
  obtain ⟨i, rfl⟩ := (rows h).surjective i
  cases i <;> exact congrFun he _

/-- The leading `m × m` block of the matrix with rotated columns acts injectively. -/
theorem leading_injective : Function.Injective (rotated h M).toBlocks₁₁.mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, (hM.lowerBand h).det]
  apply IsUnit.of_mul_eq_one (∏ i, inversePivots h d i)
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ (hM.lowerBand h).pivot i

/-- A vector in the kernel of `M` is determined by its first `w` coordinates through `extend`. -/
theorem recover {v : Fin n → R} (hv : M *ᵥ v = 0) :
    extend h M d (seed h v) = v := by
  have he := rotated_mulVec h M v
  rw [hv] at he
  conv_lhs at he => lhs; rw [← Matrix.fromBlocks_toBlocks (rotated h M)]
  rw [Matrix.fromBlocks_mulVec] at he
  have hu : (rotated h M).toBlocks₁₁ *ᵥ (v ∘ columns h ∘ Sum.inl) +
      (rotated h M).toBlocks₁₂ *ᵥ seed h v = 0 := funext fun j ↦ congrFun he (.inl j)
  have hl : table h M d *ᵥ seed h v = v ∘ columns h ∘ Sum.inl := by
    apply hM.leading_injective h
    rw [mulVec_mulVec, hM.table_eq h, neg_mulVec]
    exact (eq_neg_of_add_eq_zero_left hu).symm
  ext i
  obtain ⟨i, rfl⟩ := (columns h).surjective i
  cases i with
  | inl i => rw [extend_left, hl]; rfl
  | inr i => exact extend_right _ _ _ _ _

/-- The kernel of `M` is the image under `extend` of the kernel of the `w × w` residual matrix. No
inverse is used other than the given inverses `d` of the outer entries. -/
theorem kernel_iff {v : Fin n → R} :
    M *ᵥ v = 0 ↔ ∃ z, shoot h M d *ᵥ z = 0 ∧ extend h M d z = v := by
  constructor
  · intro hv
    exact ⟨_, (hM.extend_zero_iff h _).mp (by rwa [hM.recover h hv]), hM.recover h hv⟩
  rintro ⟨z, hz, rfl⟩
  exact (hM.extend_zero_iff h z).mpr hz

end IsBand

end ManyBody.Band

end
