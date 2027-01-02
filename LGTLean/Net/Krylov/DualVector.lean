/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# The normalized left kernel vector of a band matrix

Let `M` be an `n × n` band matrix over a field with invertible outermost upper diagonal, and let `v`
be a vector. Suppose that `f` and `g` are linear functionals such that `f` vanishes on no nonzero
vector of `ker M`, `g ∘ M = 0` and `g v = 1`. Then `g` is the only left kernel vector of `M` with
`g v = 1`. In the application `v` spans the kernel of `M = μ - A`, and `g` is the dual eigenvector
of `A`.

To compute `g` by the recurrence for band matrices, `M` is transposed and both index orders are
reversed (`reflected`). This matrix has the same bandwidth, and the entries on its outermost upper
diagonal are those of `M`. The normalized kernel vector of `reflected M` for the functional
`x ↦ ∑ i, x (rev i) * v i` (`pairing`), read backwards, is `dualVector h M d v`. For this the field
carries a star operation with `∑ i, star (x i) * x i ≠ 0` for `x ≠ 0`, for instance `ℝ` or `ℂ`.

## Main results

* `ManyBody.Band.IsBand.reflected`: the reflected matrix is again a band matrix of the same width.
* `ManyBody.Band.IsBand.dual_eval`: `dualVector h M d v ⬝ᵥ y = g y` for all `y`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {K : Type*} [Field K] {n m w : ℕ} (M : Matrix (Fin n) (Fin n) K)
  (d : Fin n → Fin n → K) (v : Fin n → K)

/-- The transpose of `M` with both index orders reversed: `reflected M i j = M (rev j) (rev i)`. -/
def reflected := Mᵀ.submatrix Fin.revPerm Fin.revPerm

/-- The inverses of the outer entries of `reflected M`, given the inverses `d` of those of `M`. -/
def reversePivots (i j : Fin n) := d j.rev i.rev

/-- The reflected matrix acts on column vectors as `M` acts on row vectors, up to reversal. -/
theorem reflected_action (x : Fin n → K) :
    reflected M *ᵥ x = ((x ∘ Fin.rev) ᵥ* M) ∘ Fin.rev := by
  rw [reflected, Matrix.submatrix_mulVec_equiv, Matrix.mulVec_transpose]
  rfl

/-- The reflected matrix has the same bandwidth and invertible outer entries. -/
theorem IsBand.reflected {M : Matrix (Fin n) (Fin n) K} {d : Fin n → Fin n → K}
    (hM : IsBand w M d) : IsBand w (Band.reflected M) (reversePivots d) where
  right i j h := hM.right j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)
  left i j h := hM.left j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)
  pivot i j h := hM.pivot j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)

/-- The linear functional `x ↦ ∑ i, x (rev i) * v i`, the pairing with `v` after reversal. -/
def pairing : (Fin n → K) →ₗ[K] K where
  toFun x := (x ∘ Fin.rev) ⬝ᵥ v
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

theorem pairing_apply (x : Fin n → K) : pairing v x = (x ∘ Fin.rev) ⬝ᵥ v := rfl

/-- A linear functional on `K^n` is the pairing with the vector of its values on the unit
vectors. -/
theorem functional_row (g : (Fin n → K) →ₗ[K] K) (x : Fin n → K) :
    (fun i ↦ g (Pi.single i 1)) ⬝ᵥ x = g x := by
  have hx : ∑ i, Pi.single i (x i) = x := by
    funext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j x
  conv_rhs => rw [← hx, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : Pi.single i (x i) = (x i) • (Pi.single i (1 : K) : Fin n → K) := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [h, map_smul, smul_eq_mul, mul_comm]

variable {M v} {f g : (Fin n → K) →ₗ[K] K}
  (hf : ∀ x, M *ᵥ x = 0 → f x = 0 → x = 0)
  (hg : ∀ x, g (M *ᵥ x) = 0) (hv : g v = 1)

include hf hg hv in
/-- Suppose `f` vanishes on no nonzero vector of `ker M`, `g ∘ M = 0` and `g v = 1`. Then a vector
in the kernel of `reflected M` whose pairing with `v` is zero vanishes. -/
theorem dual_detect (x : Fin n → K) (hx : reflected M *ᵥ x = 0) (hp : pairing v x = 0) :
    x = 0 := by
  let T := M.mulVecLin + f.smulRight v
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    change M *ᵥ y + f y • v = 0 at hy
    have hy' := congrArg g hy
    rw [map_add, hg, map_smul, hv, smul_eq_mul, mul_one, zero_add, map_zero] at hy'
    rw [hy', zero_smul, add_zero] at hy
    exact hf y hy hy'
  rw [reflected_action] at hx
  have he : (x ∘ Fin.rev) ᵥ* M = 0 := by
    funext i
    simpa using congrFun hx i.rev
  have hz (y : Fin n → K) : (x ∘ Fin.rev) ⬝ᵥ y = 0 := by
    obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.mp hi y
    rw [pairing_apply] at hp
    simp only [T, LinearMap.add_apply, Matrix.mulVecLin_apply, LinearMap.smulRight_apply,
      dotProduct_add, dotProduct_mulVec, he, zero_dotProduct, dotProduct_smul, hp, smul_zero,
        zero_add]
  funext i
  simpa using hz (Pi.single i.rev 1)

variable (h : n = m + w) [StarRing K]

/-- The left kernel vector of `M` normalized by its pairing with `v`, in the original index order,
computed from the band recurrence for the reflected matrix. -/
def dualVector (M : Matrix (Fin n) (Fin n) K) (d : Fin n → Fin n → K) (v : Fin n → K) :=
  normalized h (reflected M) (reversePivots d) (pairing v) ∘ Fin.rev

variable [PartialOrder K] [StarOrderedRing K] [IsProperStar K] {d : Fin n → Fin n → K}

include hf hg hv in
/-- Under the hypotheses of `dual_detect`, for a band matrix `M`, the vector `dualVector h M d v`
represents the functional `g`. -/
theorem IsBand.dual_eval (hM : IsBand w M d) (y : Fin n → K) :
    dualVector h M d v ⬝ᵥ y = g y := by
  let z := fun i ↦ g (Pi.single i 1)
  have he : z ᵥ* M = 0 := by
    funext i
    rw [← dotProduct_single_one (z ᵥ* M) i, ← dotProduct_mulVec, functional_row, hg]
    rfl
  have hz : (z ∘ Fin.rev) ∘ Fin.rev = z := by ext; simp
  have hn := hM.reflected.normalize h (dual_detect hf hg hv) (v := z ∘ Fin.rev)
    (by rw [reflected_action, hz, he]; rfl)
  rw [pairing_apply, hz, functional_row, hv, one_smul] at hn
  rw [dualVector, hn, hz, functional_row]

end ManyBody.Band

end
