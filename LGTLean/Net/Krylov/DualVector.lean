/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.NormalizedKernel

/-!
# A second band solve for the dual vector

Use reflection after transposition to retain the original
pivot diagonal. A rank-one update gives uniqueness for the dual
normalization. The inner product, if any, plays no role in the
algorithm.

Move this to QICLean with the band solver once its interface settles.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.Band

variable {K : Type*} [Field K] {n m w : ℕ} (M : Matrix (Fin n) (Fin n) K)
  (d : Fin n → Fin n → K) (v : Fin n → K)

/-- Transpose, then reverse both indices. -/
def reflected := Mᵀ.submatrix Fin.revPerm Fin.revPerm

def reversePivots (i j : Fin n) := d j.rev i.rev

theorem reflected_action (x : Fin n → K) :
    reflected M *ᵥ x = ((x ∘ Fin.rev) ᵥ* M) ∘ Fin.rev := by
  rw [reflected, Matrix.submatrix_mulVec_equiv, Matrix.mulVec_transpose]
  rfl

theorem IsBand.reflected {M : Matrix (Fin n) (Fin n) K} {d : Fin n → Fin n → K}
    (hM : IsBand w M d) : IsBand w (Band.reflected M) (reversePivots d) where
  right i j h := hM.right j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)
  left i j h := hM.left j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)
  pivot i j h := hM.pivot j.rev i.rev (by rw [Fin.val_rev, Fin.val_rev]; omega)

/-- Normalization for the reflected problem. -/
def pairing : (Fin n → K) →ₗ[K] K where
  toFun x := (x ∘ Fin.rev) ⬝ᵥ v
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

theorem pairing_apply (x : Fin n → K) : pairing v x = (x ∘ Fin.rev) ⬝ᵥ v := rfl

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

/-- Left eigenvector, in the original index order. -/
def dualVector (M : Matrix (Fin n) (Fin n) K) (d : Fin n → Fin n → K) (v : Fin n → K) :=
  normalized h (reflected M) (reversePivots d) (pairing v) ∘ Fin.rev

variable [PartialOrder K] [StarOrderedRing K] [IsProperStar K] {d : Fin n → Fin n → K}

include hf hg hv in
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
