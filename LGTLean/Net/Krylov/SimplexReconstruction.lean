/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.Krylov.Simplex

/-!
# Reconstructing polynomials from small labels

For a total degree budget the lattice simplex is exactly large enough. The
formula is a sum of normalized cardinal polynomials, with no linear solve.
This argument can move to QICLean together with the simplex nodes once the
reconstruction interface has settled.
-/

open MvPolynomial Finset
noncomputable section

namespace ManyBody.Simplex

variable {ι K : Type*} [Fintype ι] [Field K] {d : ℕ}

/-- Reconstruct from data on the simplex translated by `b`. -/
def interpolate (b : ι → K) (f : Node ι d → K) : MvPolynomial ι K :=
  ∑ a, C (f a / eval (point b a) (cardinalPoly b a)) * cardinalPoly b a

theorem totalDegree_interpolate (b : ι → K) (f : Node ι d → K) :
    (interpolate b f).totalDegree ≤ d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ ↦
    (totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact totalDegree_cardinalPoly b a

theorem eval_interpolate [CharZero K] (b : ι → K) (f : Node ι d → K) (a : Node ι d) :
    eval (point b a) (interpolate b f) = f a := by
  rw [interpolate, map_sum, Finset.sum_eq_single a]
  · rw [map_mul, eval_C, div_mul_cancel₀ _ (eval_cardinalPoly_ne_zero b a)]
  · intro c _ hne
    rw [map_mul, eval_cardinalPoly_of_ne b hne.symm, mul_zero]
  · simp

/-- Evaluations on the shifted simplex. -/
def sample (b : ι → K) (d : ℕ) :
    (restrictTotalDegree ι K d) →ₗ[K] (Node ι d → K) where
  toFun P a := eval (point b a) P.val
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r P := by
    ext a
    change eval (point b a) (r • P.val) = r * eval (point b a) P.val
    rw [smul_eq_C_mul, map_mul, eval_C]

omit [Fintype ι] in
theorem sample_bijective [Finite ι] [CharZero K] (b : ι → K) (d : ℕ) :
    Function.Bijective (sample b d) := by
  let _ := Fintype.ofFinite ι
  have he : Module.finrank K (restrictTotalDegree ι K d) =
      Module.finrank K (Node ι d → K) := by
    rw [Module.finrank_eq_card_basis (nodeBasis ι K d), Module.finrank_pi]
  have hs : Function.Surjective (sample b d) := fun f ↦
    ⟨⟨interpolate b f, (mem_restrictTotalDegree _ _ _).mpr (totalDegree_interpolate b f)⟩,
      funext (eval_interpolate b f)⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

/-- **Finite reconstruction at total degree `d`.** This identity holds as
polynomials, hence also outside the sampled simplex. -/
theorem interpolate_eq [CharZero K] (b : ι → K) {P : MvPolynomial ι K}
    (hp : P.totalDegree ≤ d) :
    interpolate b (fun a : Node ι d ↦ eval (point b a) P) = P := by
  let f (a : Node ι d) := eval (point b a) P
  have he : (⟨interpolate b f, (mem_restrictTotalDegree _ _ _).mpr (totalDegree_interpolate b f)⟩ :
      restrictTotalDegree ι K d) = ⟨P, (mem_restrictTotalDegree _ _ _).mpr hp⟩ :=
    (sample_bijective b d).1 (funext (eval_interpolate b f))
  exact congrArg Subtype.val he

end ManyBody.Simplex

end
