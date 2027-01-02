/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.QuadraticTaylor

/-!
# Isotropy of the quadratic term under discrete symmetries

Invariance under individual sign changes eliminates all mixed terms.
Permutations give one common value on coordinate vectors. The argument
works in any finite dimension and uses no continuous rotation symmetry.
This file belongs in QICLean.
-/

open Finset Filter

noncomputable section

namespace LGT

variable {D : ℕ}

/-- Change the sign of a single coordinate. -/
def reflectMomentum (i : Fin D) (x : Fin D → ℝ) : Fin D → ℝ :=
  Function.update x i (-x i)

/-- The action on Cartesian components. -/
def axisMomentum (σ : Equiv.Perm (Fin D)) (x : Fin D → ℝ) : Fin D → ℝ :=
  fun i ↦ x (σ.symm i)

/-- Invariance under generators of the signed permutation group. -/
structure IsHypercubic {X : Type*} (f : (Fin D → ℝ) → X) : Prop where
  reflect : ∀ i x, f (reflectMomentum i x) = f x
  permute : ∀ σ x, f (axisMomentum σ x) = f x

theorem continuous_reflectMomentum (i : Fin D) : Continuous (reflectMomentum i) := by
  refine continuous_pi fun j ↦ ?_
  by_cases h : j = i
  · simp only [h, reflectMomentum, Function.update_self]
    fun_prop
  · simp only [reflectMomentum, Function.update_of_ne h]
    fun_prop

theorem continuous_axisMomentum (σ : Equiv.Perm (Fin D)) : Continuous (axisMomentum σ) :=
  continuous_pi fun _ ↦ continuous_apply _

theorem IsHypercubic.signs {X : Type*} {f : (Fin D → ℝ) → X} (h : IsHypercubic f)
    (x : Fin D → ℝ) (s : Finset (Fin D)) :
    f (fun i ↦ if i ∈ s then -x i else x i) = f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [← ih, ← h.reflect i (fun j ↦ if j ∈ s then -x j else x j)]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [reflectMomentum, hj, hi]

theorem IsHypercubic.even {X : Type*} {f : (Fin D → ℝ) → X} (h : IsHypercubic f)
    (x : Fin D → ℝ) : f (-x) = f x := by
  simpa using! h.signs x univ

theorem IsHypercubic.single {X : Type*} {f : (Fin D → ℝ) → X} (h : IsHypercubic f)
    (i j : Fin D) (a : ℝ) : f (Pi.single i a) = f (Pi.single j a) := by
  rw [← h.permute (Equiv.swap i j) (Pi.single i a)]
  congr 1
  funext k
  simp only [axisMomentum, Pi.single_apply, Equiv.symm_apply_eq, Equiv.swap_apply_left]

variable {f : (Fin D → ℝ) → ℝ} {B : (Fin D → ℝ) [×2] → L[ℝ] ℝ}

theorem HasQuadraticExpansion.congr (h : HasQuadraticExpansion f B) {u v : Fin D → ℝ}
    (he : ∀ t : ℝ, f (t • u) = f (t • v)) : B (fun _ ↦ u) = B (fun _ ↦ v) :=
  tendsto_nhds_unique ((h.tendsto u).congr fun t ↦ by rw [he]) (h.tendsto v)

/-- The parallelogram law, even if the two inputs to the bilinear form
are not interchangeable. -/
theorem diagonal_parallelogram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [×2] → L[ℝ] ℝ) (x y : V) :
    A (fun _ ↦ x + y) + A (fun _ ↦ x - y) = 2 * (A (fun _ ↦ x) + A (fun _ ↦ y)) := by
  let C := continuousMultilinearCurryFin1 ℝ V ℝ
  have h (z : V) : A (fun _ ↦ z) = C (A.curryLeft z) z := by
    rw [continuousMultilinearCurryFin1_apply,
      ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [h, map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  ring

/-- **Exact isotropy** of the quadratic coefficient. -/
theorem HasQuadraticExpansion.isotropic (h : HasQuadraticExpansion f B) (hf : IsHypercubic f)
    (i₀ : Fin D) (x : Fin D → ℝ) :
    B (fun _ ↦ x) = B (fun _ ↦ Pi.single i₀ 1) * ∑ i, (x i) ^ 2 := by
  let b := B (fun _ ↦ Pi.single i₀ 1)
  have h1 (i : Fin D) : B (fun _ ↦ Pi.single i (x i)) = b * (x i) ^ 2 := by
    have hs (j : Fin D) (a : ℝ) : a • (Pi.single j 1 : Fin D → ℝ) = Pi.single j a := by
      funext k
      by_cases hk : k = j <;> simp [hk]
    rw [← hs i (x i), multilinear_smul_const, mul_comm]
    exact congrArg (· * (x i) ^ 2) (h.congr fun t ↦ by rw [hs, hs, hf.single i i₀])
  let y (s : Finset (Fin D)) := fun i ↦ if i ∈ s then x i else 0
  suffices ∀ s, B (fun _ ↦ y s) = b * ∑ i ∈ s, (x i) ^ 2 by simpa [y, b] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [y] using! multilinear_smul_const B 0 x
  | @insert i s hi ih =>
    have ha : y (insert i s) = y s + Pi.single i (x i) := by
      funext j
      by_cases hj : j = i <;> simp [hj, y, hi]
    have he : B (fun _ ↦ y s - Pi.single i (x i)) = B (fun _ ↦ y s + Pi.single i (x i)) := by
      refine h.congr fun t ↦ ?_
      refine Eq.trans ?_ (hf.reflect i _)
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj, y, hi, reflectMomentum]
    have hp := diagonal_parallelogram B (y s) (Pi.single i (x i))
    rw [he, ih, h1] at hp
    rw [ha, sum_insert hi]
    linarith

end LGT

end
