/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.Pin
import LGTLean.Net.SpectralFlow.SectorOrbit

/-!
# The projection onto a configuration of a region is pinning

Consider a finite system with sites `V` and a finite alphabet `X v` at each site. For a
configuration `a` of a region `D` let `basisPin a` be the diagonal projection onto the basis
vectors whose configuration on `D` is `a`, that is `|a⟩⟨a| ⊗ 1`. This file proves that it is a
pinning projection (`ManyBody.Crossing.IsPin`): for an operator `A` on a region `S`,

    P A P = Y P,

with an operator `Y` on `S \ D`. If the configurations `x`, `y` agree on `D`, then `Y x y` is the
matrix element of `A` between the configurations obtained from `x` and `y` by replacing their part
in `D` by `a`. If they do not agree on `D`, then `Y x y = 0`.

## Main definitions

* `ManyBody.Crossing.basisPin`.

## Main results

* `ManyBody.Crossing.basisPin_isPin`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.Crossing

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {D S T : Finset V}
  {P U A B : Matrix (Config X) (Config X) ℂ}

open SpectralFlow

/-- The diagonal projection onto the basis vectors whose configuration on the region `D` is `a`. -/
def basisPin (a : RegionConfig X D) : Matrix (Config X) (Config X) ℂ :=
  labelTest (fun (x : Config X) (i : D) ↦ x i) a

private def setBlock (a : RegionConfig X D) (x : Config X) : Config X :=
  fun i ↦ if h : i ∈ D then a ⟨i, h⟩ else x i

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem setBlock_eq {a : RegionConfig X D} {x : Config X}
    (h : (fun i : D ↦ x i) = a) : setBlock a x = x := by
  funext i
  simp [setBlock, ← h]

private def slice (a : RegionConfig X D) (A : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  Matrix.of fun x y ↦ if (fun i : D ↦ x i) = (fun i : D ↦ y i)
    then A (setBlock a x) (setBlock a y) else 0

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem setBlock_pair {a : RegionConfig X D} {x y : Config X}
    (h : ∀ i ∈ S \ D, x i = y i) : ∀ i ∈ S, setBlock a x i = setBlock a y i := by
  intro i hi
  by_cases hd : i ∈ D
  · simp [setBlock, hd]
  · simp [setBlock, hd, h i (mem_sdiff.2 ⟨hi, hd⟩)]

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
private theorem setBlock_outside {a : RegionConfig X D} {x y : Config X}
    (h : ∀ i ∉ S \ D, x i = y i) : ∀ i ∉ S, setBlock a x i = setBlock a y i := by
  intro i hi
  simp [setBlock, h i (fun h' ↦ hi (mem_sdiff.1 h').1)]

private theorem slice_mem (a : RegionConfig X D) (h : A ∈ supportedOperators X S) :
    slice a A ∈ supportedOperators X (S \ D) := by
  rw [mem_supportedOperators_iff] at h ⊢
  constructor
  · rintro x y ⟨i, hi, hne⟩
    rw [slice, of_apply]
    split
    · next he =>
      have hd : i ∉ D := fun hd ↦ hne (congrFun he ⟨i, hd⟩)
      exact h.1 _ _ ⟨i, fun hs ↦ hi (mem_sdiff.2 ⟨hs, hd⟩), by simpa [setBlock, hd]⟩
    · rfl
  · intro x y x' y' hx hy h1 h2
    have he {u v : Config X} (h : ∀ i ∉ S \ D, u i = v i) :
        (fun i : D ↦ u i) = (fun i : D ↦ v i) :=
      funext fun i ↦ h i (fun hi ↦ (mem_sdiff.1 hi).2 i.property)
    rw [slice, of_apply, of_apply, ite_eq_left (he h1), ite_eq_left (he h2)]
    exact h.2 _ _ _ _ (setBlock_pair hx) (setBlock_pair hy)
      (setBlock_outside h1) (setBlock_outside h2)

/-- The projection onto a configuration of `D` is a pinning projection for `D`. -/
theorem basisPin_isPin (a : RegionConfig X D) : IsPin X D (basisPin a) := by
  refine ⟨labelTest_projection _ _, ?_, fun S A h ↦ ⟨slice a A, slice_mem a h, ?_⟩⟩
  · refine diagonal_mem_supportedOperators fun x y h ↦ ?_
    have he : (fun i : D ↦ x i) = (fun i : D ↦ y i) := funext fun i ↦ h i i.property
    simp only [he]
  · ext x y
    rw [basisPin, labelTest, mul_diagonal, diagonal_mul, mul_diagonal, slice, of_apply]
    by_cases hy : (fun i : D ↦ y i) = a
    · by_cases hx : (fun i : D ↦ x i) = a
      · rw [setBlock_eq hx, setBlock_eq hy, hx, hy]
        simp
      · simp [hy, hx]
    · simp [hy]

end ManyBody.Crossing

end
