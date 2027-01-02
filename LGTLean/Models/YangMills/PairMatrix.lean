/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.StaticQuarks

/-!
# Colour coordinates of a pair of charges

The matter tensor of a charge and its conjugate is a matrix.
The entries in this matrix are the coefficients in the product
basis, including the trivial factors at every other vertex.
The endpoint convention is arXiv:1503.02312v2, lines 1087–1093.
-/

open Matrix ManyBody LGT.StaticColour LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {V n : Type*} [DecidableEq V] {x y : V}

/-- Select a colour at each of the two ends of the string. -/
def _root_.LGT.StaticColour.pairIndex (i j : n) : ∀ c : StaticColour, c.Index n
  | .none => PUnit.unit
  | .quark => i
  | .antiquark => j

private theorem eq_pairIndex_quark (z : ∀ v, (pairColour x y v).Index n) :
    ∃ i : n, ∀ j : n, pairIndex i j (pairColour x y x) = z x := by
  generalize z x = k
  have he := pairColour_left x y
  generalize pairColour x y x = c at he k ⊢
  subst c
  exact ⟨k, fun _ ↦ rfl⟩

private theorem eq_pairIndex_antiquark (hxy : x ≠ y)
    (z : ∀ v, (pairColour x y v).Index n) :
    ∃ j : n, ∀ i : n, pairIndex i j (pairColour x y y) = z y := by
  generalize z y = k
  have he := pairColour_right hxy
  generalize pairColour x y y = c at he k ⊢
  subst c
  exact ⟨k, fun _ ↦ rfl⟩

/-- All assignments of basis indices are obtained in this way. -/
theorem bijective_pairIndex (hxy : x ≠ y) :
    Function.Bijective (fun p : n × n ↦ fun v ↦ pairIndex p.1 p.2 (pairColour x y v)) := by
  constructor
  · intro p q hp
    have h₁ := congrFun hp x
    have h₂ := congrFun hp y
    dsimp only at h₁ h₂
    rw [pairColour_left] at h₁
    rw [pairColour_right hxy] at h₂
    exact Prod.ext h₁ h₂
  intro z
  obtain ⟨i, hi⟩ := eq_pairIndex_quark z
  obtain ⟨j, hj⟩ := eq_pairIndex_antiquark hxy z
  refine ⟨(i, j), funext fun v ↦ ?_⟩
  by_cases hx : v = x
  · subst v
    exact hi j
  by_cases hy : v = y
  · subst v
    exact hj i
  exact (show Subsingleton ((pairColour x y v).Index n) from by
    rw [pairColour_of_ne hx hy]
    exact inferInstanceAs (Subsingleton PUnit)).elim _ _

variable [Fintype n] [DecidableEq n] [Finite V]

theorem pairBasis_pairIndex (x y : V) (i j : n) :
    (Basis.piTensorProduct (pairBasis n x y)) (fun v ↦ pairIndex i j (pairColour x y v)) =
      pairVec x y (Pi.single i 1) (Pi.single j 1) := by
  rw [Basis.piTensorProduct_apply, pairVec]
  congr 1
  funext v
  rw [pairBasis, Pi.basisFun_apply]
  generalize pairColour x y v = c
  cases c
  · funext t
    cases t
    change (Pi.single PUnit.unit 1 : PUnit → ℂ) PUnit.unit = 1
    simp
  · rfl
  · rfl

/-- Pack a colour matrix into the full matter tensor product. -/
def pairTensor (x y : V) (A : Matrix n n ℂ) : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) :=
  ∑ i, ∑ j, A i j • pairVec x y (Pi.single i 1) (Pi.single j 1)

/-- Recover its matrix using the two colour indices. -/
def pairMatrix (v : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ))) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (Basis.piTensorProduct (pairBasis n x y)).repr v
    (fun z ↦ pairIndex i j (pairColour x y z))

theorem pairTensor_pairMatrix (hxy : x ≠ y) (v : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ))) :
    pairTensor x y (pairMatrix v) = v := by
  let _ := Fintype.ofFinite V
  let e := Equiv.ofBijective _ (bijective_pairIndex (n := n) hxy)
  let b := (Basis.piTensorProduct (pairBasis n x y))
  have h := b.sum_repr v
  rw [← Equiv.sum_comp e (fun t ↦ b.repr v t • b t), Fintype.sum_prod_type] at h
  simp only [pairTensor, pairMatrix, Matrix.of_apply, ← pairBasis_pairIndex]
  exact h

theorem pairMatrix_pairTensor (hxy : x ≠ y) (A : Matrix n n ℂ) :
    pairMatrix (pairTensor x y A) = A := by
  classical
  let e := Equiv.ofBijective _ (bijective_pairIndex (n := n) hxy)
  let b := (Basis.piTensorProduct (pairBasis n x y))
  have h (i j : n) : b (e (i, j)) = pairVec x y (Pi.single i 1) (Pi.single j 1) :=
    pairBasis_pairIndex _ _ _ _
  ext i j
  change b.repr (pairTensor x y A) (e (i, j)) = _
  simp [pairTensor, ← h, Finsupp.single_apply, ite_and]

theorem pairTensor_injective (hxy : x ≠ y) : Function.Injective (pairTensor (n := n) x y) :=
  Function.LeftInverse.injective (pairMatrix_pairTensor hxy)

end LGT.YangMills
