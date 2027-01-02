/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.StaticQuarks

/-!
# The colour tensor of a pair of charges as a matrix

At the vertices `x ≠ y` of a lattice there are a static charge with the colour space `ℂ^n` and its
conjugate, and at all other vertices the trivial one-dimensional space. The tensor product of these
spaces over all vertices is identified with the `n × n` matrices:
`pairTensor x y A = ∑_{ij} A_ij e_i ⊗ e_j`, with `e_i` at `x` and `e_j` at `y`, and its inverse
`pairMatrix` reads the coefficients in the product basis. The endpoint convention is
arXiv:1503.02312v2, lines 1087–1093.

## Main definitions

* `LGT.StaticColour.pairIndex`: the basis label at a vertex for given colours `i` and `j`.
* `LGT.YangMills.pairTensor`, `LGT.YangMills.pairMatrix`: the two maps.

## Main results

* `LGT.YangMills.pairTensor_pairMatrix`, `LGT.YangMills.pairMatrix_pairTensor`: they are inverse to
  each other for `x ≠ y`.
-/

open Matrix ManyBody LGT.StaticColour LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {V n : Type*} [DecidableEq V] {x y : V}

/-- The basis label of the colour space at a vertex: `i` at the charge, `j` at the conjugate charge,
and the only label of the trivial space at a vertex without charge. -/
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

/-- For `x ≠ y` the pairs of colours `(i, j)` correspond one to one to the labels of the product
basis over all vertices. -/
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

/-- The product basis vector with the colours `i` and `j` is the tensor product of `e_i` at `x`,
`e_j` at `y` and `1` at the other vertices. -/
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

/-- The tensor `∑_{ij} A_ij e_i ⊗ e_j` of the two charges with the coefficient matrix `A`. -/
def pairTensor (x y : V) (A : Matrix n n ℂ) : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) :=
  ∑ i, ∑ j, A i j • pairVec x y (Pi.single i 1) (Pi.single j 1)

/-- The matrix of the coefficients of a tensor of the two charges in the product basis. -/
def pairMatrix (v : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ))) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ (Basis.piTensorProduct (pairBasis n x y)).repr v
    (fun z ↦ pairIndex i j (pairColour x y z))

/-- A tensor of the two charges is determined by its coefficient matrix, for `x ≠ y`. -/
theorem pairTensor_pairMatrix (hxy : x ≠ y) (v : (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ))) :
    pairTensor x y (pairMatrix v) = v := by
  let _ := Fintype.ofFinite V
  let e := Equiv.ofBijective _ (bijective_pairIndex (n := n) hxy)
  let b := (Basis.piTensorProduct (pairBasis n x y))
  have h := b.sum_repr v
  rw [← Equiv.sum_comp e (fun t ↦ b.repr v t • b t), Fintype.sum_prod_type] at h
  simp only [pairTensor, pairMatrix, Matrix.of_apply, ← pairBasis_pairIndex]
  exact h

/-- For `x ≠ y` the coefficient matrix of `∑_{ij} A_ij e_i ⊗ e_j` is `A`. -/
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
