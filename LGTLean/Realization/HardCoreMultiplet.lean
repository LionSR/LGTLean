/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter
import LGTLean.Net.SiteContraction

/-!
# Hard-core bosons in a representation of the gauge group

A vertex is empty or carries one boson with one of the `n` colours of a matrix representation `D` of
a group. The states are the functions on `Option n`, `none` for the empty vertex. The operators
`ψ†_a` turn the empty vertex into the state with a boson of colour `a` and vanish on the occupied
states. The gauge group fixes the empty vertex and acts by `D` on the bosons. This is a matter
structure for every representation (`LGT.HardCoreMultiplet.matter`). For the trivial abelian case of
one colour see `LGTLean/Realization/HardCoreBoson.lean`.

If `D` is unitary, the gauge transformations of the matter are unitary
(`LGT.HardCoreMultiplet.isAdjoint_charge`). For every `D` the operators `ψ_a` and `ψ†_a` are
contractions (`LGT.HardCoreMultiplet.hasDefect_ψ`, `LGT.HardCoreMultiplet.hasDefect_ψdag`). The
number of bosons is gauge invariant (`LGT.HardCoreMultiplet.commute_charge_number`).
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace HardCoreMultiplet

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The basis of the states of a vertex. -/
def basis : Module.Basis (Option n) ℂ (Option n →₀ ℂ) := Finsupp.basisSingleOne

variable (n) in
/-- The operator of a matrix. -/
def ofMatrix : Matrix (Option n) (Option n) ℂ ≃ₐ[ℂ] Module.End ℂ (Option n →₀ ℂ) :=
  Matrix.toLinAlgEquiv (basis n)

theorem repr_ofMatrix (A : Matrix (Option n) (Option n) ℂ) (i j : Option n) :
    (basis n).repr (ofMatrix n A (basis n j)) i = A i j := by
  rw [ofMatrix, Matrix.toLinAlgEquiv_self, map_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem isAdjoint_ofMatrix (A : Matrix (Option n) (Option n) ℂ) :
    IsAdjoint (basis n) (ofMatrix n A) (ofMatrix n Aᴴ) :=
  isAdjoint_iff.2 fun i j ↦ by simp [repr_ofMatrix]

/-- The matrix of a gauge transformation: `1` on the empty vertex and `D g` on the bosons. -/
def chargeMatrix (D : G →* Matrix n n ℂ) : G →* Matrix (Option n) (Option n) ℂ where
  toFun g := Matrix.of fun i j ↦ i.elim (j.elim 1 fun _ ↦ 0) fun a ↦ j.elim 0 fun c ↦ D g a c
  map_one' := by
    ext (_ | a) (_ | c) <;> simp [Matrix.one_apply]
  map_mul' g h := by
    ext (_ | a) (_ | c) <;> simp [Matrix.mul_apply, Fintype.sum_option]

/-- **Hard-core bosons with the colours of the representation `D`.** -/
def matter (D : G →* Matrix n n ℂ) : Matter D (Module.End ℂ (Option n →₀ ℂ)) where
  charge := ((ofMatrix n : _ →* _).comp (chargeMatrix D)).toHomUnits
  ψ a := ofMatrix n (Matrix.single none (some a) 1)
  ψdag a := ofMatrix n (Matrix.single (some a) none 1)
  charge_ψdag g := by
    funext a
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change ofMatrix n (chargeMatrix D g) * ofMatrix n _ =
      (∑ c, ofMatrix n _ * algebraMap ℂ _ (D g c a)) * ofMatrix n (chargeMatrix D g)
    simp only [← Algebra.commutes, ← Algebra.smul_def, ← map_smul, ← map_sum, ← map_mul]
    congr 1
    ext (_ | i) (_ | j) <;>
      simp [Matrix.mul_apply, chargeMatrix, Matrix.single_apply, Fintype.sum_option,
        Matrix.sum_apply]
  charge_ψ g := by
    funext a
    refine conjAlgEquiv_eq_of_mul_eq ?_
    change ofMatrix n (chargeMatrix D g) * ofMatrix n _ =
      (∑ c, algebraMap ℂ _ (D g⁻¹ a c) * ofMatrix n _) * ofMatrix n (chargeMatrix D g)
    simp only [← Algebra.smul_def, ← map_smul, ← map_sum, ← map_mul]
    congr 1
    have h1 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    ext (_ | i) (_ | j)
    · simp [Matrix.mul_apply, chargeMatrix, Matrix.single_apply, Fintype.sum_option,
        Matrix.sum_apply]
    · have h2 := congrFun (congrFun h1 a) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h2
      simp [Matrix.mul_apply, chargeMatrix, Matrix.single_apply, Fintype.sum_option,
        Matrix.sum_apply, h2]
    · simp [Matrix.mul_apply, chargeMatrix, Matrix.sum_apply]
    · simp [Matrix.mul_apply, chargeMatrix, Matrix.single_apply, Fintype.sum_option,
        Matrix.sum_apply]

/-- The empty vertex is gauge invariant. -/
theorem charge_vacuum (D : G →* Matrix n n ℂ) (g : G) :
    ((matter D).charge g).val (basis n none) = basis n none := by
  change ofMatrix n (chargeMatrix D g) (basis n none) = _
  rw [ofMatrix, Matrix.toLinAlgEquiv_self, Fintype.sum_option]
  simp [chargeMatrix]

/-- For a unitary representation the gauge transformations of the matter are unitary. -/
theorem isAdjoint_charge {D : G →* Matrix n n ℂ} (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (g : G) :
    IsAdjoint (basis n) ((matter D).charge g).val ((matter D).charge g⁻¹).val := by
  have h1 : (D g)ᴴ = D g⁻¹ := by
    have h2 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc (D g)ᴴ = (D g)ᴴ * (D g * D g⁻¹) := by rw [h2, mul_one]
      _ = D g⁻¹ := by
        rw [← mul_assoc, ← Matrix.star_eq_conjTranspose, mem_unitaryGroup_iff'.1 (hU g), one_mul]
  have h3 : chargeMatrix D g⁻¹ = (chargeMatrix D g)ᴴ := by
    ext (_ | i) (_ | j)
    · simp [chargeMatrix]
    · simp [chargeMatrix]
    · simp [chargeMatrix]
    · simp [chargeMatrix, ← h1]
  change IsAdjoint (basis n) (ofMatrix n (chargeMatrix D g)) (ofMatrix n (chargeMatrix D g⁻¹))
  rw [h3]
  exact isAdjoint_ofMatrix _

/-- A matrix unit is a contraction: the defect is the projection onto the other columns. -/
theorem hasDefect_single (i j : Option n) :
    HasDefect (basis n) (ofMatrix n (Matrix.single i j 1)) (ofMatrix n (Matrix.single j i 1)) := by
  have hP : (Matrix.diagonal fun k ↦ if k = j then (0 : ℂ) else 1)ᴴ =
      Matrix.diagonal fun k ↦ if k = j then (0 : ℂ) else 1 := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp [apply_ite (starRingEnd ℂ)]
  have h1 := isAdjoint_ofMatrix (Matrix.single i j (1 : ℂ))
  rw [Matrix.conjTranspose_single, star_one] at h1
  refine ⟨h1, 1, fun _ ↦ ofMatrix n (Matrix.diagonal fun k ↦ if k = j then 0 else 1),
    fun _ ↦ ofMatrix n (Matrix.diagonal fun k ↦ if k = j then 0 else 1), fun _ ↦ ?_, ?_⟩
  · have h2 := isAdjoint_ofMatrix (Matrix.diagonal fun k ↦ if k = j then (0 : ℂ) else 1)
    rwa [hP] at h2
  · rw [Fin.sum_univ_one, ← map_mul, ← map_mul, ← map_add, ← map_one (ofMatrix n)]
    congr 1
    rw [Matrix.single_mul_single_same, Matrix.diagonal_mul_diagonal, mul_one]
    ext k l
    simp only [Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      by_cases hk : k = j
      · simp [hk]
      · simp [hk, Ne.symm hk]
    · have : ¬(j = k ∧ j = l) := fun h ↦ hkl (h.1.symm.trans h.2)
      simp [hkl, this]

theorem hasDefect_ψ (D : G →* Matrix n n ℂ) (a : n) :
    HasDefect (basis n) ((matter D).ψ a) ((matter D).ψdag a) := hasDefect_single _ _

theorem hasDefect_ψdag (D : G →* Matrix n n ℂ) (a : n) :
    HasDefect (basis n) ((matter D).ψdag a) ((matter D).ψ a) := hasDefect_single _ _

/-- **A mass for the bosons is gauge invariant.** -/
theorem commute_charge_number (D : G →* Matrix n n ℂ) (r : ℂ) (g : G) :
    Commute ((matter D).charge g).val
      (diagonalEnd (basis n) fun i ↦ if i = none then 0 else r) := by
  have h1 : diagonalEnd (basis n) (fun i ↦ if i = none then 0 else r) =
      ofMatrix n (Matrix.diagonal fun i ↦ if i = none then 0 else r) := by
    refine (basis n).ext fun j ↦ (basis n).ext_elem fun i ↦ ?_
    rw [repr_ofMatrix, diagonalEnd_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : j = i <;> simp [h, eq_comm]
  change Commute (ofMatrix n (chargeMatrix D g)) _
  rw [h1]
  refine Commute.map ?_ (ofMatrix n)
  ext (_ | i) (_ | j) <;> simp [chargeMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

end HardCoreMultiplet

end LGT

end
