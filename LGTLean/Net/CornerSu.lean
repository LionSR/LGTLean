/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PauliLie
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Lie algebra `su` of the range of a projection

`ManyBody.suLie κ` is the real Lie algebra of the traceless skew-Hermitian matrices, and
`ManyBody.cornerSu P` the Lie algebra of the traceless skew-Hermitian matrices `X` with
`P X = X = X P`. For an orthogonal projection `P` of rank `card κ` the two are isomorphic
(`ManyBody.nonempty_cornerSu_equiv`). The dimension of `su (2 ^ k)` is `4 ^ k - 1`
(`ManyBody.finrank_suLie`).

The file mentions no gauge theory and is to be moved to QICLean.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix

noncomputable section

namespace ManyBody

variable {ν κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]

variable (κ) in
/-- **The Lie algebra `su`**: the traceless skew-Hermitian matrices. -/
def suLie : LieSubalgebra ℝ (Matrix κ κ ℂ) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Matrix.conjTranspose_add, h1, h3, neg_add], by rw [Matrix.trace_add, h2, h4,
      add_zero]⟩
  smul_mem' := by
    rintro r X ⟨h1, h2⟩
    exact ⟨by rw [Matrix.conjTranspose_smul, h1, smul_neg]; simp, by
      rw [Matrix.trace_smul, h2, smul_zero]⟩
  lie_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [LieRing.of_associative_ring_bracket, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, h1, h3, neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [LieRing.of_associative_ring_bracket, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem mem_suLie_iff (X : Matrix κ κ ℂ) : X ∈ suLie κ ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

/-- **The Lie algebra `su` of the range of `P`**: the traceless skew-Hermitian matrices `X` with
`P X = X = X P`. -/
def cornerSu (P : Matrix ν ν ℂ) : LieSubalgebra ℝ (Matrix ν ν ℂ) where
  carrier := {X | X ∈ suLie ν ∧ P * X = X ∧ X * P = X}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    exact ⟨LieSubalgebra.add_mem _ h1 h4, by rw [Matrix.mul_add, h2, h5],
      by rw [Matrix.add_mul, h3, h6]⟩
  smul_mem' := by
    rintro r X ⟨h1, h2, h3⟩
    exact ⟨LieSubalgebra.smul_mem _ r h1, by rw [Matrix.mul_smul, h2],
      by rw [Matrix.smul_mul, h3]⟩
  lie_mem' := by
    rintro X Y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨LieSubalgebra.lie_mem _ h1 h4, ?_, ?_⟩
    · rw [LieRing.of_associative_ring_bracket, Matrix.mul_sub, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, h2, h5]
    · rw [LieRing.of_associative_ring_bracket, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, h3, h6]

theorem mem_cornerSu_iff (P X : Matrix ν ν ℂ) :
    X ∈ cornerSu P ↔ (Xᴴ = -X ∧ X.trace = 0) ∧ P * X = X ∧ X * P = X := Iff.rfl

/-- An orthogonal projection is `V Vᴴ` for an isometry `V`. -/
theorem exists_isometry_of_projection {P : Matrix ν ν ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hκ : P.trace = Fintype.card κ) : ∃ V : Matrix ν κ ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  let W : Submodule ℂ (EuclideanSpace ℂ ν) := LinearMap.range (Matrix.toEuclideanLin P)
  let b := stdOrthonormalBasis ℂ W
  set V : Matrix ν (Fin (Module.finrank ℂ W)) ℂ := fun i k ↦ (b k : EuclideanSpace ℂ ν) i with hVd
  have h1 : Vᴴ * V = 1 := by
    ext k l
    have h := b.inner_eq_ite k l
    have hV : ∀ i, Vᴴ k i = star ((b k : EuclideanSpace ℂ ν) i) := fun _ ↦ rfl
    rw [Matrix.one_apply, ← h, Submodule.coe_inner, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hV, V, mul_comm]
  have h2 : P * V = V := by
    ext i k
    obtain ⟨x, hx⟩ := (b k).2
    have h3 : V.col k = P *ᵥ x.ofLp := by
      funext i
      change (b k : EuclideanSpace ℂ ν) i = _
      rw [← hx]; rfl
    have h4 : (P * V) i k = (P *ᵥ V.col k) i := rfl
    rw [h4, h3, Matrix.mulVec_mulVec, hPP, ← h3]; rfl
  have h3 : V * Vᴴ * P = P := by
    ext i j
    let w : W := ⟨Matrix.toEuclideanLin P (EuclideanSpace.single j 1), LinearMap.mem_range_self _ _⟩
    have hw : ∀ i, (w : EuclideanSpace ℂ ν) i = P i j := by
      intro i
      change (P *ᵥ (Pi.single j 1 : ν → ℂ)) i = _
      rw [Matrix.mulVec_single_one]; rfl
    have h5 := congrArg (fun y : W ↦ (y : EuclideanSpace ℂ ν) i) (b.sum_repr w)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, hw] at h5
    rw [← h5, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hV : ∀ i, Vᴴ k i = star ((b k : EuclideanSpace ℂ ν) i) := fun _ ↦ rfl
    rw [b.repr_apply_apply, Submodule.coe_inner, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hw]
    simp [hV, V, mul_comm]
  have h4 : V * Vᴴ = P := by
    have h5 := congrArg Matrix.conjTranspose h3
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP,
      ← Matrix.mul_assoc, h2] at h5
    exact h5
  have h5 : Fintype.card κ = Module.finrank ℂ W := by
    have h6 := congrArg Matrix.trace h1
    rw [Matrix.trace_mul_comm, h4, hκ, Matrix.trace_one, Fintype.card_fin] at h6
    exact_mod_cast h6
  let e : κ ≃ Fin (Module.finrank ℂ W) := Fintype.equivFinOfCardEq h5
  refine ⟨V.submatrix id e, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      h1,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h4, Matrix.submatrix_id_id]

/-- **The Lie algebra `su` of the range of an orthogonal projection** of rank `card κ`. -/
theorem nonempty_cornerSu_equiv {P : Matrix ν ν ℂ} (hP : Pᴴ = P) (hPP : P * P = P)
    (hκ : P.trace = Fintype.card κ) : Nonempty (cornerSu P ≃ₗ⁅ℝ⁆ suLie κ) := by
  obtain ⟨V, h1, h2⟩ := exists_isometry_of_projection hP hPP hκ
  have hVX : ∀ X ∈ cornerSu P, V * (Vᴴ * X * V) * Vᴴ = X := by
    intro X hX
    have h : V * (Vᴴ * X * V) * Vᴴ = V * Vᴴ * X * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
    rw [h, h2, hX.2.1, hX.2.2]
  have hVY : ∀ Y : Matrix κ κ ℂ, Vᴴ * (V * Y * Vᴴ) * V = Y := by
    intro Y
    have h : Vᴴ * (V * Y * Vᴴ) * V = Vᴴ * V * Y * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    rw [h, h1, Matrix.one_mul, Matrix.mul_one]
  have hmul : ∀ X ∈ cornerSu P, ∀ X' : Matrix ν ν ℂ,
      Vᴴ * (X * X') * V = Vᴴ * X * V * (Vᴴ * X' * V) := by
    intro X hX X'
    have h : Vᴴ * X * V * (Vᴴ * X' * V) = Vᴴ * (X * (V * Vᴴ)) * X' * V := by
      simp only [Matrix.mul_assoc]
    rw [h, h2, hX.2.2, ← Matrix.mul_assoc]
  refine ⟨{
    toFun := fun X ↦ ⟨Vᴴ * X.1 * V, ?_, ?_⟩
    invFun := fun Y ↦ ⟨V * Y.1 * Vᴴ, ⟨?_, ?_⟩, ?_, ?_⟩
    map_add' := fun X X' ↦ Subtype.ext (by
      change Vᴴ * (X.1 + X'.1) * V = Vᴴ * X.1 * V + Vᴴ * X'.1 * V
      rw [Matrix.mul_add, Matrix.add_mul])
    map_smul' := fun r X ↦ Subtype.ext (by
      change Vᴴ * (r • X.1) * V = r • (Vᴴ * X.1 * V)
      rw [Matrix.mul_smul, Matrix.smul_mul])
    map_lie' := fun {X X'} ↦ Subtype.ext (by
      change Vᴴ * (X.1 * X'.1 - X'.1 * X.1) * V =
        Vᴴ * X.1 * V * (Vᴴ * X'.1 * V) - Vᴴ * X'.1 * V * (Vᴴ * X.1 * V)
      rw [Matrix.mul_sub, Matrix.sub_mul, hmul _ X.2, hmul _ X'.2])
    left_inv := fun X ↦ Subtype.ext (hVX X.1 X.2)
    right_inv := fun Y ↦ Subtype.ext (hVY Y.1) }⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      X.2.1.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, X.2.2.1, X.2.1.2]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Y.2.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, Y.2.2]
  · rw [← h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V, h1, Matrix.mul_one]
  · rw [← h2, ← Matrix.mul_assoc, Matrix.mul_assoc _ Vᴴ V, h1, Matrix.mul_one]

/-- **The dimension of `su (2 ^ k)`** for `k` qubits. -/
theorem finrank_suLie (J : Type*) [Fintype J] [DecidableEq J] :
    Module.finrank ℝ (suLie (J → ZMod 2)) = 4 ^ Fintype.card J - 1 := by
  have h : (suLie (J → ZMod 2)).toSubmodule =
      Submodule.span ℝ (iPauli '' {v : PauliVector J | v ≠ 0}) := by
    ext A
    rw [mem_span_pauliString_iff]
    change Aᴴ = -A ∧ A.trace = 0 ↔ _
    refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
    · rw [not_not.1 hv, pauliString_zero, Matrix.one_mul, h]
    · have h1 := h 0 (by simp)
      rwa [pauliString_zero, Matrix.one_mul] at h1
  change Module.finrank ℝ (suLie (J → ZMod 2)).toSubmodule = _
  rw [h, finrank_span_iPauli, Set.ncard_eq_toFinset_card']
  simp [Finset.filter_ne', ZMod.card, Set.toFinset_ofPred]

end ManyBody
