/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The orthogonal Lie algebra of a symmetric form

Let `J` be a nondegenerate symmetric bilinear form on a vector space of dimension `d`. The Lie
algebra `so(J)` of the operators that are skew for `J` has dimension at most `d(d-1)/2`
(`LGT.QubitEmbedding.finrank_skewAdjoint_le`), so that no Lie algebra of operators that preserves
such a form is isomorphic to `sl(D)` with `d ≤ D` and `2 ≤ D`
(`LGT.QubitEmbedding.isEmpty_equiv_sl`). Conversely `so(J)` is spanned by the operators
`x ∧ y = J(y, ·) x - J(x, ·) y` (`LGT.QubitEmbedding.skewAdjoint_le_of_wedge_mem`).

These statements mention no gauge theory and belong in QICLean or Mathlib.
-/

open Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace QubitEmbedding

section Form

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {J : LinearMap.BilinForm K E}

theorem mem_skewAdjointLieSubalgebra {A : Module.End K E} :
    A ∈ skewAdjointLieSubalgebra J ↔ ∀ x y, J (A x) y = -J x (A y) := by
  refine (LinearMap.mem_skewAdjointSubmodule (B := J) A).trans ?_
  simp only [LinearMap.IsSkewAdjoint, LinearMap.IsAdjointPair, Pi.neg_apply, map_neg]

/-- **The dimension of `so(J)`** is at most `d(d-1)/2`: in a basis, the matrix `J(A e_i, e_j)` is
antisymmetric and determines `A`. -/
theorem finrank_skewAdjoint_le [CharZero K] [FiniteDimensional K E] (hs : ∀ x y, J x y = J y x)
    (hn : ∀ x, (∀ y, J x y = 0) → x = 0) :
    finrank K (skewAdjointLieSubalgebra J) ≤ finrank K E * (finrank K E - 1) / 2 := by
  let b := finBasis K E
  let φ : skewAdjointLieSubalgebra J →ₗ[K] ((Σ j : Fin (finrank K E), Fin j) → K) :=
    { toFun := fun A p ↦ J (A.val (b (p.2.castLE p.1.isLt.le))) (b p.1)
      map_add' := fun A B ↦ by ext p; simp
      map_smul' := fun r A ↦ by ext p; simp }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun A hA ↦ ?_
    have hA' := mem_skewAdjointLieSubalgebra.1 A.property
    have hlt : ∀ i j, i < j → J (A.val (b i)) (b j) = 0 := fun i j hij ↦
      congrFun hA ⟨j, ⟨i, hij⟩⟩
    have hall : ∀ i j, J (A.val (b i)) (b j) = 0 := fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt i j h
      · have := hA' (b i) (b i)
        rw [hs (b i)] at this
        exact self_eq_neg.1 this
      · rw [hA', hs, hlt j i h, neg_zero]
    refine Subtype.ext (b.ext fun i ↦ hn _ fun y ↦ ?_)
    have : J (A.val (b i)) = 0 := b.ext fun j ↦ hall i j
    rw [this, LinearMap.zero_apply]
  refine (LinearMap.finrank_le_finrank_of_injective hφ).trans_eq ?_
  rw [finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun i ↦ i, Finset.sum_range_id]

end Form

/-- The dimension of `sl(n)` is `n² - 1`. -/
theorem finrank_sl (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    finrank K (LieAlgebra.SpecialLinear.sl (Fin n) K) + 1 = n ^ 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) K K)
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin n) K K) = ⊤ :=
    LinearMap.range_eq_top.2 fun x ↦ ⟨Matrix.single 0 0 x, by simp⟩
  rw [hs, finrank_top, finrank_self, finrank_matrix] at h
  simp only [Fintype.card_fin, finrank_self, mul_one] at h
  rw [add_comm, sq, ← h]
  rfl

/-- A Lie algebra of operators that preserves a nondegenerate symmetric form on a space of
dimension at most `D` has dimension at most `D(D-1)/2`. -/
theorem finrank_le_of_le_skewAdjoint {K E : Type*} [Field K] [CharZero K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {J : LinearMap.BilinForm K E}
    (hs : ∀ x y, J x y = J y x) (hn : ∀ x, (∀ y, J x y = 0) → x = 0)
    {𝔤 : LieSubalgebra K (Module.End K E)} (h𝔤 : 𝔤 ≤ skewAdjointLieSubalgebra J) {D : ℕ}
    (hE : finrank K E ≤ D) : finrank K 𝔤 ≤ D * (D - 1) / 2 := by
  have h2 : finrank K 𝔤 ≤ finrank K (skewAdjointLieSubalgebra J) :=
    Submodule.finrank_mono (s := 𝔤.toSubmodule) (t := (skewAdjointLieSubalgebra J).toSubmodule) h𝔤
  exact (h2.trans (finrank_skewAdjoint_le hs hn)).trans
    (Nat.div_le_div_right (Nat.mul_le_mul hE (by omega)))

/-- A Lie algebra of operators that preserves a nondegenerate symmetric form on a space of
dimension at most `D` is not isomorphic to `sl(D)`, for `D ≥ 2`. -/
theorem isEmpty_equiv_sl {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {J : LinearMap.BilinForm K E} (hs : ∀ x y, J x y = J y x)
    (hn : ∀ x, (∀ y, J x y = 0) → x = 0) {𝔤 : LieSubalgebra K (Module.End K E)}
    (h𝔤 : 𝔤 ≤ skewAdjointLieSubalgebra J) {D : ℕ} (hD : 2 ≤ D) (hE : finrank K E ≤ D) :
    IsEmpty (𝔤 ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin D) K) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 := e.toLinearEquiv.finrank_eq
  have h2 := finrank_le_of_le_skewAdjoint hs hn h𝔤 hE
  have h4 := finrank_sl K D (by omega)
  have h6 : D * (D - 1) + D = D ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

/-! ### The operators `x ∧ y` -/

section Wedge

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (J : LinearMap.BilinForm K E)

/-- The operator `x ∧ y = J(y, ·) x - J(x, ·) y`. -/
def wedge (x y : E) : Module.End K E :=
  (J y).smulRight x - (J x).smulRight y

theorem wedge_apply (x y v : E) : wedge J x y v = J y v • x - J x v • y :=
  rfl

variable {J}

theorem wedge_mem (hs : ∀ x y, J x y = J y x) (x y : E) :
    wedge J x y ∈ skewAdjointLieSubalgebra J := by
  refine mem_skewAdjointLieSubalgebra.2 fun u v ↦ ?_
  simp only [wedge_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hs u x, hs u y]
  ring

/-- `[w ∧ e, w' ∧ e] = -J(e,e) w ∧ w'` for `w, w'` orthogonal to `e`. -/
theorem lie_wedge (hs : ∀ x y, J x y = J y x) {e w w' : E} (hw : J w e = 0) (hw' : J w' e = 0) :
    ⁅wedge J w e, wedge J w' e⁆ = -(J e e) • wedge J w w' := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, wedge_apply, map_sub, map_smul,
    LinearMap.smul_apply, hw, hw', hs e w, hs e w', hs w' w]
  module

/-- **`so(J)` is spanned by the operators `x ∧ y`**: a subspace of operators that contains all of
them contains `so(J)`. -/
theorem skewAdjoint_le_of_wedge_mem [CharZero K] [FiniteDimensional K E]
    (hs : ∀ x y, J x y = J y x) (hn : ∀ x, (∀ y, J x y = 0) → x = 0)
    {W : Submodule K (Module.End K E)} (hW : ∀ x y, wedge J x y ∈ W) :
    ∀ A ∈ skewAdjointLieSubalgebra J, A ∈ W := by
  intro A hA
  rw [mem_skewAdjointLieSubalgebra] at hA
  have hnd : J.Nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun x y h ↦ by rw [hs, h])).2 hn
  let b := finBasis K E
  let c := LinearMap.BilinForm.dualBasis J hnd b
  have hv : ∀ v, v = ∑ i, J (c i) v • b i := fun v ↦ by
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have h : J (c i) (∑ j, b.repr v j • b j) = b.repr v i := by
      rw [map_sum]
      simp [c, LinearMap.BilinForm.apply_dualBasis_left]
    rw [← h, b.sum_repr]
  have key : (2 : K) • A = ∑ i, wedge J (A (b i)) (c i) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.sum_apply, wedge_apply, Finset.sum_sub_distrib, LinearMap.smul_apply]
    have h1 : ∑ i, J (c i) v • A (b i) = A v := by
      conv_rhs => rw [hv v, map_sum]
      simp
    have h2 : ∑ i, J (A (b i)) v • c i = -A v := by
      refine sub_eq_zero.1 (hn _ fun y ↦ ?_)
      have : J (∑ i, J (A (b i)) v • c i - -A v) = 0 := b.ext fun j ↦ by
        simp [c, LinearMap.BilinForm.apply_dualBasis_left, hA (b j) v, hs (A v)]
      rw [this, LinearMap.zero_apply]
    rw [h1, h2]
    module
  have h2 : (2 : K) • A ∈ W := key ▸ W.sum_mem fun i _ ↦ hW _ _
  have := W.smul_mem (2 : K)⁻¹ h2
  rwa [inv_smul_smul₀ two_ne_zero] at this

end Wedge

end QubitEmbedding

end LGT

end
