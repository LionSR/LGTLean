/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.GluedHalves
import LGTLean.Net.ThermalCompression
import QICLean.Analysis.Exponential.MatrixFilter

/-!
# Traces over the vectors fixed by a finite group

Let a finite group `K` act on a finite-dimensional space `M` with a basis `b` by operators `A(g)`
that are isometric for the inner product in which `b` is orthonormal. Let `H` be an operator on `M`
and let `φ_j` be an orthonormal basis of the fixed vectors, with `H φ_j = ω_j φ_j`
(`LGT.IsFixedEigenbasis`). Then

`Σ_j e^{-β ω_j} = |K|⁻¹ Σ_g tr (e^{-β H} A(g))`

(`LGT.IsFixedEigenbasis.sum_exp`). Such a basis exists if `H` is symmetric and commutes with the
group (`LGT.exists_isFixedEigenbasis`).

The exponential of a sum of operators of single sites is a product
(`LGT.exp_sum_oneSite`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Matrix Finset

noncomputable section

namespace LGT

/-! ### Operators of single sites -/

section Site

open scoped Matrix.Norms.Operator

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- The operators of one site as an algebra homomorphism. -/
def oneSiteHom (c : C) : Matrix S S ℂ →ₐ[ℂ] Matrix (C → S) (C → S) ℂ :=
  AlgHom.ofLinearMap
    { toFun := oneSite c
      map_add' := fun A B ↦ by
        ext x y
        simp only [oneSite, piKronecker_apply, Matrix.add_apply]
        rw [← mul_prod_erase _ _ (mem_univ c), ← mul_prod_erase _ _ (mem_univ c),
          ← mul_prod_erase _ _ (mem_univ c), ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
          Matrix.add_apply, add_mul]
        congr 1 <;> congr 1 <;> refine prod_congr rfl fun c' hc ↦ ?_ <;>
          rw [ite_eq_right (ne_of_mem_erase hc), ite_eq_right (ne_of_mem_erase hc)]
      map_smul' := fun z A ↦ by
        ext x y
        simp only [oneSite, piKronecker_apply, Matrix.smul_apply, RingHom.id_apply]
        rw [← mul_prod_erase _ _ (mem_univ c), ← mul_prod_erase _ _ (mem_univ c), ite_eq_left rfl,
          ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
        congr 2
        refine prod_congr rfl fun c' hc ↦ ?_
        rw [ite_eq_right (ne_of_mem_erase hc), ite_eq_right (ne_of_mem_erase hc)] }
    (by
      change oneSite c 1 = 1
      simp [oneSite])
    (oneSite_mul c)

/-- The exponential of an operator of one site. -/
theorem exp_oneSite (c : C) (A : Matrix S S ℂ) :
    NormedSpace.exp (oneSite c A) = oneSite c (NormedSpace.exp A) :=
  (NormedSpace.map_exp (oneSiteHom c) (oneSiteHom c).toLinearMap.continuous_of_finiteDimensional
    A).symm

/-- **The exponential of a sum of operators of single sites is a product.** -/
theorem exp_sum_oneSite (A : C → Matrix S S ℂ) :
    NormedSpace.exp (∑ c, oneSite c (A c)) = piKronecker fun c ↦ NormedSpace.exp (A c) := by
  have h1 : ∀ s : Finset C, NormedSpace.exp (∑ c ∈ s, oneSite c (A c)) =
      piKronecker fun c ↦ if c ∈ s then NormedSpace.exp (A c) else 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons c s hc ih =>
      have hcomm : ∀ c' ∈ s, Commute (oneSite c (A c)) (oneSite c' (A c')) := fun c' hc' ↦ by
        have hne : c' ≠ c := fun h ↦ hc (h ▸ hc')
        rw [commute_iff_eq, oneSite, oneSite, piKronecker_mul, piKronecker_mul]
        refine congrArg _ (funext fun d ↦ ?_)
        by_cases h1 : d = c
        · subst h1
          simp [hne.symm]
        · simp [h1]
      rw [sum_cons, Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ hcomm), ih,
        exp_oneSite, oneSite, piKronecker_mul]
      refine congrArg _ (funext fun d ↦ ?_)
      by_cases h1 : d = c
      · subst h1
        simp [hc]
      · simp [h1]
  simpa using h1 univ

end Site

/-! ### The fixed vectors -/

section Fixed

variable {K : Type*} [Group K] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- **An orthonormal basis of the vectors fixed by a group of operators, of eigenvectors of `H`.**
-/
structure IsFixedEigenbasis (b : Module.Basis I ℂ M) (A : K → Module.End ℂ M)
    (H : Module.End ℂ M) {J : Type*} (φ : J → M) (ω : J → ℝ) : Prop where
  orthonormal : ∀ i j, basisInner b (φ i) (φ j) = open scoped Classical in if i = j then 1 else 0
  eigen : ∀ j, H (φ j) = (ω j : ℂ) • φ j
  fixed : ∀ j g, A g (φ j) = φ j
  complete : ∀ x, (∀ g, A g x = x) → x ∈ Submodule.span ℂ (Set.range φ)

variable {b : Module.Basis I ℂ M} {A : K →* Module.End ℂ M} {H : Module.End ℂ M}

/-- The mean of the operators of a finite group, as a matrix. -/
def meanMatrix [Fintype K] (b : Module.Basis I ℂ M) (A : K →* Module.End ℂ M) : Matrix I I ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ g, LinearMap.toMatrix b b (A g)

section Mean

variable [Fintype K]

theorem toMatrix_mul_meanMatrix (g : K) :
    LinearMap.toMatrix b b (A g) * meanMatrix b A = meanMatrix b A := by
  rw [meanMatrix, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ ?_
  rw [Equiv.coe_mulLeft, map_mul, LinearMap.toMatrix_mul]

theorem meanMatrix_mul_toMatrix (g : K) :
    meanMatrix b A * LinearMap.toMatrix b b (A g) = meanMatrix b A := by
  rw [meanMatrix, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h ↦ ?_
  rw [Equiv.coe_mulRight, map_mul, LinearMap.toMatrix_mul]

theorem meanMatrix_mul_self : meanMatrix b A * meanMatrix b A = meanMatrix b A := by
  have hK : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  conv_lhs => enter [1]; rw [meanMatrix]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [toMatrix_mul_meanMatrix, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK, one_smul]

theorem conjTranspose_toMatrix_of_isometric
    (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y) (g : K) :
    (LinearMap.toMatrix b b (A g))ᴴ = LinearMap.toMatrix b b (A g⁻¹) := by
  have h1 : (LinearMap.toMatrix b b (A g))ᴴ * LinearMap.toMatrix b b (A g) = 1 := by
    ext i j
    have h2 := hA g (b i) (b j)
    rw [basisInner_basis, basisInner_eq_sum b (Finset.subset_univ _)] at h2
    rw [Matrix.mul_apply, Matrix.one_apply, ← h2]
    exact sum_congr rfl fun k _ ↦ by
      rw [conjTranspose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have h2 : LinearMap.toMatrix b b (A g) * LinearMap.toMatrix b b (A g⁻¹) = 1 := by
    rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  calc _ = (LinearMap.toMatrix b b (A g))ᴴ *
        (LinearMap.toMatrix b b (A g) * LinearMap.toMatrix b b (A g⁻¹)) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem isHermitian_meanMatrix (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y) :
    (meanMatrix b A).IsHermitian := by
  rw [IsHermitian, meanMatrix, conjTranspose_smul, conjTranspose_sum]
  simp only [conjTranspose_toMatrix_of_isometric hA]
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv K) _ _ fun g ↦ rfl

/-- The coefficients of a fixed vector are fixed by the mean. -/
theorem meanMatrix_mulVec_of_fixed {x : M} (hx : ∀ g, A g x = x) :
    meanMatrix b A *ᵥ ⇑(b.repr x) = ⇑(b.repr x) := by
  have hK : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [meanMatrix, smul_mulVec, Matrix.sum_mulVec]
  simp only [LinearMap.toMatrix_mulVec_repr, hx, sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK, one_smul]

variable {J : Type*} [Fintype J] {φ : J → M} {ω : J → ℝ}

/-- The Gibbs operator on the fixed vectors in the eigenbasis: with the matrix `Y` of the
coefficients of the vectors `φ_j`, `e^{-β H} P = Y e^{-β ω} Y†` and `Y† Y = 1`. -/
theorem IsFixedEigenbasis.exp_mul_meanMatrix (h : IsFixedEigenbasis b A H φ ω)
    (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y) (β : ℝ) [DecidableEq J] :
    NormedSpace.exp (-((β : ℂ) • LinearMap.toMatrix b b H)) * meanMatrix b A =
        (.of fun i j ↦ b.repr (φ j) i : Matrix I J ℂ) *
          diagonal (fun j ↦ (Real.exp (-(β * ω j)) : ℂ)) *
            (.of fun i j ↦ b.repr (φ j) i : Matrix I J ℂ)ᴴ ∧
      (.of fun i j ↦ b.repr (φ j) i : Matrix I J ℂ)ᴴ *
        (.of fun i j ↦ b.repr (φ j) i : Matrix I J ℂ) = 1 := by
  set Y : Matrix I J ℂ := .of fun i j ↦ b.repr (φ j) i with hY
  set P := meanMatrix b A with hP
  have hPh : Pᴴ = P := isHermitian_meanMatrix hA
  have hYY : Yᴴ * Y = 1 := by
    ext i j
    have h1 := h.orthonormal i j
    rw [basisInner_eq_sum b (Finset.subset_univ _)] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ (h1.trans (by congr))
    rfl
  have hPY : P * Y = Y := by
    ext i j
    exact congrFun (meanMatrix_mulVec_of_fixed (b := b) (h.fixed j)) i
  have hYYP : Y * Yᴴ * P = P := by
    have h1 : ∀ v : M, v ∈ Submodule.span ℂ (Set.range φ) →
        (Y * Yᴴ) *ᵥ ⇑(b.repr v) = ⇑(b.repr v) := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        funext i
        have h2 : Y * Yᴴ * Y = Y := by rw [Matrix.mul_assoc, hYY, Matrix.mul_one]
        exact congrFun (congrFun h2 i) j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, Finsupp.coe_add, mulVec_add, hx, hy]
      | smul z x _ hx =>
        rw [map_smul, Finsupp.coe_smul, mulVec_smul, hx]
    have h2 : ∀ i, ∃ v : M, (∀ g, A g v = v) ∧ ⇑(b.repr v) = fun k ↦ P k i := fun i ↦ by
      refine ⟨b.equivFun.symm fun k ↦ P k i, fun g ↦ ?_, ?_⟩
      · refine b.repr.injective (DFunLike.coe_injective ?_)
        rw [← LinearMap.toMatrix_mulVec_repr b b (A g)]
        have h3 : ⇑(b.repr (b.equivFun.symm fun k ↦ P k i)) = fun k ↦ P k i :=
          b.equivFun.apply_symm_apply _
        rw [h3]
        funext k
        exact congrFun (congrFun (toMatrix_mul_meanMatrix (b := b) (A := A) g) k) i
      · exact b.equivFun.apply_symm_apply _
    ext k i
    obtain ⟨v, hv, hvi⟩ := h2 i
    have h3 := congrFun (h1 v (h.complete v hv)) k
    rw [hvi] at h3
    exact h3
  have hYP : Y * Yᴴ = P := by
    have h1 := congrArg conjTranspose hYYP
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPh,
      ← Matrix.mul_assoc, hPY] at h1
    exact h1
  set X := LinearMap.toMatrix b b H with hX
  have hHY : X * Y = Y * diagonal fun j ↦ (ω j : ℂ) := by
    ext i j
    have h1 := congrFun (LinearMap.toMatrix_mulVec_repr b b H (φ j)) i
    rw [h.eigen, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mul_diagonal, mul_comm]
    exact h1
  have hexp : NormedSpace.exp (-((β : ℂ) • X)) * Y =
      Y * diagonal fun j ↦ (Real.exp (-(β * ω j)) : ℂ) := by
    ext i j
    have h1 : -((β : ℂ) • X) *ᵥ (fun i ↦ Y i j) =
        ((-(β * ω j) : ℝ) : ℂ) • fun i ↦ Y i j := by
      funext i
      have h2 := congrFun (congrFun hHY i) j
      rw [Matrix.mul_diagonal] at h2
      rw [neg_mulVec, smul_mulVec]
      change -((β : ℂ) * (X * Y) i j) = _
      rw [h2, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have h2 := congrFun (SpectralFilter.exp_mulVec_of_mulVec_eq_smul _ h1) i
    rw [← Complex.ofReal_exp] at h2
    rw [Matrix.mul_diagonal, mul_comm]
    exact h2
  exact ⟨by rw [← hYP, ← Matrix.mul_assoc, hexp], hYY⟩

/-- **The trace of an operator over the fixed vectors of a finite group.** -/
theorem IsFixedEigenbasis.sum_exp_inner (h : IsFixedEigenbasis b A H φ ω)
    (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y) (β : ℝ)
    (O : Module.End ℂ M) :
    ∑ j, (Real.exp (-(β * ω j)) : ℂ) * basisInner b (φ j) (O (φ j)) = (Fintype.card K : ℂ)⁻¹ *
      ∑ g, (LinearMap.toMatrix b b O * NormedSpace.exp (-((β : ℂ) • LinearMap.toMatrix b b H)) *
        LinearMap.toMatrix b b (A g)).trace := by
  classical
  obtain ⟨h1, -⟩ := h.exp_mul_meanMatrix hA β
  set Y : Matrix I J ℂ := .of fun i j ↦ b.repr (φ j) i with hY
  have h2 : (Fintype.card K : ℂ)⁻¹ * ∑ g, (LinearMap.toMatrix b b O *
      NormedSpace.exp (-((β : ℂ) • LinearMap.toMatrix b b H)) *
        LinearMap.toMatrix b b (A g)).trace = (LinearMap.toMatrix b b O *
          (NormedSpace.exp (-((β : ℂ) • LinearMap.toMatrix b b H)) * meanMatrix b A)).trace := by
    rw [meanMatrix, mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul, Matrix.mul_sum,
      Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_assoc]
  rw [h2, h1, Matrix.mul_assoc, ← Matrix.mul_assoc (LinearMap.toMatrix b b O), trace_mul_comm,
    Matrix.mul_assoc, trace]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, diagonal_mul]
  congr 1
  rw [Matrix.mul_apply, basisInner_eq_sum b (Finset.subset_univ _)]
  refine sum_congr rfl fun i _ ↦ ?_
  have h3 := congrFun (LinearMap.toMatrix_mulVec_repr b b O (φ j)) i
  rw [← h3]
  rfl

/-- **The trace over the fixed vectors of a finite group** is the mean of the twisted traces. -/
theorem IsFixedEigenbasis.sum_exp (h : IsFixedEigenbasis b A H φ ω)
    (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y) (β : ℝ) :
    ∑ j, (Real.exp (-(β * ω j)) : ℂ) = (Fintype.card K : ℂ)⁻¹ *
      ∑ g, (NormedSpace.exp (-((β : ℂ) • LinearMap.toMatrix b b H)) *
        LinearMap.toMatrix b b (A g)).trace := by
  classical
  have h1 := h.sum_exp_inner hA β 1
  simp only [LinearMap.toMatrix_one, Matrix.one_mul] at h1
  rw [← h1]
  refine sum_congr rfl fun j _ ↦ ?_
  have h2 := h.orthonormal j j
  rw [ite_eq_left rfl] at h2
  change _ = _ * basisInner b (φ j) (φ j)
  rw [h2, mul_one]

/-- **An orthonormal basis of eigenvectors of the fixed vectors exists** if `H` is symmetric and
commutes with the group. -/
theorem exists_isFixedEigenbasis
    (hA : ∀ g x y, basisInner b (A g x) (A g y) = basisInner b x y)
    (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y)) (hc : ∀ g, Commute (A g) H) :
    ∃ (J : Finset I) (φ : J → M) (ω : J → ℝ), IsFixedEigenbasis b A H φ ω := by
  classical
  have hrepr : ∀ x y, basisInner b x y = star ⇑(b.repr x) ⬝ᵥ ⇑(b.repr y) := fun x y ↦ by
    rw [basisInner_eq_sum b (Finset.subset_univ _)]
    rfl
  have hHh : (LinearMap.toMatrix b b H).IsHermitian := by
    ext i j
    have h1 := hH (b i) (b j)
    rw [basisInner_basis_left, basisInner_basis_right] at h1
    rw [conjTranspose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    exact h1
  have hPH : Commute (meanMatrix b A) (LinearMap.toMatrix b b H) := by
    refine Commute.smul_left (Commute.sum_left _ _ _ fun g _ ↦ ?_) _
    rw [commute_iff_eq, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, (hc g).eq]
  obtain ⟨J, Y, ω, h1, h2, h3⟩ := exists_eigenbasis_of_commute hHh (isHermitian_meanMatrix hA)
    meanMatrix_mul_self hPH
  have hφ : ∀ j : J, ⇑(b.repr (b.equivFun.symm fun i ↦ Y i j)) = fun i ↦ Y i j := fun j ↦
    b.equivFun.apply_symm_apply _
  have hPY : meanMatrix b A * Y = Y := by rw [← h2, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨J, fun j ↦ b.equivFun.symm fun i ↦ Y i j, ω, fun i j ↦ ?_, fun j ↦ ?_, fun j g ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [hrepr, hφ, hφ]
    have h4 := congrFun (congrFun h1 i) j
    rw [Matrix.one_apply] at h4
    refine Eq.trans ?_ (h4.trans (by congr))
    rfl
  · refine b.repr.injective (DFunLike.coe_injective ?_)
    rw [← LinearMap.toMatrix_mulVec_repr b b H, map_smul, Finsupp.coe_smul, hφ]
    funext i
    have h4 := congrFun (congrFun h3 i) j
    rw [Matrix.mul_diagonal, mul_comm] at h4
    exact h4
  · refine b.repr.injective (DFunLike.coe_injective ?_)
    rw [← LinearMap.toMatrix_mulVec_repr b b (A g), hφ]
    funext i
    have h4 : LinearMap.toMatrix b b (A g) * Y = Y := by
      rw [← hPY, ← Matrix.mul_assoc, toMatrix_mul_meanMatrix]
    exact congrFun (congrFun h4 i) j
  · have h4 := meanMatrix_mulVec_of_fixed (b := b) hx
    rw [← h2, ← mulVec_mulVec] at h4
    set v := Yᴴ *ᵥ ⇑(b.repr x) with hv
    have h5 : x = ∑ j, v j • b.equivFun.symm fun i ↦ Y i j := by
      refine b.repr.injective (DFunLike.coe_injective ?_)
      rw [← h4, map_sum]
      funext i
      rw [Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, hφ, mulVec, dotProduct, smul_eq_mul]
      exact sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h5]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Mean

end Fixed

end LGT

end
