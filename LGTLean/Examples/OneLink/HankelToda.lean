/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Desnanot–Jacobi identity and the Toda equation for Hankel determinants

For a derivation `δ` of a commutative ring and an element `f`, the determinants
`W n = det (δ^(i+j) f)`, `i, j < n`, satisfy the Toda equation
`W (n+2) W n = W (n+1) δ²(W (n+1)) - (δ (W (n+1)))²` (`Matrix.hankelDet_toda`). It follows from the
Desnanot–Jacobi identity `Matrix.det_mul_det_toBlocks₁₁`, proved here over any commutative ring.

Nothing in this file mentions a gauge theory; it is stated here for the one-link integral of
`LGTLean.Examples.OneLink` and belongs in QICLean once a second use fixes its interface.
-/

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

section DesnanotJacobi

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The minor of `M` keeping the block `m`, the extra row `i` and the extra column `j`. -/
def borderedDet (M : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) R) (i j : Fin 2) : R :=
  (M.submatrix (Sum.map id fun _ : Unit ↦ i) (Sum.map id fun _ : Unit ↦ j)).det

private theorem det_mul_det_toBlocks₁₁_of_field {K : Type*} [Field K]
    (M : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) K) (h : M.toBlocks₁₁.det ≠ 0) :
    M.det * M.toBlocks₁₁.det =
      M.borderedDet 0 0 * M.borderedDet 1 1 - M.borderedDet 0 1 * M.borderedDet 1 0 := by
  let _ := M.toBlocks₁₁.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
  have key (i j : Fin 2) : M.borderedDet i j = M.toBlocks₁₁.det *
      (M.toBlocks₂₂ - M.toBlocks₂₁ * ⅟M.toBlocks₁₁ * M.toBlocks₁₂) i j := by
    have : M.submatrix (Sum.map id fun _ : Unit ↦ i) (Sum.map id fun _ : Unit ↦ j) =
        fromBlocks M.toBlocks₁₁ (M.toBlocks₁₂.submatrix id fun _ ↦ j)
          (M.toBlocks₂₁.submatrix (fun _ ↦ i) id)
          (M.toBlocks₂₂.submatrix (fun _ ↦ i) fun _ ↦ j) := by
      ext (a | a) (b | b) <;> rfl
    rw [borderedDet, this, det_fromBlocks₁₁]
    congr 1
    rw [det_unique]
    rfl
  have hdet : M.det = M.toBlocks₁₁.det *
      (M.toBlocks₂₂ - M.toBlocks₂₁ * ⅟M.toBlocks₁₁ * M.toBlocks₁₂).det := by
    rw [← det_fromBlocks₁₁, fromBlocks_toBlocks]
  rw [hdet, det_fin_two, key, key, key, key]
  ring

theorem borderedDet_map {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) R) (i j : Fin 2) :
    (M.map φ).borderedDet i j = φ (M.borderedDet i j) := by
  rw [borderedDet, borderedDet, RingHom.map_det]
  rfl

/-- **Desnanot–Jacobi identity**, over any commutative ring. -/
theorem det_mul_det_toBlocks₁₁ (M : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) R) :
    M.det * M.toBlocks₁₁.det =
      M.borderedDet 0 0 * M.borderedDet 1 1 - M.borderedDet 0 1 * M.borderedDet 1 0 := by
  let P := MvPolynomial ((m ⊕ Fin 2) × (m ⊕ Fin 2)) ℤ
  let G : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) P := mvPolynomialX _ _ ℤ
  have hG : G.det * G.toBlocks₁₁.det =
      G.borderedDet 0 0 * G.borderedDet 1 1 - G.borderedDet 0 1 * G.borderedDet 1 0 := by
    let φ : P →+* FractionRing P := algebraMap P (FractionRing P)
    have hφ : Function.Injective φ := IsFractionRing.injective P (FractionRing P)
    have hne : G.toBlocks₁₁.det ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval fun p : (m ⊕ Fin 2) × (m ⊕ Fin 2) ↦
        (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) p.1 p.2) h0
      rw [RingHom.map_det, map_zero] at h1
      have : (MvPolynomial.eval fun p : (m ⊕ Fin 2) × (m ⊕ Fin 2) ↦
          (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) p.1 p.2).mapMatrix
          G.toBlocks₁₁ = 1 := by
        ext a b
        have h2 : (1 : Matrix (m ⊕ Fin 2) (m ⊕ Fin 2) ℤ) (Sum.inl a) (Sum.inl b) =
            (1 : Matrix m m ℤ) a b := by
          rw [Matrix.one_apply, Matrix.one_apply]
          exact if_congr Sum.inl_injective.eq_iff rfl rfl
        simpa [G, toBlocks₁₁, mvPolynomialX] using h2
      rw [this, det_one] at h1
      exact one_ne_zero h1
    have h := det_mul_det_toBlocks₁₁_of_field (G.map φ) (by
      have : (G.map φ).toBlocks₁₁ = φ.mapMatrix G.toBlocks₁₁ := rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero_iff φ hφ).mpr hne)
    apply hφ
    have h2 : (G.map φ).toBlocks₁₁ = φ.mapMatrix G.toBlocks₁₁ := rfl
    have h3 : G.map φ = φ.mapMatrix G := rfl
    simp only [borderedDet_map] at h
    rw [h2, h3, ← RingHom.map_det, ← RingHom.map_det] at h
    simpa only [map_mul, map_sub] using h
  let ψ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p ↦ M p.1 p.2
  have hM : M = G.map ψ := by
    ext a b
    exact (MvPolynomial.eval₂Hom_X' (Int.castRingHom R) (fun p ↦ M p.1 p.2) (a, b)).symm
  have h := congrArg ψ hG
  have h2 : (G.map ψ).toBlocks₁₁ = ψ.mapMatrix G.toBlocks₁₁ := rfl
  have h3 : G.map ψ = ψ.mapMatrix G := rfl
  rw [hM, borderedDet_map, borderedDet_map, borderedDet_map, borderedDet_map]
  rw [h2, h3, ← RingHom.map_det, ← RingHom.map_det]
  simpa only [map_mul, map_sub] using h

end DesnanotJacobi

section Derivation

variable {A : Type*} [CommRing A] [Algebra A R] (δ : Derivation A R R)

theorem _root_.Derivation.apply_finsetProd {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → R) : δ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * δ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
      smul_eq_mul, mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [erase_insert_of_ne hai, prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
    ring

/-- A derivation differentiates a determinant column by column. -/
theorem _root_.Derivation.apply_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    δ M.det = ∑ j, (M.updateCol j fun i ↦ δ (M i j)).det := by
  simp_rw [det_apply', map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [Derivation.leibniz, δ.apply_finsetProd]
  have h0 : δ ((Equiv.Perm.sign σ : ℤ) : R) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h0, smul_zero, add_zero, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ j), updateCol_self, mul_comm]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [updateCol_ne (ne_of_mem_erase hi)]

/-- The Hankel determinant `det (δ^(i+j) f)`, `i, j < n`. -/
def hankelDet (f : R) (n : ℕ) : R :=
  (of fun i j : Fin n ↦ δ^[(i : ℕ) + j] f).det

private def bidx (n a : ℕ) : Fin n ⊕ Unit → ℕ := Sum.elim (fun i ↦ i) fun _ ↦ a

private def bdet (f : R) (n a b : ℕ) : R :=
  (of fun i j : Fin n ⊕ Unit ↦ δ^[bidx n a i + bidx n b j] f).det

private theorem bdet_comm (f : R) (n a b : ℕ) : bdet δ f n a b = bdet δ f n b a := by
  rw [bdet, bdet, ← det_transpose]
  congr 1
  ext i j
  simp [add_comm]

private theorem apply_bdet (f : R) (n a : ℕ) : δ (bdet δ f n a n) = bdet δ f n a (n + 1) := by
  rw [bdet, δ.apply_det, Fintype.sum_sum_type]
  rw [sum_eq_zero, zero_add, Fintype.sum_unique, bdet]
  · congr 1
    ext i (j | j)
    · rw [updateCol_ne (by simp)]; rfl
    · obtain rfl : j = default := rfl
      rw [updateCol_self]
      simp only [of_apply, bidx, Sum.elim_inr, ← Function.iterate_succ_apply' (f := δ)]
      rfl
  · intro k _
    by_cases hk : (k : ℕ) + 1 < n
    · refine det_zero_of_column_eq (i := Sum.inl k) (j := Sum.inl ⟨k + 1, hk⟩)
        (by simp [Fin.ext_iff]) fun i ↦ ?_
      rw [updateCol_self, updateCol_ne (by simp [Fin.ext_iff])]
      simp only [of_apply, bidx, Sum.elim_inl, ← Function.iterate_succ_apply' (f := δ)]
      rfl
    · have hk' : (k : ℕ) + 1 = n := by omega
      refine det_zero_of_column_eq (i := Sum.inl k) (j := Sum.inr ()) (by simp) fun i ↦ ?_
      rw [updateCol_self, updateCol_ne (by simp)]
      simp only [of_apply, bidx, Sum.elim_inl, Sum.elim_inr,
        ← Function.iterate_succ_apply' (f := δ)]
      exact congrArg (fun k ↦ δ^[k] f) (by omega)

private theorem hankelDet_succ (f : R) (n : ℕ) : hankelDet δ f (n + 1) = bdet δ f n n n := by
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have he (i) : ((e i : Fin (n + 1)) : ℕ) = bidx n n i := by
    rcases i with i | i <;> simp [e, bidx]
  rw [hankelDet, ← det_submatrix_equiv_self e, bdet]
  congr 1
  ext i j
  simp [he]

/-- **Toda equation** for the Hankel determinants of the iterated derivatives of `f`. -/
theorem hankelDet_toda (f : R) (n : ℕ) :
    hankelDet δ f (n + 2) * hankelDet δ f n =
      hankelDet δ f (n + 1) * δ (δ (hankelDet δ f (n + 1))) - δ (hankelDet δ f (n + 1)) ^ 2 := by
  let ix : Fin n ⊕ Fin 2 → ℕ := Sum.elim (fun i ↦ i) fun i ↦ n + i
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) R := of fun i j ↦ δ^[ix i + ix j] f
  have hM : hankelDet δ f (n + 2) = M.det := by
    rw [hankelDet, ← det_submatrix_equiv_self finSumFinEquiv]
    congr 1
    ext (i | i) (j | j) <;> simp [M, ix]
  have hb (i j : Fin 2) : M.borderedDet i j = bdet δ f n (n + i) (n + j) := by
    rw [borderedDet, bdet]
    congr 1
    ext (a | a) (b | b) <;> rfl
  have h := M.det_mul_det_toBlocks₁₁
  have h11 : M.toBlocks₁₁.det = hankelDet δ f n := rfl
  rw [← hM, h11, hb, hb, hb, hb] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, add_zero] at h
  rw [h, hankelDet_succ, apply_bdet, bdet_comm δ f n n (n + 1), apply_bdet]
  ring

end Derivation

end Matrix
