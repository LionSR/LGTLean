/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination

/-!
# Hopping matrices on a time circle

A matrix on `n` time slices with the hopping `u t p` from the slice `t` to `t + 1` at the spatial
site `p`, the hopping `- (u t p)⁻¹` back, and spatial matrices `H t` on the slices. Two adjacent
slices without spatial hopping can be eliminated: the determinant is that of the matrix with `n -
2` slices, where three consecutive temporal hoppings are multiplied (`det_chainMat_add_two`). Hence
a matrix with `4 + 2 m` slices, whose spatial hopping is on the first four, reduces to four slices
(`det_chainMat`).

These are statements on matrices without gauge theory. They are used in
`LGTLean/Models/CenterSubsets/AllLattices.lean`.
-/

open Finset Matrix

namespace LGT.CenterSubsets

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The slice after `t` on a circle of `n` slices is `t'`. -/
def IsNext (n t t' : ℕ) : Prop := t' = t + 1 ∨ (t + 1 = n ∧ t' = 0)

instance (n t t' : ℕ) : Decidable (IsNext n t t') := by unfold IsNext; infer_instance

/-- The hopping matrix on `n` time slices. -/
noncomputable def chainMat (n : ℕ) (H : ℕ → Matrix P P ℂ) (u : ℕ → P → ℂ) :
    Matrix (Fin n × P) (Fin n × P) ℂ := fun x y ↦
  (if IsNext n x.1 y.1 ∧ x.2 = y.2 then u x.1 x.2 else 0) -
    (if IsNext n y.1 x.1 ∧ x.2 = y.2 then (u y.1 y.2)⁻¹ else 0) +
    if x.1 = y.1 then H x.1 x.2 y.2 else 0

/-- The hoppings after the elimination of the slices `n` and `n + 1`. -/
noncomputable def mergeLast (n : ℕ) (u : ℕ → P → ℂ) (t : ℕ) (p : P) : ℂ :=
  if t + 1 = n then u t p * u n p * u (n + 1) p else u t p

/-- The first `n` slices and the last two. -/
def sliceEquiv (n : ℕ) (P : Type*) : (Fin n × P) ⊕ (Fin 2 × P) ≃ Fin (n + 2) × P :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl P))

/-- The determinant does not change under a rescaling of the slices. -/
theorem det_chainMat_rescale (n : ℕ) (H : ℕ → Matrix P P ℂ) (u v : ℕ → P → ℂ) (l : ℕ → ℂ)
    (hl : ∀ t, l t ≠ 0)
    (huv : ∀ t < n, ∀ t' < n, ∀ p, IsNext n t t' → u t p = l t * v t p * (l t')⁻¹) :
    (chainMat n H u).det = (chainMat n H v).det := by
  have h : chainMat n H u = diagonal (fun x : Fin n × P ↦ l x.1) * chainMat n H v *
      diagonal (fun x : Fin n × P ↦ (l x.1)⁻¹) := by
    ext x y
    rw [mul_diagonal, diagonal_mul]
    have hx := hl x.1
    have hy := hl y.1
    have t1 : (if IsNext n x.1 y.1 ∧ x.2 = y.2 then u x.1 x.2 else 0) =
        l x.1 * (if IsNext n x.1 y.1 ∧ x.2 = y.2 then v x.1 x.2 else 0) * (l y.1)⁻¹ := by
      split_ifs with c
      · exact huv _ x.1.isLt _ y.1.isLt _ c.1
      · simp
    have t2 : (if IsNext n y.1 x.1 ∧ x.2 = y.2 then (u y.1 y.2)⁻¹ else 0) =
        l x.1 * (if IsNext n y.1 x.1 ∧ x.2 = y.2 then (v y.1 y.2)⁻¹ else 0) * (l y.1)⁻¹ := by
      split_ifs with c
      · rw [huv _ y.1.isLt _ x.1.isLt _ c.1, mul_inv, mul_inv, inv_inv]
        ring
      · simp
    have t3 : (if x.1 = y.1 then H x.1 x.2 y.2 else 0) =
        l x.1 * (if x.1 = y.1 then H x.1 x.2 y.2 else 0) * (l y.1)⁻¹ := by
      split_ifs with c
      · rw [← c, mul_right_comm, mul_inv_cancel₀ hx, one_mul]
      · simp
    simp only [chainMat]
    linear_combination t1 - t2 + t3
  rw [h, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm, ← prod_mul_distrib,
    prod_eq_one fun x _ ↦ mul_inv_cancel₀ (hl x.1), one_mul]

theorem chainMat_congr (n : ℕ) (H : ℕ → Matrix P P ℂ) (u v : ℕ → P → ℂ)
    (h : ∀ t < n, ∀ p, u t p = v t p) : (chainMat n H u).det = (chainMat n H v).det :=
  det_chainMat_rescale n H u v (fun _ ↦ 1) (fun _ ↦ one_ne_zero) fun t ht _ _ p _ ↦ by
    simp [h t ht p]

theorem det_lastSlices (v : P → ℂ) (hv : ∀ p, v p ≠ 0) :
    (Matrix.of fun x y : Fin 2 × P ↦
      (if x.2 = y.2 then !![0, v x.2; -(v x.2)⁻¹, 0] x.1 y.1 else 0)).det = 1 := by
  have h : (Matrix.of fun x y : Fin 2 × P ↦
      (if x.2 = y.2 then !![0, v x.2; -(v x.2)⁻¹, 0] x.1 y.1 else 0)) =
      blockDiagonal fun p ↦ !![0, v p; -(v p)⁻¹, 0] := by
    ext x y
    rw [blockDiagonal_apply]
    rfl
  rw [h, det_blockDiagonal]
  refine prod_eq_one fun p _ ↦ ?_
  rw [det_fin_two_of]
  field_simp [hv p]
  ring

/-- **Elimination of two time slices** without spatial hopping. -/
theorem det_chainMat_add_two {n : ℕ} (hn : 4 ≤ n) (H : ℕ → Matrix P P ℂ) (u : ℕ → P → ℂ)
    (hH : ∀ t, 4 ≤ t → H t = 0) (hu : ∀ t p, u t p ≠ 0) :
    (chainMat (n + 2) H u).det = (chainMat n H (mergeLast n u)).det := by
  set M := (chainMat (n + 2) H u).submatrix (sliceEquiv n P) (sliceEquiv n P) with hM
  let B : Matrix (Fin n × P) (Fin 2 × P) ℂ := Matrix.of fun x y ↦ if x.2 = y.2 then
    (if y.1 = 0 then (if x.1.val + 1 = n then u x.1 x.2 else 0) else
      (if x.1.val = 0 then -(u (n + 1) x.2)⁻¹ else 0)) else 0
  let D : Matrix (Fin 2 × P) (Fin 2 × P) ℂ := Matrix.of fun x y ↦
    (if x.2 = y.2 then !![0, u n x.2; -(u n x.2)⁻¹, 0] x.1 y.1 else 0)
  let C : Matrix (Fin 2 × P) (Fin n × P) ℂ := Matrix.of fun x y ↦ if x.2 = y.2 then
    (if x.1 = 0 then (if y.1.val = 0 then u n x.2 * u (n + 1) x.2 else 0) else
      (if y.1.val + 1 = n then (u n x.2)⁻¹ * (u y.1 x.2)⁻¹ else 0)) else 0
  let A : Matrix (Fin n × P) (Fin n × P) ℂ := Matrix.of fun x y ↦
    (if y.1.val = x.1.val + 1 ∧ x.2 = y.2 then u x.1 x.2 else 0) -
      (if x.1.val = y.1.val + 1 ∧ x.2 = y.2 then (u y.1 y.2)⁻¹ else 0) +
      if x.1 = y.1 then H x.1 x.2 y.2 else 0
  let C₀ : Matrix (Fin 2 × P) (Fin n × P) ℂ := Matrix.of fun x y ↦ if x.2 = y.2 then
    (if x.1 = 0 then (if y.1.val + 1 = n then -(u y.1 y.2)⁻¹ else 0) else
      (if y.1.val = 0 then u (n + 1) x.2 else 0)) else 0
  have hMb : M = fromBlocks A B C₀ D := by
    have hHn := hH n hn
    have hHn1 := hH (n + 1) (by omega)
    have key (a b : ℕ) (ha : a < n + 2) (hb : b < n + 2) (p p' : P) :
        chainMat (n + 2) H u (⟨a, ha⟩, p) (⟨b, hb⟩, p') =
          (if IsNext (n + 2) a b ∧ p = p' then u a p else 0) -
            (if IsNext (n + 2) b a ∧ p = p' then (u b p')⁻¹ else 0) +
              if a = b then H a p p' else 0 := by
      simp only [chainMat, Fin.mk.injEq]
    ext x y
    rcases x with ⟨t, p⟩ | ⟨i, p⟩ <;> rcases y with ⟨t', p'⟩ | ⟨i', p'⟩
    · have ht := t.isLt
      have ht' := t'.isLt
      refine (key _ _ _ _ _ _).trans ?_
      have c1 : IsNext (n + 2) t.val t'.val ↔ t'.val = t.val + 1 := by unfold IsNext; omega
      have c2 : IsNext (n + 2) t'.val t.val ↔ t.val = t'.val + 1 := by unfold IsNext; omega
      simp [A, c1, c2, Fin.ext_iff]
    · have ht := t.isLt
      refine (key _ _ _ _ _ _).trans ?_
      fin_cases i'
      · have c1 : IsNext (n + 2) t.val n ↔ t.val + 1 = n := by unfold IsNext; omega
        have c2 : ¬ IsNext (n + 2) n t.val := by unfold IsNext; omega
        have c3 : t.val ≠ n := by omega
        by_cases hp : p = p' <;> simp [B, c1, c2, c3, hp]
      · have c1 : ¬ IsNext (n + 2) t.val (n + 1) := by unfold IsNext; omega
        have c2 : IsNext (n + 2) (n + 1) t.val ↔ t.val = 0 := by unfold IsNext; omega
        have c3 : t.val ≠ n + 1 := by omega
        by_cases hp : p = p' <;> simp [B, c1, c2, c3, hp]; split_ifs <;> simp
    · have ht' := t'.isLt
      refine (key _ _ _ _ _ _).trans ?_
      fin_cases i
      · have c1 : IsNext (n + 2) t'.val n ↔ t'.val + 1 = n := by unfold IsNext; omega
        have c2 : ¬ IsNext (n + 2) n t'.val := by unfold IsNext; omega
        have c3 : n ≠ t'.val := by omega
        by_cases hp : p = p' <;> simp [C₀, c1, c2, c3, hp]; split_ifs <;> simp
      · have c1 : ¬ IsNext (n + 2) t'.val (n + 1) := by unfold IsNext; omega
        have c2 : IsNext (n + 2) (n + 1) t'.val ↔ t'.val = 0 := by unfold IsNext; omega
        have c3 : n + 1 ≠ t'.val := by omega
        by_cases hp : p = p' <;> simp [C₀, c1, c2, c3, hp]
    · refine (key _ _ _ _ _ _).trans ?_
      have c1 : IsNext (n + 2) n (n + 1) := by unfold IsNext; omega
      have c2 : ¬ IsNext (n + 2) (n + 1) n := by unfold IsNext; omega
      have c3 : ¬ IsNext (n + 2) n n := by unfold IsNext; omega
      have c4 : ¬ IsNext (n + 2) (n + 1) (n + 1) := by unfold IsNext; omega
      by_cases hp : p = p' <;> fin_cases i <;> fin_cases i' <;>
        simp [D, c1, c2, c3, c4, hp, hHn, hHn1]
  have h : M * fromBlocks 1 0 C 1 = fromBlocks (chainMat n H (mergeLast n u)) B 0 D := by
    rw [hMb, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    · ext ⟨t, p⟩ ⟨t', p'⟩
      have ht := t.isLt
      have ht' := t'.isLt
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      by_cases hp : p = p'
      · subst hp
        simp only [A, B, C, chainMat, mergeLast, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
          and_true, ite_true, one_ne_zero, ite_false, IsNext]
        split_ifs <;> first
          | (exfalso; omega)
          | ring1
      · simp [A, B, C, chainMat, hp]
    · ext ⟨i, p⟩ ⟨t', p'⟩
      rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.zero_apply]
      by_cases hp : p = p'
      · subst hp
        have h0 := hu n p
        fin_cases i <;> simp [C₀, C, D] <;> split_ifs <;> simp [h0]
      · fin_cases i <;> simp [C₀, C, D, hp]
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, mul_one,
    show D.det = 1 from det_lastSlices _ (hu n), mul_one, hM, det_submatrix_equiv_self] at h1
  exact h1

/-- The hoppings after the elimination of all slices from the fourth on. -/
noncomputable def mergeAll (m : ℕ) (u : ℕ → P → ℂ) (t : ℕ) (p : P) : ℂ :=
  if t = 3 then ∏ s ∈ range (2 * m + 1), u (3 + s) p else u t p

/-- **Reduction to four time slices.** -/
theorem det_chainMat (m : ℕ) (H : ℕ → Matrix P P ℂ) (u : ℕ → P → ℂ)
    (hH : ∀ t, 4 ≤ t → H t = 0) (hu : ∀ t p, u t p ≠ 0) :
    (chainMat (4 + 2 * m) H u).det = (chainMat 4 H (mergeAll m u)).det := by
  induction m generalizing u with
  | zero =>
    congr 2
    funext t p
    unfold mergeAll
    split_ifs with h
    · subst h; simp
    · rfl
  | succ m ih =>
    have hu' : ∀ t p, mergeLast (4 + 2 * m) u t p ≠ 0 := fun t p ↦ by
      unfold mergeLast
      split_ifs
      · exact mul_ne_zero (mul_ne_zero (hu _ _) (hu _ _)) (hu _ _)
      · exact hu _ _
    rw [show 4 + 2 * (m + 1) = 4 + 2 * m + 2 by ring,
      det_chainMat_add_two (by omega) H u hH hu, ih _ hu']
    refine chainMat_congr _ _ _ _ fun t ht p ↦ ?_
    unfold mergeAll
    split_ifs with h
    · rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, prod_range_succ (n := 2 * m + 1 + 1),
        prod_range_succ (n := 2 * m + 1), prod_range_succ (n := 2 * m),
        prod_range_succ (n := 2 * m)]
      have h1 : ∏ s ∈ range (2 * m), mergeLast (4 + 2 * m) u (3 + s) p =
          ∏ s ∈ range (2 * m), u (3 + s) p := prod_congr rfl fun s hs ↦ by
        have := mem_range.mp hs
        unfold mergeLast
        split_ifs
        · omega
        · rfl
      have h2 : mergeLast (4 + 2 * m) u (3 + 2 * m) p =
          u (3 + 2 * m) p * u (4 + 2 * m) p * u (4 + 2 * m + 1) p := by
        unfold mergeLast
        split_ifs
        · rfl
        · omega
      rw [h1, h2, show 3 + (2 * m + 1) = 4 + 2 * m by ring,
        show 3 + (2 * m + 1 + 1) = 4 + 2 * m + 1 by ring]
      ring
    · unfold mergeLast
      split_ifs
      · omega
      · rfl

/-- The average over a group is the average over the image of a surjective homomorphism. -/
theorem card_mul_sum_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (φ : A →+ B) (hφ : Function.Surjective φ) (F : B → ℂ) :
    Fintype.card B * ∑ a, F (φ a) = Fintype.card A * ∑ b, F b := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have h1 (b : B) : ∑ a, F (φ a) = ∑ a, F (φ a + b) := by
    rw [← Equiv.sum_comp (Equiv.addRight (s b)) fun a ↦ F (φ a)]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Equiv.coe_addRight, map_add, hs b]
  have h2 (a : A) : ∑ b, F (φ a + b) = ∑ b, F b := Equiv.sum_comp (Equiv.addLeft (φ a)) F
  calc (Fintype.card B : ℂ) * ∑ a, F (φ a) = ∑ b : B, ∑ a, F (φ a + b) := by
        rw [← sum_congr rfl fun b _ ↦ h1 b, sum_const, card_univ, nsmul_eq_mul]
    _ = Fintype.card A * ∑ b, F b := by
        rw [sum_comm]
        simp only [h2]
        rw [sum_const, card_univ, nsmul_eq_mul]

end LGT.CenterSubsets
