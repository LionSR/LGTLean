/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicOperator

/-!
# A normal form of the cubic operator

On a polynomial of definite weight the square of the electric field of a leg is a combination of
operators of first order, up to a trace operator and an element of the ideal of the traces. So
the cubic operator is `2 (S₁₂ - S₂₁)` modulo that ideal, where `S_{IJ}` is a combination of products
of two of the operators that replace one leg by another, and of the pairings and their
adjoints.

## Main results

* `LGT.SU3Vertex.sum_fieldDeriv_mul` — the square of the electric field.
* `LGT.SU3Vertex.cubicField_sub_mem` — the normal form of the cubic operator.
-/

open MvPolynomial

noncomputable section

namespace LGT

namespace SU3Vertex

/-- `a(I)·b(J)`, the adjoint of the pairing of the leg `I` of species `s` with the leg `J` of the
other species. -/
def unpair (s : Bool) (I J : Fin 3) (p : Fock) : Fock :=
  ∑ c, pderiv (s, I, c) (pderiv (!s, J, c) p)

/-- Euler's identity for the bosons of one species on one leg. -/
theorem replaceLeg_self {p : Fock} {w : Bool × Fin 3 → ℕ} (hp : IsWeightedHomogeneous wt p w)
    (s : Bool) (I : Fin 3) : replaceLeg s I I p = C (w (s, I) : ℂ) * p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hw := congrFun (hp (mem_support_iff.mp hα)) (s, I)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply] at hw
  have hw' : ∑ c, α (s, I, c) = w (s, I) := by
    have h : ∀ m : Mode, (α m • wt m) (s, I) = if m.1 = s ∧ m.2.1 = I then α m else 0 := by
      rintro ⟨r, J, c⟩
      by_cases h : r = s ∧ J = I
      · obtain ⟨rfl, rfl⟩ := h
        simp [wt]
      · have h' : (s, I) ≠ (r, J) := fun h' ↦ h ⟨(Prod.ext_iff.mp h').1.symm,
          (Prod.ext_iff.mp h').2.symm⟩
        rw [ite_eq_right h, Pi.smul_apply, wt, Pi.single_eq_of_ne h', smul_zero]
    rw [← hw]
    simp only [h, Fintype.sum_prod_type]
    cases s <;> fin_cases I <;> simp [Fin.sum_univ_three]
  have h : ∀ m : Mode, X m * pderiv m (monomial α (p.coeff α)) =
      C (α m : ℂ) * (monomial α (p.coeff α) : Fock) := fun m ↦ by
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, map_natCast]
  rw [replaceLeg_apply]
  simp only [h]
  rw [← Finset.sum_mul, ← map_sum, ← hw']
  push_cast
  rfl

theorem isWeightedHomogeneous_fieldDeriv {p : Fock} {w : Bool × Fin 3 → ℕ}
    (hp : IsWeightedHomogeneous wt p w) (I i j : Fin 3) :
    IsWeightedHomogeneous wt (fieldDeriv I i j p) w := by
  rw [fieldDeriv_apply]
  exact (isWeightedHomogeneous_X_mul_pderiv (i := (false, I, i)) (j := (false, I, j)) rfl hp).sub
    (isWeightedHomogeneous_X_mul_pderiv (i := (true, I, j)) (j := (true, I, i)) rfl hp)

/-- `Σ_j x_j ∂_j ∂_k = (n - 1) ∂_k` on polynomials of degree `n`. -/
theorem sum_X_mul_pderiv_pderiv {q : Fock} {s : Bool} {I : Fin 3} {n : ℂ}
    (h : replaceLeg s I I q = C n * q) (k : Fin 3) :
    ∑ j, X (s, I, j) * pderiv (s, I, j) (pderiv (s, I, k) q) =
      C (n - 1) * pderiv (s, I, k) q := by
  have h1 := congrArg (pderiv (s, I, k)) h
  rw [replaceLeg_apply, map_sum] at h1
  have h2 : ∀ j, pderiv (s, I, k) (X (s, I, j) * pderiv (s, I, j) q) =
      X (s, I, j) * pderiv (s, I, j) (pderiv (s, I, k) q) +
        if k = j then pderiv (s, I, j) q else 0 := fun j ↦ by
    rw [Derivation.leibniz, pderiv_X_eq, pderiv_comm (s, I, k), smul_eq_mul, smul_eq_mul]
    congr 1
    by_cases hj : k = j <;> simp [hj]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul] at h1
  rw [map_sub, map_one, sub_mul, one_mul, ← h1]
  ring

/-- **The square of the electric field of a leg.** -/
theorem sum_fieldDeriv_mul (I i k : Fin 3) {P Q : ℂ} {q : Fock}
    (hP : replaceLeg false I I q = C P * q) (hQ : replaceLeg true I I q = C Q * q) :
    ∑ j, fieldDeriv I i j (fieldDeriv I j k q) =
      C (P + 2) * (X (false, I, i) * pderiv (false, I, k) q) +
      C (Q - 1) * (X (true, I, k) * pderiv (true, I, i) q) + (if i = k then C Q * q else 0) -
      X (false, I, i) * X (true, I, k) * trace I q -
      pair false I I * pderiv (true, I, i) (pderiv (false, I, k) q) := by
  have h : ∀ j, fieldDeriv I i j (fieldDeriv I j k q) =
      X (false, I, i) * pderiv (false, I, k) q +
      X (false, I, i) * (X (false, I, j) * pderiv (false, I, j) (pderiv (false, I, k) q)) +
      X (true, I, k) * (X (true, I, j) * pderiv (true, I, j) (pderiv (true, I, i) q)) +
      (if i = k then X (true, I, j) * pderiv (true, I, j) q else 0) -
      X (false, I, i) * X (true, I, k) * pderiv (false, I, j) (pderiv (true, I, j) q) -
      X (false, I, j) * X (true, I, j) * pderiv (true, I, i) (pderiv (false, I, k) q) := by
    intro j
    simp only [fieldDeriv_apply, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X_eq,
      pderiv_comm (true, I, i) (true, I, j)]
    by_cases hk : i = k <;> simp [hk, Prod.ext_iff] <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_X_mul_pderiv_pderiv hP, sum_X_mul_pderiv_pderiv hQ, ← trace_apply]
  have h5 : ∑ j, (if i = k then X (true, I, j) * pderiv (true, I, j) q else 0) =
      if i = k then C Q * q else 0 := by
    split_ifs
    · rw [← replaceLeg_apply, hQ]
    · simp
  rw [h5, pair, Bool.not_false]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_add, map_sub,
    map_one, map_ofNat]
  push_cast
  ring

/-! ### The normal form -/

/-- The operator `S_{IJ}` of the normal form, for a polynomial with `P`, `Q` bosons on the leg `I`
and `P'`, `Q'` bosons on the leg `J`. -/
def halfCubic (I J : Fin 3) (P Q P' Q' : ℂ) (p : Fock) : Fock :=
  C (P + 2) * (replaceLeg false I J (replaceLeg false J I p) - C P * p -
    pair false I J * unpair false I J p) +
  C (Q - 1) * (pair false J I * unpair false J I p -
    (replaceLeg true I J (replaceLeg true J I p) - C Q * p)) +
  C (Q * (P' - Q')) * p -
  pair false J I * replaceLeg false I J (trace I p) +
  pair false I J * replaceLeg true I J (trace I p)

theorem sum_first {I J : Fin 3} (hIJ : I ≠ J) (p : Fock) :
    ∑ k, ∑ i, X (false, I, i) * pderiv (false, I, k) (fieldDeriv J k i p) =
      replaceLeg false I J (replaceLeg false J I p) - replaceLeg false I I p -
        pair false I J * unpair false I J p := by
  simp only [fieldDeriv_apply, map_sub, Derivation.leibniz, pderiv_X_eq, smul_eq_mul,
    replaceLeg_apply, map_add, unpair, pair, Fin.sum_univ_three, pderiv_comm (false, I, _)]
  simp [Prod.ext_iff, hIJ]
  ring

theorem sum_second {I J : Fin 3} (hIJ : I ≠ J) (p : Fock) :
    ∑ k, ∑ i, X (true, I, k) * pderiv (true, I, i) (fieldDeriv J k i p) =
      pair false J I * unpair false J I p -
        (replaceLeg true I J (replaceLeg true J I p) - replaceLeg true I I p) := by
  simp only [fieldDeriv_apply, map_sub, Derivation.leibniz, pderiv_X_eq, smul_eq_mul,
    replaceLeg_apply, map_add, unpair, pair, Fin.sum_univ_three, pderiv_comm (true, I, _)]
  simp [Prod.ext_iff, hIJ]
  ring

theorem sum_fourth (I J : Fin 3) (r : Fock) :
    ∑ k, ∑ i, X (false, I, i) * X (true, I, k) * fieldDeriv J k i r =
      pair false J I * replaceLeg false I J r - pair false I J * replaceLeg true I J r := by
  simp only [fieldDeriv_apply, replaceLeg_apply, pair, Fin.sum_univ_three, Bool.not_false]
  ring

theorem fieldTrace_sub_mem {I J : Fin 3} (hIJ : I ≠ J) {p : Fock} {w : Bool × Fin 3 → ℕ}
    (hp : IsWeightedHomogeneous wt p w) :
    fieldTrace I I J p - halfCubic I J (w (false, I)) (w (true, I)) (w (false, J)) (w (true, J)) p ∈
      traceIdeal := by
  have h1 : ∀ s, replaceLeg s I I p = C (w (s, I) : ℂ) * p := fun s ↦ replaceLeg_self hp s I
  have h3 : ∑ k, ∑ i, (if i = k then C (w (true, I) : ℂ) * fieldDeriv J k i p else 0) =
      C ((w (true, I) : ℂ) * (w (false, J) - w (true, J))) * p := by
    have h2 := replaceLeg_self hp false J
    have h2' := replaceLeg_self hp true J
    rw [replaceLeg_apply] at h2 h2'
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum, fieldDeriv_apply,
      Finset.sum_sub_distrib]
    rw [h2, h2', map_mul, map_sub]
    ring
  have h : fieldTrace I I J p =
      halfCubic I J (w (false, I)) (w (true, I)) (w (false, J)) (w (true, J)) p -
      pair false I I *
        ∑ k, ∑ i, pderiv (true, I, i) (pderiv (false, I, k) (fieldDeriv J k i p)) := by
    have hq : ∀ k i, ∑ j, fieldDeriv I i j (fieldDeriv I j k (fieldDeriv J k i p)) = _ := fun k i ↦
      sum_fieldDeriv_mul I i k (replaceLeg_self (isWeightedHomogeneous_fieldDeriv hp J k i) false I)
        (replaceLeg_self (isWeightedHomogeneous_fieldDeriv hp J k i) true I)
    have h2 := sum_second hIJ p
    simp only [← Finset.mul_sum] at h2
    simp only [fieldTrace, hq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      trace_fieldDeriv]
    rw [sum_first hIJ, h2, sum_fourth, h3, h1, h1, halfCubic]
    ring
  rw [h, sub_sub_cancel_left]
  exact neg_mem (pair_mul_mem _ _)

/-- `E(J)` commutes with `E(I)` for different legs. -/
theorem fieldTrace_cycle {I J : Fin 3} (hIJ : I ≠ J) (p : Fock) :
    fieldTrace J I I p = fieldTrace I I J p := by
  have hc : ∀ i j k l q, fieldDeriv J i j (fieldDeriv I k l q) =
      fieldDeriv I k l (fieldDeriv J i j q) := by
    intro i j k l q
    simp only [fieldDeriv_apply, map_sub, Derivation.leibniz, pderiv_X_eq, smul_eq_mul,
      pderiv_comm (_, J, _) (_, I, _)]
    simp [Prod.ext_iff, hIJ, hIJ.symm]
    ring
  simp only [fieldTrace, hc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- **The normal form of the cubic operator**: `X = 2 (S₁₂ - S₂₁)` modulo the ideal of the
traces. -/
theorem cubicField_sub_mem {p : Fock} {w : Bool × Fin 3 → ℕ} (hp : IsWeightedHomogeneous wt p w) :
    cubicField p -
      2 * (halfCubic 0 1 (w (false, 0)) (w (true, 0)) (w (false, 1)) (w (true, 1)) p -
        halfCubic 1 0 (w (false, 1)) (w (true, 1)) (w (false, 0)) (w (true, 0)) p) ∈
      traceIdeal := by
  have h1 := Ideal.mul_mem_left _ 2 (fieldTrace_sub_mem (by decide : (0 : Fin 3) ≠ 1) hp)
  have h2 := Ideal.mul_mem_left _ 2 (fieldTrace_sub_mem (by decide : (1 : Fin 3) ≠ 0) hp)
  have h := sub_mem h1 h2
  rw [cubicField, fieldTrace_cycle (by decide : (0 : Fin 3) ≠ 1),
    ← fieldTrace_cycle (by decide : (1 : Fin 3) ≠ 0)]
  convert h using 1
  rw [← fieldTrace_cycle (by decide : (1 : Fin 3) ≠ 0)]
  ring

end SU3Vertex

end LGT
