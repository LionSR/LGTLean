/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicNormalForm
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The cubic operator is tridiagonal on the naive kets

The cubic operator `X` of `LGTLean/Models/SU3Vertex/CubicOperator.lean` maps a naive
loop-string-hadron ket to a combination of the ket and of its two neighbours in the sector. The
coefficient of the neighbour with `ℓ₁₂, ℓ₂₃, ℓ₃₁` lowered and `ℓ₂₁, ℓ₃₂, ℓ₁₃` raised by one is
`-4 ℓ₁₂ ℓ₂₃ ℓ₃₁`, and that of the other neighbour is `4 ℓ₂₁ ℓ₃₂ ℓ₁₃`.

The proof. By the normal form of `X`, on a function `T_s^k F(N)` of the pairings the operator is a
differential operator of third order in `F`. It is computed on monomials `F` by evaluation at the
matrices with zero diagonal and no other zero entry.

A tridiagonal form of this operator in another basis of the multiplicity space, whose off-diagonal
coefficients are also products of three linear factors, is in Crampé, Poulain d'Andecy and
Vinet, arXiv:2110.03521v1, lines 312–345.

## Main results

* `LGT.SU3Vertex.cubicOperator_ket` — **the three-term action on the naive kets.**
-/

open MvPolynomial

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### The operators on functions of the pairings -/

/-- Polynomials in the nine pairings. -/
abbrev PairPoly : Type := MvPolynomial (Fin 3 × Fin 3) ℂ

/-- The function `T_s^k F(N)`. -/
def pairFun (s : Bool) (k : ℕ) : PairPoly →ₗ[ℂ] Fock :=
  LinearMap.mulLeft ℂ (triple s ^ k) ∘ₗ (pairEval s).toLinearMap

theorem pairFun_apply (s : Bool) (k : ℕ) (F : PairPoly) :
    pairFun s k F = triple s ^ k * pairEval s F := rfl

/-- Replacing the leg `I` by the leg `J` in the rows. -/
def rowOp (k : ℕ) (J I : Fin 3) (F : PairPoly) : PairPoly :=
  (if I = J then C (k : ℂ) * F else 0) + ∑ L, X (J, L) * pderiv (I, L) F

/-- Replacing the leg `I` by the leg `J` in the columns. -/
def colOp (J I : Fin 3) (F : PairPoly) : PairPoly := ∑ K, X (K, J) * pderiv (K, I) F

/-- The adjoint of a pairing. -/
def unpairOp (k : ℕ) (I J : Fin 3) (F : PairPoly) : PairPoly :=
  C ((k : ℂ) + 3) * pderiv (I, J) F + ∑ K, ∑ L, X (K, L) * pderiv (I, L) (pderiv (K, J) F)

theorem replaceLeg_pairFun (s : Bool) (k : ℕ) (J I : Fin 3) (F : PairPoly) :
    replaceLeg s J I (pairFun s k F) = pairFun s k (rowOp k J I F) := by
  have h1 : pairEval s (∑ L, X (J, L) * pderiv (I, L) F) = replaceLeg s J I (pairEval s F) := by
    rw [derivation_pairEval, map_sum]
    simp only [replaceLeg_pair, map_mul]
    symm
    rw [Finset.sum_eq_single I]
    · exact Finset.sum_congr rfl fun L _ ↦ by simp [pairEval, mul_comm]
    · intro K _ hK
      simp [hK]
    · simp
  rw [pairFun_apply, pairFun_apply, rowOp, map_add, h1, Derivation.leibniz, Derivation.leibniz_pow,
    replaceLeg_triple, smul_eq_mul, add_comm, mul_add]
  congr 1
  split_ifs with h
  · rcases k with _ | k
    · simp
    · have hC : pairEval s (C ((k + 1 : ℕ) : ℂ)) = ((k + 1 : ℕ) : Fock) := by simp [pairEval]
      rw [map_mul, hC, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  · simp

theorem replaceLeg_not_pairFun (s : Bool) (k : ℕ) (J I : Fin 3) (F : PairPoly) :
    replaceLeg (!s) J I (pairFun s k F) = pairFun s k (colOp J I F) := by
  rw [replaceLeg_apply, colOp, pairFun_apply]
  simp only [pderiv_not_pairFunction, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hX : pairEval s (X (K, J)) = pair s K J := by simp [pairEval]
  rw [pairFun_apply, map_mul, hX, pair, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

theorem pderiv_not_pairFun (s : Bool) (k : ℕ) (J c : Fin 3) (F : PairPoly) :
    pderiv (!s, J, c) (pairFun s k F) = ∑ I, X (s, I, c) * pairFun s k (pderiv (I, J) F) :=
  pderiv_not_pairFunction s k J c F

theorem unpair_pairFun (s : Bool) (k : ℕ) (I J : Fin 3) (F : PairPoly) :
    unpair s I J (pairFun s k F) = pairFun s k (unpairOp k I J F) := by
  have h : unpair s I J (pairFun s k F) =
      ∑ K, ((if K = I then 3 * pairFun s k (pderiv (K, J) F) else 0) +
        replaceLeg s K I (pairFun s k (pderiv (K, J) F))) := by
    rw [unpair]
    simp only [pderiv_not_pairFun, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    generalize pairFun s k (pderiv (K, J) F) = Y
    simp only [Derivation.leibniz, pderiv_X_eq, replaceLeg_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    by_cases hK : K = I
    · subst hK
      simp [mul_comm]
    · simp [hK, Ne.symm hK, Prod.ext_iff]
  have h3 : ∀ G, 3 * pairFun s k G = pairFun s k (C 3 * G) := fun G ↦ by
    have hC : pairEval s (C 3) = 3 := by rw [map_ofNat, map_ofNat]
    rw [pairFun_apply, pairFun_apply, map_mul, hC]
    ring
  rw [h]
  simp only [replaceLeg_pairFun, h3]
  have h4 : ∀ K, (if K = I then pairFun s k (C 3 * pderiv (K, J) F) else 0) =
      pairFun s k (if K = I then C 3 * pderiv (K, J) F else 0) := fun K ↦ by
    split_ifs <;> simp
  simp only [h4, ← map_add, ← map_sum]
  refine congrArg (pairFun s k) ?_
  simp only [rowOp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    unpairOp, Finset.sum_ite_eq, map_add]
  ring

theorem C_mul_pairFun (s : Bool) (k : ℕ) (a : ℂ) (F : PairPoly) :
    C a * pairFun s k F = pairFun s k (C a * F) := by
  have hC : pairEval s (C a) = C a := by simp [pairEval]
  rw [pairFun_apply, pairFun_apply, map_mul, hC]
  ring

theorem pair_mul_pairFun (s : Bool) (k : ℕ) (I J : Fin 3) (F : PairPoly) :
    pair s I J * pairFun s k F = pairFun s k (X (I, J) * F) := by
  have hX : pairEval s (X (I, J)) = pair s I J := by simp [pairEval]
  rw [pairFun_apply, pairFun_apply, map_mul, hX]
  ring

theorem trace_eq_unpair (s : Bool) (I : Fin 3) (p : Fock) : trace I p = unpair s I I p :=
  trace_eq_sum s I p

theorem unpair_not (s : Bool) (I J : Fin 3) (p : Fock) : unpair (!s) I J p = unpair s J I p := by
  simp only [unpair, Bool.not_not]
  exact Finset.sum_congr rfl fun c _ ↦ pderiv_comm _ _ _

/-! ### Evaluation at matrices with zero diagonal -/

/-- A function of the pairings is in the ideal of the traces if its polynomial vanishes at the
matrices with zero diagonal and no other zero entry. -/
theorem pairFun_mem_traceIdeal (s : Bool) (k : ℕ) {F : PairPoly}
    (h : ∀ v : Fin 3 × Fin 3 → ℂ, (∀ x, v x = 0 ↔ x.1 = x.2) → eval v F = 0) :
    pairFun s k F ∈ traceIdeal := by
  let π : PairPoly →ₐ[ℂ] PairPoly := aeval fun x ↦ if x.1 = x.2 then 0 else X x
  have h1 : ∀ G : PairPoly, pairEval s (G - π G) ∈ traceIdeal := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a =>
      have : π (C a) = C a := by simp [π]
      rw [this, sub_self, map_zero]
      exact zero_mem _
    | add G H hG hH =>
      rw [map_add, add_sub_add_comm, map_add]
      exact add_mem hG hH
    | mul_X G x hG =>
      have hx : pairEval s (X x - π (X x)) ∈ traceIdeal := by
        have hπ : π (X x) = if x.1 = x.2 then 0 else X x := aeval_X _ _
        rw [hπ]
        split_ifs with hx
        · obtain ⟨I, J⟩ := x
          obtain rfl : I = J := hx
          have h2 : pairEval s (X (I, I) - 0) = pair false I I * 1 := by
            cases s
            · simp [pairEval]
            · simp [pairEval, pair_comm true]
          rw [h2]
          exact pair_mul_mem I 1
        · rw [sub_self, map_zero]
          exact zero_mem _
      have h2 : G * X x - π (G * X x) = (G - π G) * X x + π G * (X x - π (X x)) := by
        rw [map_mul]
        ring
      rw [h2, map_add, map_mul, map_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hG) (Ideal.mul_mem_left _ _ hx)
  have h2 : π F = 0 := by
    have h3 : π F * ∏ x : Fin 3 × Fin 3, X x = 0 := by
      refine MvPolynomial.funext fun u ↦ ?_
      rw [map_mul, map_prod, map_zero]
      by_cases hu : ∃ x, u x = 0
      · obtain ⟨x, hx⟩ := hu
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (by rw [eval_X, hx]), mul_zero]
      · push Not at hu
        have h4 : eval u (π F) = eval (fun x ↦ if x.1 = x.2 then 0 else u x) F := by
          have h5 : (eval u).comp (π : PairPoly →+* PairPoly) =
              eval fun x ↦ if x.1 = x.2 then 0 else u x := by
            refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun x ↦ ?_
            · simp [π]
            · simp only [π, RingHom.comp_apply, AlgHom.coe_toRingHom, aeval_X, eval_X]
              split_ifs <;> simp
          exact congrArg (fun f : PairPoly →+* ℂ ↦ f F) h5
        rw [h4, h _ (fun x ↦ by simp [hu x]), zero_mul]
    exact (mul_eq_zero.mp h3).resolve_right (Finset.prod_ne_zero_iff.mpr fun x _ ↦ X_ne_zero x)
  have h3 := h1 F
  rw [h2, sub_zero] at h3
  exact Ideal.mul_mem_left _ _ h3

/-- The value of the derivative of a monomial. -/
theorem eval_pderiv_monomial (v : Fin 3 × Fin 3 → ℂ) (e : Fin 3 × Fin 3 →₀ ℕ) (c : ℂ)
    (x : Fin 3 × Fin 3) (h : v x = 0 → e x = 0) :
    eval v (pderiv x (monomial e c)) = e x * eval v (monomial e c) / v x := by
  by_cases hx : v x = 0
  · rw [pderiv_monomial, h hx]
    simp
  · rw [eq_div_iff hx, mul_comm _ (v x)]
    have := congrArg (eval v) (X_mul_pderiv_monomial (i := x) (m := e) (r := c))
    simpa using this

theorem cast_sub_single (e : Fin 3 × Fin 3 →₀ ℕ) (x y : Fin 3 × Fin 3) :
    (((e - Finsupp.single x 1 : Fin 3 × Fin 3 →₀ ℕ) y : ℕ) : ℂ) * e x =
      (e y - if x = y then 1 else 0) * e x := by
  rw [Finsupp.tsub_apply]
  by_cases h : x = y
  · subst h
    rw [Finsupp.single_eq_same, ite_eq_left rfl]
    rcases h0 : e x with _ | m
    · simp
    · simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]
    simp

theorem sub_single_eq_zero {v : Fin 3 × Fin 3 → ℂ} {e : Fin 3 × Fin 3 →₀ ℕ}
    (h : ∀ y, v y = 0 → e y = 0) (x y : Fin 3 × Fin 3) (hy : v y = 0) :
    (e - Finsupp.single x 1 : Fin 3 × Fin 3 →₀ ℕ) y = 0 := by
  rw [Finsupp.tsub_apply, h y hy, Nat.zero_sub]

theorem eval_pderiv_pderiv_monomial {v : Fin 3 × Fin 3 → ℂ} {e : Fin 3 × Fin 3 →₀ ℕ}
    (h : ∀ y, v y = 0 → e y = 0) (c : ℂ) (x y : Fin 3 × Fin 3) :
    eval v (pderiv y (pderiv x (monomial e c))) =
      e x * (e y - if x = y then 1 else 0) * eval v (monomial e c) / (v x * v y) := by
  have h1 := eval_pderiv_monomial v e c x (h x)
  rw [pderiv_monomial] at h1 ⊢
  rw [eval_pderiv_monomial v _ _ y (sub_single_eq_zero h x y), h1]
  have h2 := cast_sub_single e x y
  linear_combination (eval v (monomial e c) / v x / v y) * h2

theorem eval_pderiv_three_monomial {v : Fin 3 × Fin 3 → ℂ} {e : Fin 3 × Fin 3 →₀ ℕ}
    (h : ∀ y, v y = 0 → e y = 0) (x y z : Fin 3 × Fin 3) :
    eval v (pderiv z (pderiv y (pderiv x (monomial e 1)))) =
      e x * (e y - if x = y then 1 else 0) *
        (e z - (if x = z then 1 else 0) - if y = z then 1 else 0) *
        eval v (monomial e 1) / (v x * v y * v z) := by
  have h1 := eval_pderiv_monomial v e 1 x (h x)
  rw [pderiv_monomial] at h1 ⊢
  rw [eval_pderiv_pderiv_monomial (sub_single_eq_zero h x), h1]
  have h2 := cast_sub_single e x y
  have h3 := cast_sub_single e x z
  generalize (((e - Finsupp.single x 1 : Fin 3 × Fin 3 →₀ ℕ) y : ℕ) : ℂ) = a at h2 ⊢
  generalize (((e - Finsupp.single x 1 : Fin 3 × Fin 3 →₀ ℕ) z : ℕ) : ℂ) = b at h3 ⊢
  linear_combination (eval v (monomial e 1) / v x / v y / v z) *
    ((b - if y = z then 1 else 0) * h2 + (e y - if x = y then 1 else 0) * h3)

/-! ### The normal form on functions of the pairings -/

/-- The operator `S_{IJ}` on the polynomials of the pairings of the species `a` with the species
`b`. -/
def halfPoly (k : ℕ) (I J : Fin 3) (P Q P' Q' : ℂ) (F : PairPoly) : PairPoly :=
  C (P + 2) * (rowOp k I J (rowOp k J I F) - C P * F - X (I, J) * unpairOp k I J F) +
  C (Q - 1) * (X (J, I) * unpairOp k J I F - (colOp I J (colOp J I F) - C Q * F)) +
  C (Q * (P' - Q')) * F - X (J, I) * rowOp k I J (unpairOp k I I F) +
  X (I, J) * colOp I J (unpairOp k I I F)

/-- The operator `S_{IJ}` on the polynomials of the pairings of the species `b` with the species
`a`. -/
def halfPoly' (k : ℕ) (I J : Fin 3) (P Q P' Q' : ℂ) (F : PairPoly) : PairPoly :=
  C (P + 2) * (colOp I J (colOp J I F) - C P * F - X (J, I) * unpairOp k J I F) +
  C (Q - 1) * (X (I, J) * unpairOp k I J F - (rowOp k I J (rowOp k J I F) - C Q * F)) +
  C (Q * (P' - Q')) * F - X (I, J) * colOp I J (unpairOp k I I F) +
  X (J, I) * rowOp k I J (unpairOp k I I F)

theorem halfCubic_pairFun_false (k : ℕ) (I J : Fin 3) (P Q P' Q' : ℂ) (F : PairPoly) :
    halfCubic I J P Q P' Q' (pairFun false k F) = pairFun false k (halfPoly k I J P Q P' Q' F) := by
  have h : ∀ A B G, replaceLeg true A B (pairFun false k G) = pairFun false k (colOp A B G) :=
    replaceLeg_not_pairFun false k
  simp only [halfCubic, halfPoly, trace_eq_unpair false, replaceLeg_pairFun, h, unpair_pairFun,
    pair_mul_pairFun, C_mul_pairFun, ← map_sub, ← map_add]

theorem halfCubic_pairFun_true (k : ℕ) (I J : Fin 3) (P Q P' Q' : ℂ) (F : PairPoly) :
    halfCubic I J P Q P' Q' (pairFun true k F) = pairFun true k (halfPoly' k I J P Q P' Q' F) := by
  have h : ∀ A B G, replaceLeg false A B (pairFun true k G) = pairFun true k (colOp A B G) :=
    replaceLeg_not_pairFun true k
  have h1 : ∀ A B G, unpair false A B (pairFun true k G) = pairFun true k (unpairOp k B A G) :=
    fun A B G ↦ (unpair_not true A B _).trans (unpair_pairFun true k B A G)
  have h2 : ∀ A B, pair false A B = pair true B A := fun A B ↦ pair_comm false A B
  have h3 : ∀ A B G, unpair true A B (pairFun true k G) = pairFun true k (unpairOp k A B G) :=
    unpair_pairFun true k
  simp only [halfCubic, halfPoly', trace_eq_unpair true, replaceLeg_pairFun, h, h1, h2, h3,
    pair_mul_pairFun, C_mul_pairFun, ← map_sub, ← map_add]

/-- The diagonal coefficient of the cubic operator, for a ket with quanta of the species `a`. -/
def diagonalCoefficient (x₁ x₂ x₃ y₁ y₂ y₃ t : ℂ) : ℂ :=
  2 * ((x₁ + y₃ - x₂ - y₁) * (x₂ * y₃ - t)
    - (2 * x₁ + y₂ + y₃ + t + 1) * x₁ * (x₁ + y₂ + y₃ + t + 2)
    + (2 * y₁ + x₂ + x₃ + t + 1) * y₁ * (y₁ + x₂ + x₃ + t + 2) - (x₃ + y₁ - x₁ - y₂) * x₃ * y₂
    + (x₃ + y₁) * (x₂ + y₁ + t) - (x₁ + y₃ + t) * (x₁ + y₂)
    - y₁ * y₃ * (x₂ + 1) + x₁ * x₃ * (y₂ + 1) + x₁ * x₂ * (y₃ + 1) - y₁ * y₂ * (x₃ + 1))

/-- The contribution of the trace operator to the value of the normal form. -/
def bracket (x₁ x₂ x₃ y₁ y₂ y₃ r r' : ℂ) : ℂ :=
  x₁ * x₂ * x₃ * r + y₁ * y₃ * (x₂ + 1) - x₁ * x₃ * (y₂ + 1) - y₁ * y₂ * y₃ * r'

theorem eval_halfPoly_zero_one {v : Fin 3 × Fin 3 → ℂ}
    (hv : ∀ x, v x = 0 ↔ x.1 = x.2)
    {e : Fin 3 × Fin 3 →₀ ℕ} (he : ∀ I, e (I, I) = 0) (k : ℕ) (P' Q' : ℂ)
    {P Q x₁ x₂ x₃ y₁ y₂ y₃ r r' : ℂ} (h₁ : (e (0, 1) : ℂ) = x₁) (h₂ : (e (1, 2) : ℂ) = x₂)
    (h₃ : (e (2, 0) : ℂ) = x₃) (h₄ : (e (1, 0) : ℂ) = y₁) (h₅ : (e (2, 1) : ℂ) = y₂)
    (h₆ : (e (0, 2) : ℂ) = y₃)
    (hP : P = x₁ + y₃ + k) (hQ : Q = x₃ + y₁)
    (hr : r * (v (0, 1) * v (1, 2) * v (2, 0)) = v (1, 0) * v (2, 1) * v (0, 2))
    (hr' : r' * (v (1, 0) * v (2, 1) * v (0, 2)) = v (0, 1) * v (1, 2) * v (2, 0)) :
    eval v (halfPoly k 0 1 P Q P' Q' (monomial e 1)) =
      ((P + 2) * ((x₂ * y₃ - k) - x₁ * (x₁ + y₂ + y₃ + k + 2)) +
        (Q - 1) * (y₁ * (y₁ + x₂ + x₃ + k + 2) - x₃ * y₂) +
        Q * (P' - Q') - bracket x₁ x₂ x₃ y₁ y₂ y₃ r r') * eval v (monomial e 1) := by
  subst hP hQ
  have h : ∀ y, v y = 0 → e y = 0 := fun ⟨I, J⟩ hy ↦ by
    obtain rfl : I = J := (hv _).mp hy
    exact he I
  have d : ∀ I, v (I, I) = 0 := fun I ↦ (hv _).mpr rfl
  have E1 := fun x ↦ eval_pderiv_monomial v e 1 x (h x)
  have E2 := fun x y ↦ eval_pderiv_pderiv_monomial h 1 x y
  have E3 := eval_pderiv_three_monomial h
  have n₁ : v (0, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₂ : v (1, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₃ : v (2, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₄ : v (1, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₅ : v (2, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₆ : v (0, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  obtain rfl : r = v (1, 0) * v (2, 1) * v (0, 2) / (v (0, 1) * v (1, 2) * v (2, 0)) :=
    eq_div_of_mul_eq (by simp [n₁, n₂, n₃]) hr
  obtain rfl : r' = v (0, 1) * v (1, 2) * v (2, 0) / (v (1, 0) * v (2, 1) * v (0, 2)) :=
    eq_div_of_mul_eq (by simp [n₄, n₅, n₆]) hr'
  simp only [halfPoly, rowOp, colOp, unpairOp, map_add, map_sub, map_mul,
    Derivation.leibniz, pderiv_C, pderiv_X, Fin.sum_univ_three, eval_X, eval_C, smul_eq_mul,
    Pi.single_apply, Prod.mk.injEq, map_one, d, E1, E2, E3, he, Fin.reduceEq, and_false,
    false_and, and_true, ite_false, ite_true, zero_mul, mul_zero, add_zero, zero_add, div_zero,
    Nat.cast_zero, sub_zero, mul_one, h₁, h₂, h₃, h₄, h₅, h₆, bracket]
  generalize eval v (monomial e 1) = V
  field_simp
  ring

theorem eval_halfPoly_one_zero {v : Fin 3 × Fin 3 → ℂ}
    (hv : ∀ x, v x = 0 ↔ x.1 = x.2)
    {e : Fin 3 × Fin 3 →₀ ℕ} (he : ∀ I, e (I, I) = 0) (k : ℕ) (P' Q' : ℂ)
    {P Q x₁ x₂ x₃ y₁ y₂ y₃ r r' : ℂ} (h₁ : (e (0, 1) : ℂ) = x₁) (h₂ : (e (1, 2) : ℂ) = x₂)
    (h₃ : (e (2, 0) : ℂ) = x₃) (h₄ : (e (1, 0) : ℂ) = y₁) (h₅ : (e (2, 1) : ℂ) = y₂)
    (h₆ : (e (0, 2) : ℂ) = y₃)
    (hP : P = x₂ + y₁ + k) (hQ : Q = x₁ + y₂)
    (hr : r * (v (0, 1) * v (1, 2) * v (2, 0)) = v (1, 0) * v (2, 1) * v (0, 2))
    (hr' : r' * (v (1, 0) * v (2, 1) * v (0, 2)) = v (0, 1) * v (1, 2) * v (2, 0)) :
    eval v (halfPoly k 1 0 P Q P' Q' (monomial e 1)) =
      ((P + 2) * ((x₂ * y₃ - k) - y₁ * (y₁ + x₂ + x₃ + k + 2)) +
        (Q - 1) * (x₁ * (x₁ + y₂ + y₃ + k + 2) - x₃ * y₂) +
        Q * (P' - Q') - bracket y₁ y₃ y₂ x₁ x₃ x₂ r' r) * eval v (monomial e 1) := by
  subst hP hQ
  have h : ∀ y, v y = 0 → e y = 0 := fun ⟨I, J⟩ hy ↦ by
    obtain rfl : I = J := (hv _).mp hy
    exact he I
  have d : ∀ I, v (I, I) = 0 := fun I ↦ (hv _).mpr rfl
  have E1 := fun x ↦ eval_pderiv_monomial v e 1 x (h x)
  have E2 := fun x y ↦ eval_pderiv_pderiv_monomial h 1 x y
  have E3 := eval_pderiv_three_monomial h
  have n₁ : v (0, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₂ : v (1, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₃ : v (2, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₄ : v (1, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₅ : v (2, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₆ : v (0, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  obtain rfl : r = v (1, 0) * v (2, 1) * v (0, 2) / (v (0, 1) * v (1, 2) * v (2, 0)) :=
    eq_div_of_mul_eq (by simp [n₁, n₂, n₃]) hr
  obtain rfl : r' = v (0, 1) * v (1, 2) * v (2, 0) / (v (1, 0) * v (2, 1) * v (0, 2)) :=
    eq_div_of_mul_eq (by simp [n₄, n₅, n₆]) hr'
  simp only [halfPoly, rowOp, colOp, unpairOp, map_add, map_sub, map_mul,
    Derivation.leibniz, pderiv_C, pderiv_X, Fin.sum_univ_three, eval_X, eval_C, smul_eq_mul,
    Pi.single_apply, Prod.mk.injEq, map_one, d, E1, E2, E3, he, Fin.reduceEq, and_false,
    false_and, and_true, ite_false, ite_true, zero_mul, mul_zero, add_zero, zero_add, div_zero,
    Nat.cast_zero, sub_zero, mul_one, h₁, h₂, h₃, h₄, h₅, h₆, bracket]
  generalize eval v (monomial e 1) = V
  field_simp
  ring

theorem eval_halfPoly'_zero_one {v : Fin 3 × Fin 3 → ℂ}
    (hv : ∀ x, v x = 0 ↔ x.1 = x.2)
    {e : Fin 3 × Fin 3 →₀ ℕ} (he : ∀ I, e (I, I) = 0) (k : ℕ) (P' Q' : ℂ)
    {P Q x₁ x₂ x₃ y₁ y₂ y₃ r r' : ℂ} (h₁ : (e (0, 1) : ℂ) = x₁) (h₂ : (e (1, 2) : ℂ) = x₂)
    (h₃ : (e (2, 0) : ℂ) = x₃) (h₄ : (e (1, 0) : ℂ) = y₁) (h₅ : (e (2, 1) : ℂ) = y₂)
    (h₆ : (e (0, 2) : ℂ) = y₃)
    (hP : P = x₃ + y₁) (hQ : Q = x₁ + y₃ + k)
    (hr : r * (v (0, 1) * v (1, 2) * v (2, 0)) = v (1, 0) * v (2, 1) * v (0, 2))
    (hr' : r' * (v (1, 0) * v (2, 1) * v (0, 2)) = v (0, 1) * v (1, 2) * v (2, 0)) :
    eval v (halfPoly' k 0 1 P Q P' Q' (monomial e 1)) =
      ((P + 2) * (x₃ * y₂ - y₁ * (y₁ + x₂ + x₃ + k + 2)) +
        (Q - 1) * (x₁ * (x₁ + y₂ + y₃ + k + 2) - (x₂ * y₃ - k)) +
        Q * (P' - Q') + bracket x₁ x₂ x₃ y₁ y₂ y₃ r r') * eval v (monomial e 1) := by
  subst hP hQ
  have h : ∀ y, v y = 0 → e y = 0 := fun ⟨I, J⟩ hy ↦ by
    obtain rfl : I = J := (hv _).mp hy
    exact he I
  have d : ∀ I, v (I, I) = 0 := fun I ↦ (hv _).mpr rfl
  have E1 := fun x ↦ eval_pderiv_monomial v e 1 x (h x)
  have E2 := fun x y ↦ eval_pderiv_pderiv_monomial h 1 x y
  have E3 := eval_pderiv_three_monomial h
  have n₁ : v (0, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₂ : v (1, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₃ : v (2, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₄ : v (1, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₅ : v (2, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₆ : v (0, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  obtain rfl : r = v (1, 0) * v (2, 1) * v (0, 2) / (v (0, 1) * v (1, 2) * v (2, 0)) :=
    eq_div_of_mul_eq (by simp [n₁, n₂, n₃]) hr
  obtain rfl : r' = v (0, 1) * v (1, 2) * v (2, 0) / (v (1, 0) * v (2, 1) * v (0, 2)) :=
    eq_div_of_mul_eq (by simp [n₄, n₅, n₆]) hr'
  simp only [halfPoly', rowOp, colOp, unpairOp, map_add, map_sub, map_mul,
    Derivation.leibniz, pderiv_C, pderiv_X, Fin.sum_univ_three, eval_X, eval_C, smul_eq_mul,
    Pi.single_apply, Prod.mk.injEq, map_one, d, E1, E2, E3, he, Fin.reduceEq, and_false,
    false_and, and_true, ite_false, ite_true, zero_mul, mul_zero, add_zero, zero_add, div_zero,
    Nat.cast_zero, sub_zero, mul_one, h₁, h₂, h₃, h₄, h₅, h₆, bracket]
  generalize eval v (monomial e 1) = V
  field_simp
  ring

theorem eval_halfPoly'_one_zero {v : Fin 3 × Fin 3 → ℂ}
    (hv : ∀ x, v x = 0 ↔ x.1 = x.2)
    {e : Fin 3 × Fin 3 →₀ ℕ} (he : ∀ I, e (I, I) = 0) (k : ℕ) (P' Q' : ℂ)
    {P Q x₁ x₂ x₃ y₁ y₂ y₃ r r' : ℂ} (h₁ : (e (0, 1) : ℂ) = x₁) (h₂ : (e (1, 2) : ℂ) = x₂)
    (h₃ : (e (2, 0) : ℂ) = x₃) (h₄ : (e (1, 0) : ℂ) = y₁) (h₅ : (e (2, 1) : ℂ) = y₂)
    (h₆ : (e (0, 2) : ℂ) = y₃)
    (hP : P = x₁ + y₂) (hQ : Q = x₂ + y₁ + k)
    (hr : r * (v (0, 1) * v (1, 2) * v (2, 0)) = v (1, 0) * v (2, 1) * v (0, 2))
    (hr' : r' * (v (1, 0) * v (2, 1) * v (0, 2)) = v (0, 1) * v (1, 2) * v (2, 0)) :
    eval v (halfPoly' k 1 0 P Q P' Q' (monomial e 1)) =
      ((P + 2) * (x₃ * y₂ - x₁ * (x₁ + y₂ + y₃ + k + 2)) +
        (Q - 1) * (y₁ * (y₁ + x₂ + x₃ + k + 2) - (x₂ * y₃ - k)) +
        Q * (P' - Q') + bracket y₁ y₃ y₂ x₁ x₃ x₂ r' r) * eval v (monomial e 1) := by
  subst hP hQ
  have h : ∀ y, v y = 0 → e y = 0 := fun ⟨I, J⟩ hy ↦ by
    obtain rfl : I = J := (hv _).mp hy
    exact he I
  have d : ∀ I, v (I, I) = 0 := fun I ↦ (hv _).mpr rfl
  have E1 := fun x ↦ eval_pderiv_monomial v e 1 x (h x)
  have E2 := fun x y ↦ eval_pderiv_pderiv_monomial h 1 x y
  have E3 := eval_pderiv_three_monomial h
  have n₁ : v (0, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₂ : v (1, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₃ : v (2, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₄ : v (1, 0) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₅ : v (2, 1) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  have n₆ : v (0, 2) ≠ 0 := fun h ↦ absurd ((hv _).mp h) (by decide)
  obtain rfl : r = v (1, 0) * v (2, 1) * v (0, 2) / (v (0, 1) * v (1, 2) * v (2, 0)) :=
    eq_div_of_mul_eq (by simp [n₁, n₂, n₃]) hr
  obtain rfl : r' = v (0, 1) * v (1, 2) * v (2, 0) / (v (1, 0) * v (2, 1) * v (0, 2)) :=
    eq_div_of_mul_eq (by simp [n₄, n₅, n₆]) hr'
  simp only [halfPoly', rowOp, colOp, unpairOp, map_add, map_sub, map_mul,
    Derivation.leibniz, pderiv_C, pderiv_X, Fin.sum_univ_three, eval_X, eval_C, smul_eq_mul,
    Pi.single_apply, Prod.mk.injEq, map_one, d, E1, E2, E3, he, Fin.reduceEq, and_false,
    false_and, and_true, ite_false, ite_true, zero_mul, mul_zero, add_zero, zero_add, div_zero,
    Nat.cast_zero, sub_zero, mul_one, h₁, h₂, h₃, h₄, h₅, h₆, bracket]
  generalize eval v (monomial e 1) = V
  field_simp
  ring

/-! ### The action on a naive ket -/

/-- The exponents of the monomial of a ket with quanta of the species `s`. -/
def ketExponent (s : Bool) (n : Fin 3 → Fin 3 → ℕ) : Fin 3 × Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦
    if x.1 = x.2 then 0 else if s = false then n x.1 x.2 else n x.2 x.1

theorem ketExponent_apply (s : Bool) (n : Fin 3 → Fin 3 → ℕ) (I J : Fin 3) :
    ketExponent s n (I, J) = if I = J then 0 else if s = false then n I J else n J I := rfl

theorem pairFun_monomial_ketExponent (s : Bool) (t : ℕ) (n : Fin 3 → Fin 3 → ℕ) :
    pairFun s t (monomial (ketExponent s n) 1) = ketProduct n s t := by
  rw [pairFun_apply, pairEval, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_prod_type]
  cases s <;>
    simp [Fin.prod_univ_three, ketExponent_apply, ketProduct, pair_comm true] <;> ring

theorem eval_monomial_ketExponent (s : Bool) (n : Fin 3 → Fin 3 → ℕ) (v : Fin 3 × Fin 3 → ℂ) :
    eval v (monomial (ketExponent s n) 1) =
      if s = false then v (0, 1) ^ n 0 1 * v (1, 2) ^ n 1 2 * v (2, 0) ^ n 2 0 *
        v (1, 0) ^ n 1 0 * v (2, 1) ^ n 2 1 * v (0, 2) ^ n 0 2
      else v (1, 0) ^ n 0 1 * v (2, 1) ^ n 1 2 * v (0, 2) ^ n 2 0 *
        v (0, 1) ^ n 1 0 * v (1, 2) ^ n 2 1 * v (2, 0) ^ n 0 2 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  cases s <;> simp [Fin.prod_univ_three, ketExponent_apply] <;> ring

theorem mul_pow_pred {p q r u v w : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (a b c d e f : ℕ) :
    (a * b * c : ℂ) * (p ^ (a - 1) * q ^ (b - 1) * r ^ (c - 1) *
      u ^ (d + 1) * v ^ (e + 1) * w ^ (f + 1)) =
    (a * b * c : ℂ) * (u * v * w / (p * q * r)) *
      (p ^ a * q ^ b * r ^ c * u ^ d * v ^ e * w ^ f) := by
  rcases a with _ | a
  · simp
  rcases b with _ | b
  · simp
  rcases c with _ | c
  · simp
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

theorem sub_mem_traceIdeal_trans {p q r : Fock} (h₁ : p - q ∈ traceIdeal)
    (h₂ : q - r ∈ traceIdeal) : p - r ∈ traceIdeal := by
  simpa using add_mem h₁ h₂

/-- The combination of three monomials that the cubic operator makes of a monomial. -/
def threeTerm (s : Bool) (t a b c d e f : ℕ) : PairPoly :=
  C (diagonalCoefficient a b c d e f t : ℂ) * monomial (ketExponent s (quanta a b c d e f))
      (1 : ℂ) -
    C (4 * (a * b * c) : ℂ) *
      monomial (ketExponent s (quanta (a - 1) (b - 1) (c - 1) (d + 1) (e + 1) (f + 1))) (1 : ℂ) +
    C (4 * (d * e * f) : ℂ) *
      monomial (ketExponent s (quanta (a + 1) (b + 1) (c + 1) (d - 1) (e - 1) (f - 1))) (1 : ℂ)

theorem label_quanta (s : Bool) (t a b c d e f : ℕ) :
    label (quanta a b c d e f) s t (false, 0) = a + f + (if s = false then t else 0) ∧
    label (quanta a b c d e f) s t (false, 1) = b + d + (if s = false then t else 0) ∧
    label (quanta a b c d e f) s t (true, 0) = c + d + (if s = true then t else 0) ∧
    label (quanta a b c d e f) s t (true, 1) = a + e + (if s = true then t else 0) := by
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [label, he, quanta] <;> ring

theorem cubicField_ketProduct_sub_mem (s : Bool) (t a b c d e f : ℕ) :
    cubicField (ketProduct (quanta a b c d e f) s t) - pairFun s t (threeTerm s t a b c d e f) ∈
      traceIdeal := by
  have h1 := cubicField_sub_mem (isWeightedHomogeneous_ketProduct (quanta a b c d e f) s t)
  obtain ⟨l1, l2, l3, l4⟩ := label_quanta s t a b c d e f
  rw [l1, l2, l3, l4, ← pairFun_monomial_ketExponent] at h1
  rw [← pairFun_monomial_ketExponent]
  refine sub_mem_traceIdeal_trans h1 ?_
  have h2 : ∀ F, 2 * pairFun s t F = pairFun s t (C 2 * F) := fun F ↦ by
    rw [← C_mul_pairFun, map_ofNat]
  have he : ∀ I, ketExponent s (quanta a b c d e f) (I, I) = 0 := fun I ↦ by
    simp [ketExponent_apply]
  suffices H : ∀ v : Fin 3 × Fin 3 → ℂ, (∀ x, v x = 0 ↔ x.1 = x.2) →
      v (0, 1) ≠ 0 → v (1, 2) ≠ 0 → v (2, 0) ≠ 0 → v (1, 0) ≠ 0 → v (2, 1) ≠ 0 → v (0, 2) ≠ 0 →
      ∀ r r' : ℂ, r = v (1, 0) * v (2, 1) * v (0, 2) / (v (0, 1) * v (1, 2) * v (2, 0)) →
      r' = v (0, 1) * v (1, 2) * v (2, 0) / (v (1, 0) * v (2, 1) * v (0, 2)) →
      r * (v (0, 1) * v (1, 2) * v (2, 0)) = v (1, 0) * v (2, 1) * v (0, 2) →
      r' * (v (1, 0) * v (2, 1) * v (0, 2)) = v (0, 1) * v (1, 2) * v (2, 0) →
      eval v (C 2 * (if s = false then
        halfPoly t 0 1 (a + f + t) (c + d) (b + d + t) (a + e) (monomial (ketExponent s
            (quanta a b c d e f)) 1) -
          halfPoly t 1 0 (b + d + t) (a + e) (a + f + t) (c + d) (monomial (ketExponent s
            (quanta a b c d e f)) 1)
        else halfPoly' t 0 1 (a + f) (c + d + t) (b + d) (a + e + t) (monomial (ketExponent s
            (quanta a b c d e f)) 1) -
          halfPoly' t 1 0 (b + d) (a + e + t) (a + f) (c + d + t) (monomial (ketExponent s
            (quanta a b c d e f)) 1)) - threeTerm s t a b c d e f) = 0 by
    have h3 := pairFun_mem_traceIdeal s t (fun v hv ↦ H v hv
      (fun h ↦ absurd ((hv _).mp h) (by decide)) (fun h ↦ absurd ((hv _).mp h) (by decide))
      (fun h ↦ absurd ((hv _).mp h) (by decide)) (fun h ↦ absurd ((hv _).mp h) (by decide))
      (fun h ↦ absurd ((hv _).mp h) (by decide)) (fun h ↦ absurd ((hv _).mp h) (by decide))
      _ _ rfl rfl
      (div_mul_cancel₀ _ (by simp [hv])) (div_mul_cancel₀ _ (by simp [hv])))
    rw [map_sub, ← h2] at h3
    convert h3 using 3
    cases s
    · simp [halfCubic_pairFun_false, map_sub]
    · simp [halfCubic_pairFun_true, map_sub]
  intro v hv n₁ n₂ n₃ n₄ n₅ n₆ r r' er er' hr hr'
  cases s
  · have k1 := mul_pow_pred (u := v (1, 0)) (v := v (2, 1)) (w := v (0, 2)) n₁ n₂ n₃ a b c d e f
    have k2 := mul_pow_pred (u := v (0, 1)) (v := v (1, 2)) (w := v (2, 0)) n₄ n₅ n₆ d e f a b c
    rw [← er] at k1
    rw [← er'] at k2
    simp only [threeTerm, map_sub, map_add, map_mul, eval_C, ite_true]
    rw [eval_halfPoly_zero_one hv he t _ _ (x₁ := a) (x₂ := b) (x₃ := c) (y₁ := d) (y₂ := e)
        (y₃ := f) rfl rfl rfl rfl rfl rfl rfl rfl hr hr',
      eval_halfPoly_one_zero hv he t _ _ (x₁ := a) (x₂ := b) (x₃ := c) (y₁ := d) (y₂ := e)
        (y₃ := f) rfl rfl rfl rfl rfl rfl rfl rfl hr hr']
    simp only [eval_monomial_ketExponent, ite_true]
    simp only [quanta, Matrix.of_apply, Matrix.cons_val, bracket, diagonalCoefficient]
    linear_combination 4 * k1 - 4 * k2
  · have k1 := mul_pow_pred (u := v (0, 1)) (v := v (1, 2)) (w := v (2, 0)) n₄ n₅ n₆ a b c d e f
    have k2 := mul_pow_pred (u := v (1, 0)) (v := v (2, 1)) (w := v (0, 2)) n₁ n₂ n₃ d e f a b c
    rw [← er'] at k1
    rw [← er] at k2
    simp only [threeTerm, map_sub, map_add, map_mul, eval_C, Bool.true_eq_false, ite_false]
    rw [eval_halfPoly'_zero_one hv he t _ _ (x₁ := d) (x₂ := e) (x₃ := f) (y₁ := a) (y₂ := b)
        (y₃ := c) rfl rfl rfl rfl rfl rfl (by ring) (by ring) hr hr',
      eval_halfPoly'_one_zero hv he t _ _ (x₁ := d) (x₂ := e) (x₃ := f) (y₁ := a) (y₂ := b)
        (y₃ := c) rfl rfl rfl rfl rfl rfl (by ring) (by ring) hr hr']
    simp only [eval_monomial_ketExponent, Bool.true_eq_false, ite_false]
    simp only [quanta, Matrix.of_apply, Matrix.cons_val, bracket, diagonalCoefficient]
    linear_combination 4 * k1 - 4 * k2

/-- **The three-term action of the cubic operator on the naive kets.** The quanta are, in this
order, `ℓ₁₂, ℓ₂₃, ℓ₃₁, ℓ₂₁, ℓ₃₂, ℓ₁₃`; a neighbour with a negative number of quanta has the
coefficient zero. -/
theorem cubicOperator_ket (s : Bool) (t a b c d e f : ℕ) :
    cubicOperator (ket (quanta a b c d e f) s t) =
      diagonalCoefficient a b c d e f t • ket (quanta a b c d e f) s t -
        (4 * (a * b * c) : ℂ) • ket (quanta (a - 1) (b - 1) (c - 1) (d + 1) (e + 1) (f + 1)) s t +
        (4 * (d * e * f) : ℂ) •
          ket (quanta (a + 1) (b + 1) (c + 1) (d - 1) (e - 1) (f - 1)) s t := by
  have hh := fun n ↦ ket_mem_harmonic n s t
  have hs := fun n ↦ ket_sub_mem n s t
  rw [cubicOperator_eq (hh _)]
  refine eq_of_sub_mem (cubicField_mem_harmonic (hh _)) (add_mem (sub_mem
    (Submodule.smul_mem _ _ (hh _)) (Submodule.smul_mem _ _ (hh _)))
    (Submodule.smul_mem _ _ (hh _))) ?_
  have h1 := cubicField_mem_traceIdeal (hs (quanta a b c d e f))
  rw [cubicField_sub] at h1
  have h2 := cubicField_ketProduct_sub_mem s t a b c d e f
  rw [threeTerm, map_add, map_sub] at h2
  simp only [← C_mul_pairFun, pairFun_monomial_ketExponent] at h2
  have h3 := add_mem (sub_mem
    (Ideal.mul_mem_left _ (C (diagonalCoefficient a b c d e f t)) (hs (quanta a b c d e f)))
    (Ideal.mul_mem_left _ (C (4 * (a * b * c) : ℂ))
      (hs (quanta (a - 1) (b - 1) (c - 1) (d + 1) (e + 1) (f + 1)))))
    (Ideal.mul_mem_left _ (C (4 * (d * e * f) : ℂ))
      (hs (quanta (a + 1) (b + 1) (c + 1) (d - 1) (e - 1) (f - 1))))
  have h4 := sub_mem (add_mem h1 h2) h3
  simp only [smul_eq_C_mul]
  convert h4 using 1
  ring

end SU3Vertex

end LGT
