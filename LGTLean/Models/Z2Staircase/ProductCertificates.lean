/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSitesCertificates

/-!
# Four sites: certificates for the product state

For `L = 4` sites and `H₀ = J_a (A - f X)` with `f = J_f / J_a` this file decomposes the staggered
product state into two states of energy zero and a vector in the range of `H₀`, and gives the first
order of the error with `c₁ + c₂ = 0` and `c₃ = c₄` on the two states. The identities have the form
```
Σ_m p_m(f) T_m v_m(f) = (A - f X) u(f)
```
with polynomials `p_m`, `v_m`, `u` with integer coefficients, where `T_m` is the identity or one of
the two parts of the error. The kernel compares the coefficients on the `256` configurations
(`LGT.Z2Staircase.IsLinCert`). The vectors were found by linear algebra over the field of rational
functions of `f`.

The consequences are in `LGTLean/Models/Z2Staircase/ProductState.lean`.

## Main definitions

* `LGT.Z2Staircase.PolyWave`, `LGT.Z2Staircase.evalWave`, `LGT.Z2Staircase.IsLinCert`.

## Main results

* `LGT.Z2Staircase.IsLinCert.eq`.
-/

open Finset ManyBody Matrix

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

/-! ### Polynomials as lists of coefficients -/

/-- A polynomial in `f` whose coefficients are wave functions given by lists as in `orbitN`. -/
abbrev PolyWave : Type := List (List (ℕ × ℤ))

/-- The sum of two polynomials. -/
def addPoly : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addPoly p q

/-- The product of two polynomials. -/
def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addPoly (q.map fun b ↦ a * b) (0 :: mulPoly p q)

/-- The value of a polynomial. -/
def evalPoly (f : ℝ) : List ℤ → ℂ
  | [] => 0
  | a :: p => a + f * evalPoly f p

theorem evalPoly_addPoly (f : ℝ) : ∀ p q : List ℤ,
    evalPoly f (addPoly p q) = evalPoly f p + evalPoly f q
  | [], q => by simp [addPoly, evalPoly]
  | a :: p, [] => by simp [addPoly, evalPoly]
  | a :: p, b :: q => by
    simp only [addPoly, evalPoly, evalPoly_addPoly f p q]
    push_cast
    ring

theorem evalPoly_map_mul (f : ℝ) (a : ℤ) : ∀ q : List ℤ,
    evalPoly f (q.map fun b ↦ a * b) = a * evalPoly f q
  | [] => by simp [evalPoly]
  | b :: q => by
    simp only [List.map_cons, evalPoly, evalPoly_map_mul f a q]
    push_cast
    ring

theorem evalPoly_mulPoly (f : ℝ) : ∀ p q : List ℤ,
    evalPoly f (mulPoly p q) = evalPoly f p * evalPoly f q
  | [], q => by simp [mulPoly, evalPoly]
  | a :: p, q => by
    simp only [mulPoly, evalPoly, evalPoly_addPoly, evalPoly_map_mul, evalPoly_mulPoly f p q]
    push_cast
    ring

theorem evalPoly_eq_zero (f : ℝ) : ∀ p : List ℤ, (∀ a ∈ p, a = 0) → evalPoly f p = 0
  | [], _ => rfl
  | a :: p, h => by
    rw [evalPoly, evalPoly_eq_zero f p fun b hb ↦ h b (List.mem_cons_of_mem _ hb),
      h a List.mem_cons_self]
    simp

/-! ### The certificates -/

/-- The identity and the parts `E₀ - E₁`, `E₂ + E₃` of the error, on wave functions of the code. -/
def partN : Fin 3 → (ℕ → ℤ) → ℕ → ℤ
  | 0 => fun G ↦ G
  | 1 => fun G n ↦ errorN 0 G n - errorN 1 G n
  | 2 => fun G n ↦ errorN 2 G n + errorN 3 G n

/-- The coefficients of `T v(f)` at the code `n`, for the operator `T` with the number `o`. -/
def partCoeffs (σ : ℤ) (o : Fin 3) (v : PolyWave) (n : ℕ) : List ℤ :=
  v.map fun r ↦ partN o (orbitN σ r) n

/-- The coefficients of `(A - f X) u(f)` at the code `n`. -/
def energyCoeffs (σ : ℤ) (u : PolyWave) (n : ℕ) : List ℤ :=
  addPoly (u.map fun r ↦ hopN (orbitN σ r) n) (0 :: u.map fun r ↦ -fieldN (orbitN σ r) n)

/-- The coefficients of `Σ_m p_m(f) T_m v_m(f)` at the code `n`. -/
def sumCoeffs (σ : ℤ) (n : ℕ) : List (Fin 3 × List ℤ × PolyWave) → List ℤ
  | [] => []
  | t :: l => addPoly (mulPoly t.2.1 (partCoeffs σ t.1 t.2.2 n)) (sumCoeffs σ n l)

/-- The identity `Σ_m p_m(f) T_m v_m(f) = (A - f X) u(f)`. -/
def IsLinCert (σ : ℤ) (l : List (Fin 3 × List ℤ × PolyWave)) (u : PolyWave) : Prop :=
  ∀ n < 256, ∀ a ∈ addPoly (sumCoeffs σ n l) ((energyCoeffs σ u n).map fun b ↦ -1 * b), a = 0

instance (σ : ℤ) (l : List (Fin 3 × List ℤ × PolyWave)) (u : PolyWave) :
    Decidable (IsLinCert σ l u) :=
  Nat.decidableBallLT 256 _

/-! ### Evaluation -/

/-- The wave function `T v(f)`, for the operator `T` with the number `o`. -/
def evalPart (f : ℝ) (σ : ℤ) (o : Fin 3) (v : PolyWave) : Config 4 → ℂ := fun a ↦
  evalPoly f (partCoeffs σ o v (code a))

/-- The wave function `v(f)`. -/
def evalWave (f : ℝ) (σ : ℤ) (v : PolyWave) : Config 4 → ℂ := evalPart f σ 0 v

theorem evalWave_cons (f : ℝ) (σ : ℤ) (r : List (ℕ × ℤ)) (v : PolyWave) :
    evalWave f σ (r :: v) = toC (orbitSum σ r) + (f : ℂ) • evalWave f σ v := rfl

theorem evalWave_nil (f : ℝ) (σ : ℤ) : evalWave f σ [] = 0 := rfl

theorem hamiltonian_mulVec_evalWave (Ja f : ℝ) (σ : ℤ) (a : Config 4) : ∀ u : PolyWave,
    (hamiltonian 4 Ja (Ja * f) *ᵥ evalWave f σ u) a =
      Ja * evalPoly f (energyCoeffs σ u (code a))
  | [] => by simp [evalWave_nil, energyCoeffs, addPoly, evalPoly]
  | r :: u => by
    have h := hamiltonian_mulVec_evalWave Ja f σ a u
    simp only [energyCoeffs, evalPoly_addPoly, evalPoly] at h
    rw [evalWave_cons, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, h, hamiltonian_mulVec,
      orbitSum, hopAct_code, fieldAct_code]
    simp only [energyCoeffs, evalPoly_addPoly, evalPoly, List.map_cons, smul_eq_mul]
    push_cast
    ring

/-- The error with `c₁ + c₂ = 0` and `c₃ = c₄`. -/
theorem errorTerm_mulVec_evalWave (c₁ c f : ℝ) (σ : ℤ) : ∀ v : PolyWave,
    errorTerm 4 c₁ (-c₁) c c *ᵥ evalWave f σ v =
      (c₁ / 2 : ℂ) • evalPart f σ 1 v + (c : ℂ) • evalPart f σ 2 v
  | [] => by
    funext a
    simp [evalWave_nil, evalPart, partCoeffs, evalPoly]
  | r :: v => by
    funext a
    rw [evalWave_cons, mulVec_add, mulVec_smul, errorTerm_mulVec_evalWave c₁ c f σ v, Pi.add_apply,
      errorTerm_mulVec, orbitSum, errorAct_code, errorAct_code, errorAct_code, errorAct_code]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evalPart, partCoeffs, List.map_cons,
      evalPoly, partN]
    push_cast
    ring

/-- The sum `Σ_m p_m(f) T_m v_m(f)`. -/
def sumWave (f : ℝ) (σ : ℤ) : List (Fin 3 × List ℤ × PolyWave) → Config 4 → ℂ
  | [] => 0
  | t :: l => evalPoly f t.2.1 • evalPart f σ t.1 t.2.2 + sumWave f σ l

theorem sumWave_apply (f : ℝ) (σ : ℤ) (a : Config 4) :
    ∀ l, sumWave f σ l a = evalPoly f (sumCoeffs σ (code a) l)
  | [] => rfl
  | t :: l => by
    rw [sumWave, Pi.add_apply, sumWave_apply f σ a l, sumCoeffs, evalPoly_addPoly, evalPoly_mulPoly]
    rfl

/-- **The meaning of a certificate**: `J_a Σ_m p_m(f) T_m v_m(f) = H₀ u(f)`. -/
theorem IsLinCert.eq {σ : ℤ} {l : List (Fin 3 × List ℤ × PolyWave)} {u : PolyWave}
    (h : IsLinCert σ l u) (Ja f : ℝ) :
    (Ja : ℂ) • sumWave f σ l = hamiltonian 4 Ja (Ja * f) *ᵥ evalWave f σ u := by
  funext a
  have h1 := evalPoly_eq_zero f _ (h (code a) (code_lt a))
  rw [evalPoly_addPoly, evalPoly_map_mul] at h1
  rw [Pi.smul_apply, sumWave_apply, hamiltonian_mulVec_evalWave, smul_eq_mul]
  push_cast at h1
  linear_combination (Ja : ℂ) * h1

/-! ### The vectors -/

set_option maxRecDepth 4000

/-- The combination of `initialVec` and its translate with the momentum `0`. -/
def plusX : PolyWave :=
  [[(199, -1), (205, 1), (194, 1), (200, -1)], [(165, -1), (170, 1)]]

/-- The combination of the second state of energy zero and its translate. -/
def plusW : PolyWave :=
  [[(175, -1), (165, 1), (170, 1), (160, -1)], [(199, -2), (205, -2), (194, 2), (200, 2)],
    [(165, -2), (170, -2)]]

/-- Twice the combination of the product state and its translate. -/
def plusPsi : PolyWave :=
  [[(165, 1)]]

/-- The resonant partner of `plusW`, up to a factor. -/
def plusA : PolyWave :=
  [[(167, -1), (171, 1), (161, 1), (162, -1)], [(195, -1), (201, 1), (198, -1), (204, 1)]]

theorem isLinCert_plusX0 : IsLinCert 1 [] plusX := by
  decide +kernel

theorem isLinCert_plusW0 : IsLinCert 1 [] plusW := by
  decide +kernel

theorem isLinCert_plusA0 : IsLinCert 1 [] plusA := by
  decide +kernel

/-- The dressing of the certificate below. -/
def plusW1U : PolyWave :=
  [[], [(199, 4), (205, -4), (194, -4), (200, 4)]]

theorem isLinCert_plusW1U : IsLinCert 1 [(1, [1], plusW)] plusW1U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def plusW2U : PolyWave :=
  [[], [], [], [(167, 2), (171, -2), (161, 2), (162, -2)]]

theorem isLinCert_plusW2U : IsLinCert 1 [(2, [1, 0, 1], plusW), (0, [0, 0, -4],
    plusA)] plusW2U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def plusA1U : PolyWave :=
  [[(207, 2), (195, -2), (201, -2), (192, 2)], [(167, 2), (171, 2), (161, -2), (162, -2)]]

theorem isLinCert_plusA1U : IsLinCert 1 [(1, [0, 1], plusA)] plusA1U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def plusA2U : PolyWave :=
  [[(199, -1), (203, 1), (205, -1), (193, 1), (206, 1), (194, -1), (196, 1), (200, -1)],
    [(175, -1), (160, 1)], [(199, -1), (205, -1), (194, -1), (200, -1)], [(175, 1), (160, -1)],
    [(203, 2), (193, 2), (206, 2), (196, 2)]]

theorem isLinCert_plusA2U : IsLinCert 1 [(2, [1, 0, 0, 0, 2], plusA), (0, [0, 0, -2],
    plusW)] plusA2U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def plusPsiRU : PolyWave :=
  [[(199, 3), (205, -1), (194, 3), (200, -1)], [(175, 3), (160, -3)], [(199, 5), (205, 5),
    (194, 5), (200, 5)], [(175, 3), (160, -3)], [(199, 8), (194, 8)]]

theorem isLinCert_plusPsiRU : IsLinCert 1 [(0, [8, 0, 8, 0, 16, 0, 16], plusPsi),
    (0, [0, 4, 0, 0, 0, 8], plusX), (0, [-2, 0, 2, 0, 4], plusW)] plusPsiRU := by
  decide +kernel

/-- The combination of `initialVec` and its translate with the momentum `π`. -/
def minusX : PolyWave :=
  [[(199, -1), (205, -1), (194, -1), (200, -1)], [(165, -1), (170, 1)]]

/-- The combination of the second state of energy zero and its translate. -/
def minusW : PolyWave :=
  [[(175, 1), (165, 1), (170, 1), (160, 1)], [(199, -2), (205, 2), (194, -2), (200, 2)],
    [(165, -2), (170, -2)]]

/-- Twice the combination of the product state and its translate. -/
def minusPsi : PolyWave :=
  [[(165, 1)]]

theorem isLinCert_minusX0 : IsLinCert (-1) [] minusX := by
  decide +kernel

theorem isLinCert_minusW0 : IsLinCert (-1) [] minusW := by
  decide +kernel

/-- The dressing of the certificate below. -/
def minusW1U : PolyWave :=
  [[], [(199, 4), (205, 4), (194, 4), (200, 4)]]

theorem isLinCert_minusW1U : IsLinCert (-1) [(1, [1], minusW)] minusW1U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def minusW2U : PolyWave :=
  [[(207, 2), (195, -2), (201, -2), (192, 2)], [(167, 2), (171, -2), (161, 2), (162, -2)]]

theorem isLinCert_minusW2U : IsLinCert (-1) [(2, [1], minusW)] minusW2U := by
  decide +kernel

/-- The dressing of the certificate below. -/
def minusPsiRU : PolyWave :=
  [[(199, 3), (205, 1), (194, -3), (200, -1)], [(175, -3), (160, 3)], [(199, 5), (205, -5),
    (194, -5), (200, 5)], [(175, -3), (160, 3)], [(199, 8), (194, -8)]]

theorem isLinCert_minusPsiRU : IsLinCert (-1) [(0, [8, 0, 8, 0, 16, 0, 16], minusPsi),
    (0, [0, 4, 0, 0, 0, 8], minusX), (0, [-2, 0, 2, 0, 4], minusW)] minusPsiRU := by
  decide +kernel


end Z2Staircase

end LGT

end
