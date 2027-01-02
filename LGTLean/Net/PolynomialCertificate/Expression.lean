/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.CoefficientTest
import Mathlib.Tactic.Ring

/-!
# Splitting a polynomial expression into two natural polynomials

Subtraction exchanges the two parts of the subtrahend. The degree
calculation follows the expression tree without expanding the products.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

/-- Expressions over the integers, built without division. -/
inductive Expr (k : ℕ) where
  | lit (n : ℕ)
  | var (i : Fin k)
  | plus (a b : Expr k)
  | minus (a b : Expr k)
  | times (a b : Expr k)

namespace Expr

variable {k : ℕ}

instance : One (Expr k) := ⟨.lit 1⟩
instance : OfNat (Expr k) (nat_lit 2) := ⟨.lit 2⟩
instance : Add (Expr k) := ⟨.plus⟩
instance : Sub (Expr k) := ⟨.minus⟩
instance : Mul (Expr k) := ⟨.times⟩

def degree : Expr k → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .plus a b | .minus a b => max a.degree b.degree
  | .times a b => a.degree + b.degree

def value {R : Type*} [CommRing R] (x : Fin k → R) : Expr k → R
  | .lit n => n
  | .var i => x i
  | .plus a b => value x a + value x b
  | .minus a b => value x a - value x b
  | .times a b => value x a * value x b

def parts {R : Type*} [CommSemiring R] (x : Fin k → R) : Expr k → R × R
  | .lit n => (n, 0)
  | .var i => (x i, 0)
  | .plus a b => ((parts x a).1 + (parts x b).1, (parts x a).2 + (parts x b).2)
  | .minus a b => ((parts x a).1 + (parts x b).2, (parts x a).2 + (parts x b).1)
  | .times a b =>
    let u := parts x a
    let v := parts x b
    (u.1 * v.1 + u.2 * v.2, u.2 * v.1 + u.1 * v.2)

def polys (e : Expr k) : MvPolynomial (Fin k) ℕ × MvPolynomial (Fin k) ℕ :=
  e.parts X

theorem degree_polys (e : Expr k) :
    e.polys.1.totalDegree ≤ e.degree ∧ e.polys.2.totalDegree ≤ e.degree := by
  unfold polys
  induction e with
  | lit n =>
    have hn : (n : MvPolynomial (Fin k) ℕ) = C n := (map_natCast C n).symm
    simp only [parts, degree, hn, totalDegree_zero, totalDegree_C, le_refl, and_self]
  | var i => simp [parts, degree]
  | plus a b ha hb =>
    exact ⟨(totalDegree_add _ _).trans (max_le_max ha.1 hb.1),
      (totalDegree_add _ _).trans (max_le_max ha.2 hb.2)⟩
  | minus a b ha hb =>
    exact ⟨(totalDegree_add _ _).trans (max_le_max ha.1 hb.2),
      (totalDegree_add _ _).trans (max_le_max ha.2 hb.1)⟩
  | times a b ha hb =>
    have hprod {u v : MvPolynomial (Fin k) ℕ} (hu : u.totalDegree ≤ a.degree)
        (hv : v.totalDegree ≤ b.degree) : (u * v).totalDegree ≤ a.degree + b.degree :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hu hv)
    exact ⟨(totalDegree_add _ _).trans (max_le (hprod ha.1 hb.1) (hprod ha.2 hb.2)),
      (totalDegree_add _ _).trans (max_le (hprod ha.2 hb.1) (hprod ha.1 hb.2))⟩

theorem parts_eq (x : Fin k → ℕ) (e : Expr k) :
    (eval x e.polys.1, eval x e.polys.2) = e.parts x := by
  unfold polys
  induction e with
  | lit n => simp [parts]
  | var i => simp [parts]
  | plus a b ha hb | minus a b ha hb | times a b ha hb =>
    simp only [parts, map_mul, map_add, ← ha, ← hb]

theorem value_eq {R : Type*} [CommRing R] (x : Fin k → R) (e : Expr k) :
    e.value x = eval₂ (Nat.castRingHom R) x e.polys.1 -
      eval₂ (Nat.castRingHom R) x e.polys.2 := by
  unfold polys
  induction e with
  | lit n => simp [value, parts]
  | var i => simp [value, parts]
  | plus a b ha hb | minus a b ha hb | times a b ha hb =>
    simp only [value, parts, ha, hb, eval₂_add, eval₂_mul]
    ring

end Expr

end ManyBody.PolynomialCertificate

end
