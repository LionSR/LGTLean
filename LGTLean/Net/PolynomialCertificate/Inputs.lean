/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.Repacking

/-!
# Certification of input factors

A polynomial with subtractions is checked once for coefficientwise
nonnegativity on a small grid. Subsequent computations can treat it
as a single polynomial over the naturals.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

theorem exists_difference (hc : ∀ x, M.coeff x ≤ P.coeff x) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ P.totalDegree ∧ P = T + M := by
  let T := ∑ x ∈ P.support, monomial x (P.coeff x - M.coeff x)
  have ht (x) : T.coeff x = P.coeff x - M.coeff x := by
    simp only [T,coeff_sum,coeff_monomial]
    rw [sum_eq_single x]
    · simp
    · exact fun m _ hx ↦ by simp [Ne.symm hx]
    · intro hx
      simp [notMem_support_iff.mp hx]
  refine ⟨T,totalDegree_le_of_support_subset ?_,?_⟩
  · intro x hx
    by_contra hn
    rw [mem_support_iff,ht,notMem_support_iff.mp hn] at hx
    simp at hx
  · ext x
    change P.coeff x = T.coeff x + M.coeff x
    rw [ht,Nat.sub_add_cancel (hc x)]

/-- Weights and a maximum for a single coefficient check. -/
structure Grid (n : ℕ) where
  w : Fin n → ℕ
  top : ℕ
  degree : ℕ
  height : ℕ

namespace Grid

/-- Check separation and the given upper bound for the weights. -/
def good (g : Grid n) : Bool :=
  clear (List.ofFn g.w) g.degree && (List.ofFn g.w).all (· ≤ g.top)

/-- Check the degree and the unsigned word sizes before comparing. -/
def input (g : Grid n) (e : Expr n) : Bool :=
  let f := e.parts (fun _ ↦ 1)
  let u := e.parts (point g.w (2 ^ (g.height + 1)))
  decide (e.degree ≤ g.degree) && decide (f.1 < 2 ^ g.height) &&
    decide (f.2 < 2 ^ g.height) &&
      compareSlots g.height (g.degree * g.top + 1) u.1 u.2

variable {g : Grid n} {e : Expr n}

theorem bound (hg : g.good = true) (i : Fin n) : g.w i ≤ g.top := by
  simp only [good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  exact hg.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem separates (hg : g.good = true) : Separates g.w g.degree :=
  separates_of_clear (by rw [good,Bool.and_eq_true] at hg; exact hg.1)

theorem difference (hg : g.good = true) (hc : g.input e = true) :
    ∃ T : MvPolynomial (Fin n) ℕ, T.totalDegree ≤ e.degree ∧
      eval (fun _ ↦ 1) T < 2 ^ g.height ∧ e.polys.1 = T + e.polys.2 := by
  simp only [input,Bool.and_eq_true,decide_eq_true_eq,← Expr.parts_eq] at hc
  obtain ⟨⟨⟨hd,h₁⟩,h₂⟩,h₃⟩ := hc
  have he := e.degree_polys
  obtain ⟨T,hT,hu⟩ := exists_difference (coeff_le_of_compare (separates hg)
    (loc_bound (bound hg)) (he.1.trans hd) (he.2.trans hd) h₁ h₂ h₃)
  rw [hu,map_add] at h₁
  exact ⟨T,hT.trans he.1,lt_of_le_of_lt (Nat.le_add_right _ _) h₁,hu⟩

theorem nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hg : g.good = true) (hc : g.input e = true) (z : Fin n → R) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ e.value z := by
  obtain ⟨T,_,_,hu⟩ := difference hg hc
  rw [Expr.value_eq,sub_nonneg]
  apply eval_le_of_coeff_le hz
  intro m
  rw [hu]
  exact Nat.le_add_left (e.polys.2.coeff m) (T.coeff m)

theorem pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hg : g.good = true) (hc : g.input (e.minus 1) = true) (z : Fin n → R)
    (hz : ∀ i, 0 ≤ z i) : 0 < e.value z := by
  have he := nonneg hg hc z hz
  change 0 ≤ e.value z - ((1 : ℕ) : R) at he
  rw [Nat.cast_one,sub_nonneg] at he
  exact one_pos.trans_le he

end Grid

end ManyBody.PolynomialCertificate

end
