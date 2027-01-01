/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RectangleExpansion
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The average of a trace of a product with a homogeneous polynomial

For independent elements `g 0, …, g (n-1)` of `SU(2)` and a homogeneous polynomial `p` of degree
`n` in their matrix entries, the average of `∏ i, (g i) (u i) (v i)` with `p(g)` contains only the
part of `p` that is linear in every `g i`. This part is an alternating sum of the values of `p` at
matrices that are zero or matrix units (`LGT.EntryAverage.integral_prod_entry_mul_eval`), so for a
polynomial with integer coefficients the average is a finite computation with integers.

## Main results

* `LGT.EntryAverage.integral_entry_mul_entry` — `∫ g_{uv} g_{cd} dg`.
* `LGT.EntryAverage.integral_prod_entry_mul_eval` — the average with a polynomial.
-/

open Finset Matrix MeasureTheory

noncomputable section

namespace LGT

namespace EntryAverage

open RectangleAverage RectangleExpansion SU2Half SU2Irreps PlaquetteExpansion FermionicPEPS.SU2
  FermionicPEPS.GaugedSU2

/-- The sign `ε_{u, 1-u}`, up to a common factor. -/
def entrySign (u : Fin 2) : ℤ :=
  if u = 0 then 1 else -1

theorem integral_entry_mul_entry (u v c d : Fin 2) :
    ∫ g, doublet g u v * doublet g c d ∂haarSU2 =
      1 / 2 * (entrySign u * entrySign v : ℂ) * if (c, d) = (u.rev, v.rev) then 1 else 0 := by
  have h := integral_trace_mul_trace (single v u 1) (single d c 1)
  simp only [trace_mul_single, MulOpposite.op_one, one_smul] at h
  rw [h]
  fin_cases u <;> fin_cases v <;> fin_cases c <;> fin_cases d <;>
    simp [adjugate_fin_two, entrySign, single]

theorem integral_entry (u v : Fin 2) : ∫ g, doublet g u v ∂haarSU2 = 0 := by
  have h := integral_mul_left_eq_self (μ := haarSU2) (fun g ↦ doublet g u v) minusOne
  simp only [map_mul, doublet_minusOne, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply,
    integral_neg] at h
  exact self_eq_neg.mp h.symm

variable {n : ℕ}

/-- The entries of `n` group elements. -/
abbrev Entry (n : ℕ) : Type :=
  Fin n × Fin 2 × Fin 2

/-- The matrix units `(u i, v i)` for `i ∈ S`, and zero for the others. -/
def unitPoint (R : Type*) [Zero R] [One R] (u v : Fin n → Fin 2) (S : Finset (Fin n)) :
    Entry n → R :=
  fun s ↦ if s.1 ∈ S ∧ s.2 = ((u s.1).rev, (v s.1).rev) then 1 else 0

/-- One group element: the average of an entry with a monomial of degree at most one. -/
theorem integral_entry_mul_prod (u v : Fin 2) (m : Fin 2 × Fin 2 → ℕ) (hm : ∑ s, m s ≤ 1) :
    ∫ g, doublet g u v * ∏ s : Fin 2 × Fin 2, doublet g s.1 s.2 ^ m s ∂haarSU2 =
      1 / 2 * (entrySign u * entrySign v : ℂ) *
        (∏ s : Fin 2 × Fin 2, (if s = (u.rev, v.rev) then 1 else 0) ^ m s -
          ∏ s : Fin 2 × Fin 2, 0 ^ m s) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h | h
  · have h0 : ∀ s, m s = 0 := fun s ↦ (sum_eq_zero_iff.mp h) s (mem_univ s)
    simp [h0, integral_entry]
  · obtain ⟨s, hs⟩ : ∃ s, m = Pi.single s 1 := by
      obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
      refine ⟨s, funext fun t ↦ ?_⟩
      rw [← add_sum_erase _ _ (mem_univ s)] at h
      by_cases ht : t = s
      · subst ht
        rw [Pi.single_eq_same]
        lia
      · rw [Pi.single_eq_of_ne ht]
        exact (sum_eq_zero_iff.mp (by lia : ∑ x ∈ univ.erase s, m x = 0)) t
          (mem_erase.mpr ⟨ht, mem_univ t⟩)
    have h1 : ∀ f : Fin 2 × Fin 2 → ℂ, ∏ t, f t ^ m t = f s := fun f ↦ by
      rw [prod_eq_single s (fun t _ ht ↦ by rw [hs, Pi.single_eq_of_ne ht, pow_zero])
        (fun h ↦ absurd (mem_univ s) h), hs, Pi.single_eq_same, pow_one]
    simp only [h1 fun s ↦ doublet _ s.1 s.2, h1 fun s ↦ if s = (u.rev, v.rev) then 1 else 0,
      h1 fun _ ↦ 0, sub_zero]
    exact integral_entry_mul_entry u v s.1 s.2

/-- **The average with a homogeneous polynomial** of degree `n` in the entries of `n` group
elements. -/
theorem integral_prod_entry_mul_eval {p : MvPolynomial (Entry n) ℂ} (hp : p.IsHomogeneous n)
    (u v : Fin n → Fin 2) :
    ∫ g : Fin n → SU2, (∏ i, doublet (g i) (u i) (v i)) *
        MvPolynomial.eval (fun s ↦ doublet (g s.1) s.2.1 s.2.2) p ∂Measure.pi (fun _ ↦ haarSU2) =
      (1 / 2) ^ n * (∏ i, (entrySign (u i) * entrySign (v i) : ℂ)) *
        ∑ S : Finset (Fin n), (-1) ^ (n - S.card) * MvPolynomial.eval (unitPoint ℂ u v S) p := by
  have hmono : ∀ m ∈ p.support,
      ∫ g : Fin n → SU2, (∏ i, doublet (g i) (u i) (v i)) *
        ∏ s : Entry n, doublet (g s.1) s.2.1 s.2.2 ^ m s ∂Measure.pi (fun _ ↦ haarSU2) =
      (1 / 2) ^ n * (∏ i, (entrySign (u i) * entrySign (v i) : ℂ)) *
        ∑ S : Finset (Fin n), (-1) ^ (n - S.card) * ∏ s, unitPoint ℂ u v S s ^ m s := by
    intro m hm
    have hdeg : ∑ i, ∑ s, m (i, s) = n := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
      rw [← Fintype.sum_prod_type']
      simpa using this
    have h1 : ∀ g : Fin n → SU2, (∏ i, doublet (g i) (u i) (v i)) *
        ∏ s : Entry n, doublet (g s.1) s.2.1 s.2.2 ^ m s =
          ∏ i, (doublet (g i) (u i) (v i) *
            ∏ s : Fin 2 × Fin 2, doublet (g i) s.1 s.2 ^ m (i, s)) := fun g ↦ by
      rw [Fintype.prod_prod_type, ← prod_mul_distrib]
    have h2 : ∑ S : Finset (Fin n), (-1 : ℂ) ^ (n - S.card) * ∏ s, unitPoint ℂ u v S s ^ m s =
        ∏ i, (∏ s : Fin 2 × Fin 2, (if s = ((u i).rev, (v i).rev) then 1 else 0) ^ m (i, s) -
          ∏ s : Fin 2 × Fin 2, (0 : ℂ) ^ m (i, s)) := by
      simp only [sub_eq_add_neg]
      rw [prod_add, powerset_univ]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [prod_neg, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
        mul_left_comm, Fintype.prod_prod_type, ← prod_mul_prod_compl S, compl_eq_univ_sdiff]
      congr 2
      · refine prod_congr rfl fun i hi ↦ prod_congr rfl fun s _ ↦ ?_
        simp [unitPoint, hi]
      · refine prod_congr rfl fun i hi ↦ prod_congr rfl fun s _ ↦ ?_
        simp [unitPoint, (mem_sdiff.mp hi).2]
    simp only [h1]
    rw [integral_fintype_prod_eq_prod (fun i (x : SU2) ↦ doublet x (u i) (v i) *
      ∏ s : Fin 2 × Fin 2, doublet x s.1 s.2 ^ m (i, s)), h2]
    by_cases h3 : ∀ i, ∑ s, m (i, s) ≤ 1
    · rw [prod_congr rfl fun i _ ↦ integral_entry_mul_prod (u i) (v i) _ (h3 i),
        prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    · obtain ⟨i, hi⟩ : ∃ i, ∑ s, m (i, s) = 0 := by
        by_contra h4
        push Not at h3 h4
        obtain ⟨j, hj⟩ := h3
        have h5 : ∑ i : Fin n, 1 < ∑ i, ∑ s, m (i, s) :=
          sum_lt_sum (fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (h4 i)) ⟨j, mem_univ j, hj⟩
        rw [hdeg] at h5
        simp at h5
      have h0 : ∀ s, m (i, s) = 0 := fun s ↦ (sum_eq_zero_iff.mp hi) s (mem_univ s)
      rw [prod_eq_zero (mem_univ i) (by simp [h0, integral_entry])]
      have h6 := prod_eq_zero (f := fun i ↦ ∏ s : Fin 2 × Fin 2,
        (if s = ((u i).rev, (v i).rev) then (1 : ℂ) else 0) ^ m (i, s) -
          ∏ s : Fin 2 × Fin 2, (0 : ℂ) ^ m (i, s)) (mem_univ i) (by simp [h0])
      rw [h6, mul_zero]
  simp only [MvPolynomial.eval_eq', mul_sum]
  rw [integral_finsetSum, sum_comm]
  · refine sum_congr rfl fun m hm ↦ ?_
    have h1 := congrArg (fun x ↦ p.coeff m * x) (hmono m hm)
    simp only [mul_sum, ← integral_const_mul] at h1
    refine (integral_congr_ae (.of_forall fun g ↦ ?_)).trans (h1.trans (sum_congr rfl fun S _ ↦ ?_))
    · ring
    · ring
  · intro m _
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have : ∀ i a b, Continuous fun g : Fin n → SU2 ↦ doublet (g i) a b := fun i a b ↦
      (continuous_doublet.comp (continuous_apply i)).matrix_elem a b
    fun_prop

end EntryAverage

end LGT

end
