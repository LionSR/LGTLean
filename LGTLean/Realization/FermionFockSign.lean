/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockBasis
import Mathlib.Data.Finset.Sort

/-!
# The sign of a creation operator in the occupation basis

In the occupation basis of the Fock space, `c†_a |t⟩ = ε_{a,t} |t ∪ {a}⟩` with a sign
`ε_{a,t}` (`LGT.FermionFock.insertSign`). This file computes it: moving `c†_a` to its place in the
ordered product passes the creation operators of the colours `b < a` of `t`, so
`ε_{a,t} = (-1)^{#{b ∈ t : b < a}}`. This is the Jordan–Wigner string of the colours before `a`,
the form in which a site with several fermionic modes is written as a chain of spins
(arXiv:1611.00705, the Jordan–Wigner transformation before `spin_hamiltonian_raw`).

## Main results

* `LGT.FermionFock.insertSign_eq` — `ε_{a,t} = (-1)^{#{b ∈ t : b < a}}` for `a ∉ t`.
-/

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [LinearOrder n]

/-- The one-particle vector `e_a` in the exterior algebra. -/
local notation "e" a => ExteriorAlgebra.ι ℂ (Pi.single a 1 : n → ℂ)

theorem ι_single_mul_prod (a : n) : ∀ l : List n, l.Pairwise (· < ·) → a ∉ l →
    (e a) * (l.map fun b ↦ e b).prod =
      (-1 : ℂ) ^ (l.filter (· < a)).length •
        ((l.orderedInsert (· ≤ ·) a).map fun b ↦ e b).prod
  | [], _, _ => by simp
  | b :: l, hl, ha => by
    rw [List.mem_cons, not_or] at ha
    rw [List.pairwise_cons] at hl
    rw [List.orderedInsert_cons]
    split_ifs with hab
    · have hlt : a < b := lt_of_le_of_ne hab ha.1
      have hf : (b :: l).filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using hlt.le
        · simpa using (hlt.trans (hl.1 x hx)).le
      rw [hf]
      simp
    · have hlt : b < a := not_le.mp hab
      have hsw : (e a) * (e b) = -((e b) * (e a)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, hsw,
        neg_mul, mul_assoc, ι_single_mul_prod a l hl.2 ha.2, mul_smul_comm,
        List.filter_cons_of_pos (by simpa using hlt), List.length_cons, pow_succ, mul_neg_one,
        neg_smul]

variable [Fintype n]

/-- The basis vector of `s` as the product over the sorted list of its colours. -/
theorem basis_eq_sort (s : Finset n) :
    basis n s = ((s.sort (· ≤ ·)).map fun b ↦ e b).prod := by
  rw [basis_eq]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [Finset.orderEmbOfFin_apply]

/-- **The sign of a creation operator is the string of the colours before it**:
`c†_a |t⟩ = (-1)^{#{b ∈ t : b < a}} |t ∪ {a}⟩` for `a ∉ t`. -/
theorem insertSign_eq {a : n} {t : Finset n} (ha : a ∉ t) :
    insertSign a t = (-1 : ℂ) ^ (t.filter (· < a)).card := by
  have hs : (insert a t).sort (· ≤ ·) = (t.sort (· ≤ ·)).orderedInsert (· ≤ ·) a := by
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).orderedInsert _ _) ?_
    refine (List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) ?_ ?_)
    · exact (List.perm_orderedInsert _ _ _).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨by simpa using ha, Finset.sort_nodup _ _⟩)
    · ext x
      simp [List.mem_orderedInsert]
  have hlen : ((t.sort (· ≤ ·)).filter (· < a)).length = (t.filter (· < a)).card := by
    rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)]
    congr 1
    ext x
    simp
  have h : cdag a (basis n t) = (-1 : ℂ) ^ (t.filter (· < a)).card • basis n (insert a t) := by
    rw [cdag_apply, basis_eq_sort, basis_eq_sort, hs, ← hlen]
    exact ι_single_mul_prod a _ (Finset.sortedLT_sort _).pairwise (by simpa using ha)
  rw [insertSign, h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

end FermionFock

end LGT

end
