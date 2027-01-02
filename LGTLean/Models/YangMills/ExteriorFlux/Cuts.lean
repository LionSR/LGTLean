/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Characters

/-!
# The electric energy of the links through a cut

*Setting.* The irreducible representations `J` of `SU(N)` have the quadratic Casimir `C J` and the
residue `q J ∈ ℤ/N` by which the centre acts. In the class of a residue `x` there is a unique
representation `A x` of least Casimir, the exterior power of degree `k`, `0 ≤ k < N` the
representative of `x`, with the Casimir `fluxCost x = (N + 1) k (N - k) / (2 N)`. These facts, with
a gap to the other representations of the class, are collected in `IsFluxMinimum C q A`
(`Characters.lean`).

A cut is here a finite set `s` of links with representations `J e` whose residues have the sum `x`;
no extension to the lattice is assumed. Its energy `∑_{e ∈ s} C (J e)` is at least `fluxCost x`. Let
`splittingGap x` be the distance from `fluxCost x` to the least energy of two or more nonzero
residues of sum `x` (`Realization/ExteriorFlux/Splitting.lean`), and let `linkPrice N` be
`(N + 1) / N` for `N ≠ 2` and `3/4` for `N = 2`.

* If the energy is below `fluxCost x + splittingGap x`, then for `x ≠ 0` one link has the
  representation `A x` and all others the trivial one; for `x = 0` all are trivial.
* For `N ≥ 2` the energy is at least `fluxCost x + linkPrice N · (n - 1)`, where `n` is the number
  of nontrivial representations and `n - 1` is replaced by `n` if `x = 0`.

The units are those of arXiv:hep-lat/0107007v2, (56)–(59).

## Main results

* `LGT.RepFunctions.IsFluxMinimum.one_link`, `LGT.RepFunctions.IsFluxMinimum.neutral`: the first
  statement.
* `LGT.RepFunctions.IsFluxMinimum.count`: the second statement.
-/

open Finset
noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {ι E : Type*}
  {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

/-- The least Casimir of a nonzero residue is positive. -/
theorem fluxCost_pos {x : ZMod N} (hx : x ≠ 0) : 0 < fluxCost x := by
  have h : (0 : ℝ) < x.val := by
    exact_mod_cast Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)
  have hn : (x.val : ℝ) < N := by exact_mod_cast x.val_lt
  have hn' := h.trans hn
  exact div_pos (mul_pos (mul_pos (by positivity) h) (sub_pos.mpr hn)) (by positivity)

theorem fluxCost_nonneg (x : ZMod N) : 0 ≤ fluxCost x := by
  by_cases hx : x = 0
  · rw [hx, fluxCost_zero]
  exact (fluxCost_pos hx).le

/-- Opposite residues have the same least Casimir, that of conjugate representations. -/
theorem fluxCost_neg (x : ZMod N) : fluxCost (-x) = fluxCost x := by
  by_cases hx : x = 0
  · simp [hx]
  have : NeZero x := ⟨hx⟩
  rw [fluxCost, ZMod.val_neg_of_ne_zero, exteriorCasimir_reflect x.val_lt.le]
  rfl

namespace IsFluxMinimum

variable (h : IsFluxMinimum C q A)

include h

omit [NeZero N] in
/-- The Casimir of a representation is at least the minimum of its residue class. -/
theorem le (J : ι) : fluxCost (q J) ≤ C J := by
  by_cases hj : J = A (q J)
  · exact (h.minimum (q J)).symm.le.trans (congrArg C hj).symm.le
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h.separation _ hj)

theorem nonneg (J : ι) : 0 ≤ C J := (fluxCost_nonneg _).trans (h.le J)

/-- The energy of a family of representations is at least the least Casimir of the sum of their
residues. -/
theorem le_sum (s : Finset E) (J : E → ι) :
    fluxCost (∑ e ∈ s, q (J e)) ≤ ∑ e ∈ s, C (J e) :=
  (fluxCost_sum_le s (fun e ↦ q (J e))).trans (sum_le_sum fun _ _ ↦ h.le _)

/-- The representation of least Casimir with the residue zero has the Casimir zero. -/
theorem zero : C (A 0) = 0 := (h.minimum _).trans (fluxCost_zero N)

/-- Only the trivial representation has the Casimir zero. -/
theorem zero_iff {J : ι} : C J = 0 ↔ J = A 0 := by
  refine ⟨fun hj ↦ ?_, fun hJ ↦ hJ ▸ h.zero⟩
  have hq : q J = 0 := by
    by_contra hn
    exact (fluxCost_pos hn).not_ge ((h.le J).trans hj.le)
  by_contra hn
  have hv := h.separation J (by rwa [hq])
  have hs : (2 : ℝ) ≤ exteriorSeparation N (q J).val :=
    by exact_mod_cast exteriorSeparation_ge_two (q J).val_lt
  linarith only [hv, hs, hj, fluxCost_nonneg (q J)]

/-- Let the residues of the representations on `s` have the sum `x` and let the energy be below
`fluxCost x + splittingGap x`. Then every representation is the one of least Casimir in its class,
and at most one of them has a nonzero residue. -/
theorem labels_below_gap {s : Finset E} {J : E → ι} {x : ZMod N}
    (hs : ∑ e ∈ s, q (J e) = x)
    (hc : ∑ e ∈ s, C (J e) < fluxCost x + splittingGap x) :
    (∀ e ∈ s, J e = A (q (J e))) ∧
    ∀ i ∈ s, ∀ j ∈ s, q (J i) ≠ 0 → q (J j) ≠ 0 → i = j := by
  classical
  constructor
  · intro e he
    by_contra hn
    have hu := h.separation _ hn
    have hv := h.le_sum (s.erase e) J
    have hw := fluxCost_add_le (q (J e)) (∑ i ∈ s.erase e, q (J i))
    rw [add_sum_erase _ (fun i ↦ q (J i)) he, hs] at hw
    rw [← add_sum_erase _ (fun i ↦ C (J i)) he] at hc
    have hsplit : splittingGap x ≤ exteriorSeparation N (q (J e)).val := by
      by_cases hzero : (∑ i ∈ s.erase e, q (J i)) = 0
      · rw [← add_sum_erase _ (fun i ↦ q (J i)) he, hzero, add_zero] at hs
        rw [← hs]
        exact splittingGap_le_separation _
      by_cases hez : q (J e) = 0
      · rw [hez]
        exact (splittingGap_le_zero x).trans (splittingGap_le_separation _)
      have hd := fluxCost_add_gap hez hzero
      rw [add_sum_erase _ (fun i ↦ q (J i)) he, hs] at hd
      exact False.elim (by linarith only [hd, hv, hc, h.le (J e)])
    linarith only [hw, hv, hu, hc, hsplit]
  · intro i hi j hj hx hy
    by_contra hn
    have hd := fluxCost_sum_gap (x := fun e ↦ q (J e)) hi hj (Ne.symm hn) hx hy
    rw [hs] at hd
    exact hc.not_ge (hd.trans (sum_le_sum fun _ _ ↦ h.le _))

/-- If the residues have the sum `x ≠ 0` and the energy is below `fluxCost x + splittingGap x`, then
one link has the representation `A x` and all other links have the trivial representation, for any
number of links. -/
theorem one_link {s : Finset E} {J : E → ι} {x : ZMod N}
    (hs : ∑ e ∈ s, q (J e) = x) (hx : x ≠ 0)
    (hc : ∑ e ∈ s, C (J e) < fluxCost x + splittingGap x) :
    ∃ e ∈ s, J e = A x ∧ ∀ i ∈ s, i ≠ e → J i = A 0 := by
  obtain ⟨hl, hm⟩ := h.labels_below_gap hs hc
  obtain ⟨e, he, he'⟩ := exists_ne_zero_of_sum_ne_zero (hs ▸ hx : ∑ i ∈ s, q (J i) ≠ 0)
  have hz : ∀ i ∈ s, i ≠ e → q (J i) = 0 :=
    fun i hi hne ↦ by_contra fun hn ↦ hne (hm i hi e he hn he')
  rw [sum_eq_single_of_mem e he hz] at hs
  exact ⟨e, he, by rw [hl e he, hs], fun i hi hne ↦ by rw [hl i hi, hz i hi hne]⟩

/-- If the residues have the sum zero and the energy is below `splittingGap 0`, then all
representations are trivial, including those on which the centre acts trivially. -/
theorem neutral {s : Finset E} {J : E → ι} (hs : ∑ e ∈ s, q (J e) = 0)
    (hc : ∑ e ∈ s, C (J e) < splittingGap (0 : ZMod N)) :
    ∀ e ∈ s, J e = A 0 := by
  obtain ⟨hl, hm⟩ := h.labels_below_gap hs (by rwa [fluxCost_zero, zero_add])
  intro e he
  rw [hl e he]
  suffices q (J e) = 0 by rw [this]
  by_contra hn
  have hz : ∀ i ∈ s, i ≠ e → q (J i) = 0 :=
    fun i hi hne ↦ by_contra fun hi' ↦ hne (hm i hi e he hi' hn)
  rw [sum_eq_single_of_mem e he hz] at hs
  contradiction

/-- For `N ≥ 2` and residues of sum `x` the energy is at least `fluxCost x + linkPrice N · (n - 1)`,
and at least `linkPrice N · n` if `x = 0`, where `n` is the number of links with a nontrivial
representation. -/
theorem count [DecidableEq ι] (hN : 2 ≤ N) (s : Finset E) (J : E → ι) {x : ZMod N}
    (hs : ∑ e ∈ s, q (J e) = x) :
    fluxCost x + linkPrice N * ((s.filter fun e ↦ J e ≠ A 0).card -
      (if x = 0 then 0 else 1) : ℝ) ≤ ∑ e ∈ s, C (J e) := by
  have he : ∀ i, fluxCost (q (J i)) - (if q (J i) = 0 then 0 else linkPrice N) ≤
      C (J i) - (if J i ≠ A 0 then linkPrice N else 0) := by
    intro i
    have hu := h.le (J i)
    have hl := linkPrice_bounds hN
    by_cases hz : q (J i) = 0
    · rw [ite_eq_left hz]
      split_ifs with hj
      · have ho := h.separation _ (by rwa [hz] : J i ≠ A (q (J i)))
        have h₂ : (2 : ℝ) ≤ exteriorSeparation N (q (J i)).val := by
          exact_mod_cast exteriorSeparation_ge_two (q (J i)).val_lt
        linarith
      linarith
    rw [ite_eq_right hz]
    split_ifs <;> linarith
  have ha := (fluxCost_count hN s (fun e ↦ q (J e))).trans (sum_le_sum fun i _ ↦ he i)
  rw [hs, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at ha
  split_ifs at * <;> linarith

end IsFluxMinimum

end LGT.RepFunctions

end
