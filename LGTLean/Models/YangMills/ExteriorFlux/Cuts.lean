/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Characters

/-!
# A transverse cut through an electric string

At fixed total character the excess electric energy controls the number
of nonminimal labels and the splitting of the flux across the cut. The
cut is a finite list of representations. No extension across the lattice
is assumed. The units are those of arXiv:hep-lat/0107007v2, (56)–(59).
-/

open Finset
noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {ι E : Type*}
  {C : ι → ℝ} {q : ι → ZMod N} {A : ZMod N → ι}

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
theorem le (J : ι) : fluxCost (q J) ≤ C J := by
  by_cases hj : J = A (q J)
  · exact (h.minimum (q J)).symm.le.trans (congrArg C hj).symm.le
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h.separation _ hj)

theorem nonneg (J : ι) : 0 ≤ C J := (fluxCost_nonneg _).trans (h.le J)

theorem le_sum (s : Finset E) (J : E → ι) :
    fluxCost (∑ e ∈ s, q (J e)) ≤ ∑ e ∈ s, C (J e) :=
  (fluxCost_sum_le s (fun e ↦ q (J e))).trans (sum_le_sum fun _ _ ↦ h.le _)

theorem zero : C (A 0) = 0 := (h.minimum _).trans (fluxCost_zero N)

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

/-- Below the splitting threshold, every label is minimal at its own
residue and at most one residue is nonzero. -/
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

/-- Below the splitting threshold a single exterior label carries
the nonzero flux, independently of the size of the cut. -/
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

/-- A neutral cut below threshold is empty, even if a link could
carry a nontrivial representation with trivial central action. -/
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

/-- The order-independent estimate for all cuts, including neutral cuts.
An occupied label here means any label other than the vacuum. -/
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
