/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.SingletonCuts
import LGTLean.Models.YangMills.ExteriorFlux.EffectiveCost

/-!
# Electric energy pays for links outside singleton cuts

For a total charge of absolute residue `m ≥ 2`, every occupied link outside
the singleton distance cuts costs an extra `(N+1)(m-1)/(2N)`. For the defining
charge (`m = 1`), the price is half the defining Casimir. This includes
links of zero center charge in a nontrivial representation. The extra price
is of order `N` for charges proportional to `N`.
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {q : ZMod N} {V E : Type*}

/-- Electric price per occupied link outside the singleton cuts. -/
def unforcedPrice (q : ZMod N) : ℝ :=
  if 2 ≤ q.valMinAbs.natAbs then (((N : ℝ) + 1) / N) / 2 * ((q.valMinAbs.natAbs : ℝ) - 1)
  else fundamentalCasimir (Fin N) / 2

omit [NeZero N] in
theorem unforcedPrice_neg (q : ZMod N) : unforcedPrice (-q) = unforcedPrice q := by
  rw [unforcedPrice, unforcedPrice, ZMod.natAbs_valMinAbs_neg]

private theorem fluxCost_eq_fundamental_of_lt (hq : q ≠ 0)
    (hm : ¬2 ≤ q.valMinAbs.natAbs) : fluxCost q = fundamentalCasimir (Fin N) := by
  have hn : q.valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero q).mp hq
  rw [fluxCost_eq_minAbs, show q.valMinAbs.natAbs = 1 by omega, exteriorCasimir_one]

theorem unforcedPrice_pos (hq : q ≠ 0) : 0 < unforcedPrice q := by
  rw [unforcedPrice]
  split
  case isFalse hm =>
    rw [← fluxCost_eq_fundamental_of_lt hq hm]
    exact half_pos (fluxCost_pos hq)
  rename_i hm
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  exact mul_pos (by positivity) (sub_pos.mpr (by
    exact_mod_cast (show 1 < q.valMinAbs.natAbs by omega)))

theorem two_mul_unforcedPrice_le (q : ZMod N) :
    2 * unforcedPrice q ≤ fundamentalCasimir (Fin N) := by
  rw [unforcedPrice]
  split
  case isFalse => exact (mul_div_cancel₀ _ two_ne_zero).le
  have h : 2 * (q.valMinAbs.natAbs : ℝ) ≤ N := by
    exact_mod_cast (show 2 * q.valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le q
      omega)
  have h' := mul_le_mul_of_nonneg_left (show 2 * ((q.valMinAbs.natAbs : ℝ) - 1) ≤ N - 1
    by linarith only [h]) (show 0 ≤ (((N : ℝ) + 1) / N) / 2 by positivity)
  rw [← exteriorCasimir_one, exteriorCasimir, Nat.cast_one]
  convert h' using 1 <;> ring

theorem fundamentalCasimir_lt_fluxCost (hm : 2 ≤ q.valMinAbs.natAbs) :
    fundamentalCasimir (Fin N) < fluxCost q := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hm' : 2 ≤ (q.valMinAbs.natAbs : ℝ) := by exact_mod_cast hm
  have h : 2 * (q.valMinAbs.natAbs : ℝ) ≤ N := by
    exact_mod_cast (show 2 * q.valMinAbs.natAbs ≤ N by
      have := ZMod.natAbs_valMinAbs_le q
      omega)
  have hq : q ≠ 0 := by intro hq; simp [hq] at hm
  have h' := mul_pos (unforcedPrice_pos hq)
    (show 0 < (N : ℝ) - q.valMinAbs.natAbs - 1 by linarith only [h, hm'])
  rw [← exteriorCasimir_one, fluxCost_eq_minAbs, exteriorCasimir, exteriorCasimir, Nat.cast_one]
  rw [unforcedPrice, ite_eq_left hm] at h'
  rw [← sub_pos]
  convert h' using 1
  ring

/-- The fragment estimate extends to nontrivial representations carrying
zero center charge. One such link pays for two exceptional links. -/
theorem fluxCost_add_unforcedPrice_le {s : Finset E} {l : E → ZMod N} {ξ : E → ℝ}
    (hq : q ≠ 0) (hx : ∀ e ∈ s, fluxCost (l e) ≤ ξ e)
    (hc : ∀ e ∈ s, fundamentalCasimir (Fin N) ≤ ξ e)
    (hs : 2 ≤ s.card) (he : ∑ e ∈ s, l e = q) :
    fluxCost q + s.card * unforcedPrice q ≤ ∑ e ∈ s, ξ e := by
  classical
  have hp := unforcedPrice_pos hq
  by_cases hm : 2 ≤ q.valMinAbs.natAbs
  swap
  · have h := sum_le_sum hc
    rw [sum_const, nsmul_eq_mul] at h
    refine le_trans ?_ h
    rw [fluxCost_eq_fundamental_of_lt hq hm, unforcedPrice, ite_eq_right hm]
    rw [unforcedPrice, ite_eq_right hm] at hp
    have hcard : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
    linarith only [mul_le_mul_of_nonneg_right hcard hp.le]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : ∀ e ∈ s, l e ≠ 0
    · rw [unforcedPrice, ite_eq_left hm] at hp ⊢
      have h := fluxCost_add_card_mul_le_sum_effectiveFluxCost (w := 1) (r := 0)
        zero_le_one hn hs he hm (by rw [one_mul]; exact hp.le)
      simp only [one_mul, sub_zero] at h
      refine h.trans (sum_le_sum fun e hem ↦ ?_)
      rw [effectiveFluxCost, ite_eq_right (hn e hem), one_mul, sub_zero]
      exact (min_le_left _ _).trans (hx _ hem)
    push Not at hn
    obtain ⟨e, hem, he₀⟩ := hn
    have hsum : ∑ j ∈ s.erase e, l j = q := by
      rw [← add_sum_erase _ l hem, he₀, zero_add] at he
      exact he
    have he' := (two_mul_unforcedPrice_le q).trans (hc e hem)
    rw [← add_sum_erase _ ξ hem]
    have hec := card_erase_add_one hem
    rcases lt_or_ge (s.erase e).card 2 with h | h
    · have hcard : s.card = 2 := by omega
      obtain ⟨j, hj⟩ := card_eq_one.mp (show (s.erase e).card = 1 by omega)
      rw [hj, sum_singleton] at hsum
      rw [hcard, Nat.cast_ofNat, hj, sum_singleton, add_comm (fluxCost q)]
      have hj' : j ∈ s.erase e := by rw [hj]; exact mem_singleton_self j
      exact add_le_add he' (hsum ▸ hx j (mem_of_mem_erase hj'))
    have hi := ih _ (erase_ssubset hem) (fun j hj ↦ hx j (mem_of_mem_erase hj))
      (fun j hj ↦ hc j (mem_of_mem_erase hj)) h hsum
    rw [← hec, Nat.cast_add, Nat.cast_one]
    linarith only [hp, hi, he']

variable [DecidableEq V] [DecidableEq E] [Finite V] [Fintype E] {Λ : Lattice V E}
  {x y : V} {R : ℕ} {φ : V → ℤ} {l : E → ZMod N} {ξ : E → ℝ} {J : Finset E}

/-- **Charging the unforced links.** The same set of exceptional links
works for all labels on a given support. The potential need only be
integer valued and change by at most one per link. -/
theorem fluxCost_add_unforcedPrice_le_sum (hq : q ≠ 0)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hx : φ x = 0) (hy : φ y = R)
    (hd : Λ.divergence l = Lattice.pairCharge x y q)
    (hs : ∀ e, e ∉ J → l e = 0) (hl : ∀ e, fluxCost (l e) ≤ ξ e)
    (hc : ∀ e ∈ J, fundamentalCasimir (Fin N) ≤ ξ e) :
    R * fluxCost q + (Λ.unforcedLinks φ R J).card * unforcedPrice q ≤ ∑ e, ξ e := by
  let B := Λ.unforcedLinks φ R J
  let D := Λ.sliceLinks φ R J
  let f := fun e ↦ ξ e - if e ∈ B then unforcedPrice q else 0
  have hp := unforcedPrice_pos hq
  have hf (e : E) : 0 ≤ f e := by
    unfold f
    split
    next he =>
      have h := (two_mul_unforcedPrice_le q).trans (hc e (mem_filter.mp he).1)
      linarith only [hp, h]
    next => exact sub_nonneg.mpr ((fluxCost_nonneg _).trans (hl e))
  have hslice (j : Fin R) : fluxCost q ≤ ∑ e ∈ D j, f e := by
    have h := Lattice.sum_sliceFlux_pairCharge hd hs hx hy j
    have hξ (e : E) (he : e ∈ D j) : fluxCost (Λ.sliceFlux φ R l j e) ≤ ξ e := by
      rcases Lattice.sliceFlux_eq_or_neg l he with h' | h' <;> simpa [h', fluxCost_neg] using hl e
    rcases lt_or_ge (D j).card 2 with hlt | hge
    · have hn : (D j).Nonempty := by
        by_contra! hu
        change ∑ e ∈ D j, _ = _ at h
        rw [hu, sum_empty] at h
        exact hq h.symm
      obtain ⟨e, he⟩ := card_eq_one.mp (show (D j).card = 1 by have := card_pos.mpr hn; omega)
      have he' : e ∉ B := fun h ↦ (mem_filter.mp h).2 j he
      have hh := hξ e (by simp [he])
      change ∑ e ∈ D j, _ = _ at h
      rw [he, sum_singleton] at h ⊢
      simpa [f, he', h] using hh
    have h' := fluxCost_add_unforcedPrice_le hq hξ
      (fun e hem ↦ hc e (mem_filter.mp hem).1) hge h
    refine le_trans (b := (∑ e ∈ D j, ξ e) - ∑ _e ∈ D j, unforcedPrice q) ?_ ?_
    · rw [sum_const, nsmul_eq_mul]
      exact le_sub_iff_add_le.mpr h'
    rw [← sum_sub_distrib]
    refine sum_le_sum fun e _ ↦ sub_le_sub_left ?_ _
    split <;> first | exact hp.le | exact le_rfl
  have hdis : (↑(univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint D :=
    fun i _ j _ hij ↦ Lattice.sliceLinks_disjoint hφ J i j hij
  have hsum := (sum_le_sum (fun j (_ : j ∈ univ) ↦ hslice j)).trans
    ((sum_biUnion hdis (f := f)).symm.le.trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ ↦ hf e)))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [f, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hsum
  exact le_sub_iff_add_le.mp hsum

end LGT.RepFunctions
