/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.PinchGluing
import LGTLean.Models.DualWeights.UnitaryBalance

/-!
# Cancellation at a single link, for both unitary groups

The occupation on the five cubes is balanced. Its resolved terms are the
same for `SU(N)` and `U(N)`. There are at most two labels and the sum of
absolute values is exactly `N` times the positive full contraction.
-/

open MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Pinch

variable {N d L : ℕ} [NeZero L]

theorem balanced (hd : 3 ≤ d) (L : ℕ) [NeZero L] : Balanced (occupation hd L) := by
  intro z
  unfold charge
  have h1 : ∏ e, (z e : ℂ) ^ Fintype.card (Forward (facesOf (occupation hd L)) e) =
      (((strands true).map (link3 hd L)).map fun e ↦ (z e : ℂ)).prod := by
    rw [Finset.prod_list_map_count,
      show (instBEqOfDecidableEq : BEq (Link d L)) = instBEqProd from lawful_beq_subsingleton _ _]
    simp only [count_forward]
    refine (Finset.prod_subset (subset_univ _) ?_).symm
    intro e _ he
    rw [List.count_eq_zero_of_not_mem (by simpa using he), pow_zero]
  have h2 : ∏ i, ∏ k, (if isForward (facesOf (occupation hd L) i).2 k then 1 else
      star (z (side (facesOf (occupation hd L) i).1 k) : ℂ)) =
      (((strands false).map (link3 hd L)).map fun e ↦ star (z e : ℂ)).prod := by
    rw [prod_faces hd fun q ↦ ∏ k, if isForward q.2 k then (1 : ℂ) else star (z (side q.1 k) : ℂ),
      strands, List.map_flatMap, List.map_flatMap, List.flatMap_def,
      List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun f hf ↦ ?_
    obtain ⟨hf1, hf2⟩ := in_box f hf
    simp only [embed, side_plaquette3 hd f.1 hf1 hf2, Function.comp_apply]
    obtain ⟨q, _ | _⟩ := f <;> simp [List.finRange_succ, Fin.prod_univ_four, isForward]
  rw [h1, h2, ((balance.symm.map (link3 hd L)).map fun e ↦ star (z e : ℂ)).prod_eq,
    ← List.prod_map_mul]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  change (z e : ℂ) * (starRingEnd ℂ) (z e) = 1
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

theorem unitary_eq (hN : 2 ≤ N) (hd : 3 ≤ d) (L : ℕ) [NeZero L]
    (r : labelsOf (occupation hd L)) :
    unitaryResolvedWeight N (fun p ↦ occupation hd L (p, true))
      (fun p ↦ occupation hd L (p, false)) r = resolved N (occupation hd L) r := by
  change unitaryResolved N (occupation hd L) r = _
  rw [unitaryResolved_eq hN, neutral, ite_eq_left (balanced hd L), one_mul]

private theorem norm_sum_small {X : Type*} (s : Finset X) (h : #s ≤ 1) (f : X → ℂ) :
    ∑ x ∈ s, ‖f x‖ = ‖∑ x ∈ s, f x‖ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have he : s = {x} := by
    ext y
    exact ⟨fun hy ↦ mem_singleton.mpr (card_le_one.mp h y hy x hx),
      fun hy ↦ mem_singleton.mp hy ▸ hx⟩
  simp [he]

/-- **Exact cancellation factor `N`.** The sum of absolute block weights
is `N^(-19)`, whereas the full occupation has weight `N^(-20)`. -/
theorem sum_norm_resolved (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    (∑ r, ‖resolved N (occupation hd L) r‖) = (N : ℝ)⁻¹ ^ 19 := by
  classical
  let r : labelsOf (occupation hd L) := signLabels _ _
  have h : #(univ.erase r) ≤ 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    have := card_labels_le hd hL
    omega
  rw [← add_sum_erase _ _ (mem_univ r), norm_sum_small _ h (resolved N (occupation hd L)),
    sum_erase_eq_sub (mem_univ _)]
  have hw : ∑ s, resolved N (occupation hd L) s = (N : ℂ)⁻¹ ^ 20 :=
    (sum_resolvedWeight _ _).trans (weight_occupation hN hd hL)
  rw [hw, show resolved N (occupation hd L) r = _ from resolved_occupation hN hd hL,
    sub_neg_eq_add, norm_neg]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp := pairDimension_pos hN
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold pairDimension
  field_simp
  ring

/-- **One negative block in every rank, in both groups.** Only the sign
representation at one link needs to be specified. -/
theorem exists_negative (hN : 2 ≤ N) (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette d L → ℕ) (r : Labels n nbar),
      (∀ p, n p + nbar p ≤ 1) ∧
      unitaryResolvedWeight N n nbar r = resolvedWeight N n nbar r ∧
      resolvedWeight N n nbar r = -((pairDimension N : ℂ) * (N : ℂ)⁻¹ ^ 21) ∧
      resolvedWeight N n nbar r < 0 := by
  refine ⟨_, _, signLabels _ _, total_le hd hL, unitary_eq hN hd L _, resolved_occupation hN hd hL,
    ?_⟩
  change resolved N (occupation hd L) (signLabels _ _) < 0
  rw [resolved_occupation hN hd hL, neg_lt_zero]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.zero_lt_real]
  exact mul_pos (pairDimension_pos hN) (by positivity)

end LGT.DualWeights.Pinch
