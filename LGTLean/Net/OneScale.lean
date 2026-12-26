/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxExact
import LGTLean.Net.CubicOscillation
import LGTLean.Net.InnerLinks
import LGTLean.Net.MeanDuality

/-!
# The influence of the boundary in one box

The largest change of the mean of a plaquette or a link in the middle of a box, between free links
and fixed links in the boundary (`LGT.SpinClusters.oscillation`).

* `LGT.CubicCells.oscillation_link_le`: for a link it is at most the error
  `LGT.CubicCells.linkError` of the inner links, which contains the sum of the couplings in space
  and the couplings in time to the power of the half height.
* `LGT.CubicCells.oscillation_plaq_le`: for a plaquette it is at most this error and twice the
  correlation, in the dual Ising model, of a cube next to the plaquette with the exterior.

*Proof for a plaquette.* For fixed links in the boundary the inner links are taken away, which costs
the error; for free links they are taken away by monotonicity. The two means that remain are those
of the dual Ising models without and with the bonds between the cubes and the exterior, and
`LGT.SpinClusters.coupledMean_sub_le_dual` compares them.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The couplings of empty sets do not matter. -/
theorem coupledMean_congr_of_empty {S : E → Finset V} {t t' : E → ℝ} (ht : ∀ e, 0 ≤ t e)
    (h : ∀ e, t' e = t e ∨ (S e = ∅ ∧ t' e = 0)) (f : (V → ℤˣ) → ℝ) :
    coupledMean S t' f = coupledMean S t f := by
  set C : ℝ := ∏ e, if t' e = t e then 1 else 1 + t e with hC
  have hC0 : C ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ by
    split_ifs
    · exact one_ne_zero
    · linarith [ht e]
  have h1 : ∀ σ, coupledWeight S t σ = C * coupledWeight S t' σ := fun σ ↦ by
    rw [coupledWeight, coupledWeight, hC, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    split_ifs with h2
    · rw [h2, one_mul]
    · obtain ⟨h3, h4⟩ := (h e).resolve_left h2
      rw [h3, h4]
      simp [spin]
  rw [coupledMean, coupledMean]
  simp only [h1, mul_left_comm _ C, ← mul_sum]
  exact (mul_div_mul_left _ _ hC0).symm

end LGT.Ising

namespace LGT.CubicCells

open SpinClusters

variable {n : Fin 3 → ℕ}

/-- A plaquette is not in the surface if both its cubes are in the box. -/
theorem not_isBoundaryPlaq_iff {p : BoxPlaq n} :
    ¬IsBoundaryPlaq p ↔ plaqSrc p ≠ none ∧ plaqDst p ≠ none := by
  constructor
  · intro h
    have h1 := fun j ↦ interior_of_not_isBoundaryPlaq h j
    have h0 : ∀ j, (0 : ℤ) ≤ (cellPoint p).1 j - unit p.val.2 j ∧
        (cellPoint p).1 j - unit p.val.2 j < n j ∧ (0 : ℤ) ≤ (cellPoint p).1 j ∧
          (cellPoint p).1 j < n j := fun j ↦ by
      obtain ⟨h2, h3⟩ := h1 j
      change (0 : ℤ) ≤ ((p.val.1 j : ℕ) : ℤ) - unit p.val.2 j ∧
        ((p.val.1 j : ℕ) : ℤ) - unit p.val.2 j < n j ∧ (0 : ℤ) ≤ ((p.val.1 j : ℕ) : ℤ) ∧
          ((p.val.1 j : ℕ) : ℤ) < n j
      by_cases hj : j = p.val.2
      · have h4 := h2 hj
        rw [unit, hj, Pi.single_eq_same]
        rw [hj] at h3
        rw [hj] at h4
        omega
      · rw [unit, Pi.single_eq_of_ne hj]
        omega
    constructor
    · rw [plaqSrc, cubeAt, dite_eq_left fun j ↦ ⟨(h0 j).1, (h0 j).2.1⟩]
      exact Option.some_ne_none _
    · rw [plaqDst, cubeAt, dite_eq_left fun j ↦ (h0 j).2.2]
      exact Option.some_ne_none _
  · rintro ⟨h1, h2⟩ h
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h1
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 h2
    have h3 := cubeAt_eq_some.1 hq p.val.2
    have h4 := cubeAt_eq_some.1 hq' p.val.2
    have h5 := (q' p.val.2).isLt
    change ((p.val.1 p.val.2 : ℕ) : ℤ) - unit p.val.2 p.val.2 = _ at h3
    change ((p.val.1 p.val.2 : ℕ) : ℤ) = _ at h4
    rw [unit, Pi.single_eq_same] at h3
    rcases h with h | h <;> omega

/-- The links in the surface. -/
def surfaceLinks (n : Fin 3 → ℕ) : Finset (BoxLink n) := univ.filter IsBoundary

/-- **Exactness with free links.** -/
theorem isExactOn_free (n : Fin 3 → ℕ) :
    IsExactOn univ (fun p : BoxPlaq n ↦ boxSet n (.inl p) \ ∅) plaqSrc plaqDst := fun f _ ↦ by
  simp only [sdiff_empty, mem_univ, true_implies]
  exact isExact_box n f

/-- **Exactness with fixed links in the surface.** -/
theorem isExactOn_fixed (n : Fin 3 → ℕ) :
    IsExactOn (univ.filter fun p : BoxPlaq n ↦ plaqSrc p ≠ none ∧ plaqDst p ≠ none)
      (fun p : BoxPlaq n ↦ boxSet n (.inl p) \ surfaceLinks n) plaqSrc plaqDst := fun f _ ↦ by
  have h1 : chainBoundary (fun p : BoxPlaq n ↦ boxSet n (.inl p) \ surfaceLinks n) f = 0 ↔
      ∀ l, ¬IsBoundary l → chainBoundary (fun p ↦ boxSet n (.inl p)) f l = 0 := by
    rw [funext_iff]
    refine forall_congr' fun l ↦ ?_
    simp only [chainBoundary, Finset.sum_apply, Pi.smul_apply, indicatorTwo, mem_sdiff,
      surfaceLinks, mem_filter, mem_univ, true_and, Pi.zero_apply]
    by_cases hl : IsBoundary l <;> simp [hl]
  rw [h1, boundary_eq_zero_iff_of_inner]
  simp only [mem_filter, mem_univ, true_and, ← not_isBoundaryPlaq_iff]
  constructor
  · rintro ⟨g, -, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨Function.update g none 0, Function.update_self _ _ _, fun p hp ↦ ?_⟩
    obtain ⟨h2, h3⟩ := not_isBoundaryPlaq_iff.1 hp
    rw [Function.update_of_ne h2, Function.update_of_ne h3]
    exact hg p hp

/-- A plaquette in the surface has only links in the surface. -/
theorem boxSet_sdiff_surfaceLinks {p : BoxPlaq n} (hp : IsBoundaryPlaq p) :
    boxSet n (.inl p) \ surfaceLinks n = ∅ :=
  sdiff_eq_empty_iff_subset.2 fun _ hl ↦
    mem_filter.2 ⟨mem_univ _, isBoundary_of_mem_boxSet hp hl⟩

theorem boxSet_eq_elim (n : Fin 3 → ℕ) :
    boxSet n = Sum.elim (fun p ↦ boxSet n (.inl p)) fun l ↦ {l} := funext fun e ↦ by
  rcases e with p | l <;> rfl

variable {tp tl : Fin 3 → ℝ}

section

variable (hp : ∀ k, 0 ≤ tp k) (hp1 : ∀ k, tp k ≤ 1) (hl : ∀ i, 0 ≤ tl i) (hl1 : ∀ i, tl i ≤ 1)

include hp hl in
theorem freeCoupling_nonneg (e : BoxPlaq n ⊕ BoxLink n) : 0 ≤ freeCoupling n tp tl e := by
  rcases e with p | l
  exacts [hp _, hl _]

include hp1 hl1 in
theorem freeCoupling_le_one (e : BoxPlaq n ⊕ BoxLink n) : freeCoupling n tp tl e ≤ 1 := by
  rcases e with p | l
  exacts [hp1 _, hl1 _]

include hp hl in
theorem fixedCoupling_nonneg (e : BoxPlaq n ⊕ BoxLink n) : 0 ≤ fixedCoupling n tp tl e := by
  rcases e with p | l
  · exact hp _
  · rw [fixedCoupling]
    split_ifs
    exacts [zero_le_one, hl _]

include hp1 hl1 in
theorem fixedCoupling_le_one (e : BoxPlaq n ⊕ BoxLink n) : fixedCoupling n tp tl e ≤ 1 := by
  rcases e with p | l
  · exact hp1 _
  · rw [fixedCoupling]
    split_ifs
    exacts [le_rfl, hl1 _]

end

theorem update_zero_nonneg {E : Type*} [DecidableEq E] {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (i e : E) :
    0 ≤ Function.update t i 0 e := by
  rw [Function.update_apply]
  split_ifs
  exacts [le_rfl, ht e]

theorem update_zero_le {E : Type*} [DecidableEq E] {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (i e : E) :
    Function.update t i 0 e ≤ t e := by
  rw [Function.update_apply]
  split_ifs with h
  exacts [ht e, le_rfl]

/-- **The influence of the boundary on a link in the middle.** -/
theorem oscillation_link_le (hp : ∀ k, 0 ≤ tp k) (hp1 : ∀ k, tp k ≤ 1) (hl : ∀ i, 0 ≤ tl i)
    (hl1 : ∀ i, tl i ≤ 1) {a : ℝ} (ha : ∀ i ≠ 2, tl i ≤ a) {i : BoxLink n}
    (hi : ∀ j, 0 < (i.val.1 j : ℕ) ∧ (i.val.1 j : ℕ) < n j) :
    oscillation (boxSet n) (freeCoupling n tp tl) (fixedCoupling n tp tl) (.inr i) ≤
      linkError n (i.val.1 2) a (tl 2) := by
  have ht := fixedCoupling_nonneg (n := n) hp hl
  have h1 := coupledMean_link_le (update_zero_nonneg ht (.inr i))
    (fun e ↦ (update_zero_le ht _ e).trans (fixedCoupling_le_one hp1 hl1 e))
    ((hl 0).trans (ha 0 (by decide))) (hl 2)
    (fun l hb h2 ↦ (update_zero_le ht _ _).trans (by
      rw [fixedCoupling, ite_eq_right hb]
      exact ha _ h2))
    (fun l hb h2 ↦ (update_zero_le ht _ _).trans (by
      rw [fixedCoupling, ite_eq_right hb, h2])) hi (Function.update_self _ _ _)
  have h2 : 0 ≤ coupledMean (boxSet n) (Function.update (freeCoupling n tp tl) (.inr i) 0)
      (spin (boxSet n (.inr i))) :=
    coupledMean_nonneg (update_zero_nonneg (freeCoupling_nonneg hp hl) _)
      (fun e ↦ (update_zero_le (freeCoupling_nonneg hp hl) _ e).trans
        (freeCoupling_le_one hp1 hl1 e)) (isPositive_spin _)
  rw [oscillation]
  linarith

/-- The couplings of the dual model without the bond of the plaquette `p`. -/
def exteriorCoupling (n : Fin 3 → ℕ) (tp : Fin 3 → ℝ) (p p' : BoxPlaq n) : ℝ :=
  if p' = p then 0 else (1 - tp p'.val.2) / (1 + tp p'.val.2)

/-- **The influence of the boundary on a plaquette.** -/
theorem oscillation_plaq_le (hp : ∀ k, 0 < tp k) (hp1 : ∀ k, tp k ≤ 1) (hl : ∀ i, 0 ≤ tl i)
    (hl1 : ∀ i, tl i ≤ 1) {a : ℝ} (ha : ∀ i ≠ 2, tl i ≤ a) {x₀ : BoxVertex n}
    (hx₀ : ∀ j, 0 < (x₀ j : ℕ) ∧ (x₀ j : ℕ) < n j) {p : BoxPlaq n} (hpb : ¬IsBoundaryPlaq p) :
    oscillation (boxSet n) (freeCoupling n tp tl) (fixedCoupling n tp tl) (.inl p) ≤
      linkError n (x₀ 2) a (tl 2) + 2 * mean plaqSrc plaqDst (exteriorCoupling n tp p)
        fun s ↦ spin {plaqSrc p} s * spin {none} s := by
  have hp0 : ∀ k, 0 ≤ tp k := fun k ↦ (hp k).le
  set s : BoxPlaq n → ℝ := Function.update (fun p' ↦ tp p'.val.2) p 0 with hs
  have hs0 : ∀ p', 0 ≤ s p' := update_zero_nonneg (fun p' ↦ hp0 p'.val.2) p
  have hs1 : ∀ p', s p' ≤ 1 := fun p' ↦
    (update_zero_le (fun p' : BoxPlaq n ↦ hp0 p'.val.2) p p').trans (hp1 _)
  -- fixed links in the surface
  have ht := fixedCoupling_nonneg (n := n) hp0 hl
  have h1 := coupledMean_plaq_le (update_zero_nonneg ht (.inl p))
    (fun e ↦ (update_zero_le ht _ e).trans (fixedCoupling_le_one hp1 hl1 e))
    ((hl 0).trans (ha 0 (by decide))) (hl 2)
    (fun l hb h2 ↦ (update_zero_le ht _ _).trans (by
      rw [fixedCoupling, ite_eq_right hb]
      exact ha _ h2))
    (fun l hb h2 ↦ (update_zero_le ht _ _).trans (by
      rw [fixedCoupling, ite_eq_right hb, h2])) hx₀ p
  have h2 : without (innerLinks n) (Function.update (fixedCoupling n tp tl) (.inl p) 0) =
      Sum.elim s fun l ↦ if l ∈ surfaceLinks n then 1 else 0 := funext fun e ↦ by
    rcases e with p' | l
    · rw [without, ite_eq_right (by simp [innerLinks]), Sum.elim_inl, hs, Function.update_apply,
        Function.update_apply]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl
    · rw [Sum.elim_inr, without, Function.update_of_ne (by simp), fixedCoupling]
      by_cases hb : IsBoundary l <;> simp [innerLinks, surfaceLinks, hb]
  -- free links
  have h3 : coupledMean (boxSet n)
      (Sum.elim s fun l ↦ if l ∈ (∅ : Finset (BoxLink n)) then 1 else 0)
        (spin (boxSet n (.inl p))) ≤
        coupledMean (boxSet n) (Function.update (freeCoupling n tp tl) (.inl p) 0)
          (spin (boxSet n (.inl p))) := by
    have hf := freeCoupling_nonneg (n := n) hp0 hl
    refine SpinClusters.coupledMean_spin_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦
      (update_zero_le hf _ e).trans (freeCoupling_le_one hp1 hl1 e)) _
    · rcases e with p' | l
      · exact hs0 p'
      · simp
    · rcases e with p' | l
      · rw [Sum.elim_inl, hs, Function.update_apply, Function.update_apply]
        exact (if_congr Sum.inl_injective.eq_iff.symm rfl rfl).le
      · simpa using update_zero_nonneg hf (.inl p) (.inr l)
  have h4 := fun D ↦ coupledMean_fixed_eq (fun p' : BoxPlaq n ↦ boxSet n (.inl p')) D s
    (boxSet n (.inl p))
  rw [← boxSet_eq_elim] at h4
  rw [h2, h4] at h1
  rw [h4] at h3
  -- the plaquettes in the surface
  have h5 := coupledMean_congr_of_empty
    (S := fun p' : BoxPlaq n ↦ boxSet n (.inl p') \ surfaceLinks n)
    (t' := fun p' ↦ if plaqSrc p' ≠ none ∧ plaqDst p' ≠ none then s p' else 0) hs0 (fun p' ↦ by
      by_cases hb : plaqSrc p' ≠ none ∧ plaqDst p' ≠ none
      · exact .inl (ite_eq_left hb)
      · exact .inr ⟨boxSet_sdiff_surfaceLinks (by
          by_contra h6
          exact hb (not_isBoundaryPlaq_iff.1 h6)), ite_eq_right hb⟩)
      (spin (boxSet n (.inl p) \ surfaceLinks n))
  have h6 := coupledMean_sub_le_dual (o := none) (isExactOn_free n) (isExactOn_fixed n)
    (t' := fun p' ↦ if plaqSrc p' ≠ none ∧ plaqDst p' ≠ none then s p' else 0) hs0 hs1
    (i := p) (Function.update_self _ _ _) (fun p' hp' ↦ by
      rw [hs, Function.update_of_ne hp']
      exact hp _) (not_isBoundaryPlaq_iff.1 hpb) fun p' ↦ rfl
  have h7 : dualCoupling univ s p = exteriorCoupling n tp p := funext fun p' ↦ by
    rw [dualCoupling, exteriorCoupling]
    by_cases hp' : p' = p
    · simp [hp']
    · rw [ite_eq_left ⟨mem_univ _, hp'⟩, ite_eq_right hp', hs, Function.update_of_ne hp']
  rw [h5, h7] at h6
  rw [oscillation]
  linarith

end LGT.CubicCells

end
