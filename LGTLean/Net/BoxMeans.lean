/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpinClusters

/-!
# Means of products of spins between a box with free and with fixed spins outside

Couplings `0 ≤ t_e ≤ 1` of products of the spins in arbitrary sets `S e`. The value `t = 1` for a
single spin fixes it to `+1`.

* `LGT.SpinClusters.coupledMean_spin_mono` — the mean of a product of spins increases with the
  couplings, also up to `t = 1`.
* `LGT.SpinClusters.IsBox` — a smaller system with spins `V'` and sets `S'` inside of `(V, S)`.
* `LGT.SpinClusters.IsBox.coupledMean_free` — if all couplings outside are zero, the mean is that
  of the smaller system.
* `LGT.SpinClusters.IsBox.coupledMean_fixed` — the same if all spins outside, and those at the
  boundary, are fixed.
* `LGT.SpinClusters.IsBox.coupledMean_mem_Icc` — **the sandwich**: the mean is between those of the
  box with free and with fixed spins at the boundary. So the means in two systems that contain the
  same box with the same couplings inside differ by at most the difference of these two.
* `LGT.SpinClusters.coupledMean_field_sub_le` — an external field on the observed spin itself only
  lowers the difference of two means.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {S : E → Finset V}
  {t t' : E → ℝ}

/-- **The means increase with the couplings**, up to `t = 1`. -/
theorem coupledMean_spin_mono (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e) (ht1 : ∀ e, t' e ≤ 1)
    (A : Finset V) : coupledMean S t (spin A) ≤ coupledMean S t' (spin A) := by
  classical
  have ht' : ∀ e, 0 ≤ t' e := fun e ↦ (ht e).trans (htt e)
  have htl : ∀ e, t e ≤ 1 := fun e ↦ (htt e).trans (ht1 e)
  rw [coupledMean_eq ht, coupledMean_eq ht', div_le_div_iff₀ (sum_weight_pos ht htl)
    (sum_weight_pos ht' ht1)]
  have h1 := holley (S := S) (p := fun e ↦ 2 * t e / (1 + t e))
    (p' := fun e ↦ 2 * t' e / (1 + t' e))
    (F := fun O ↦ if indicatorTwo A ∈ openSpan S O then 1 else 0) (A := fun _ ↦ 1)
    (B := fun _ ↦ 1) (fun e ↦ (two_mul_div_mem (ht e) (htl e)).1)
    (fun e ↦ (two_mul_div_mem (ht' e) (ht1 e)).2) (fun e ↦ by
      have h2 := ht e
      have h3 := ht' e
      have h4 := htt e
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith)
    (fun O ↦ by split_ifs <;> norm_num) (fun O O' h ↦ by
      dsimp only
      split_ifs with h2 h3
      exacts [le_rfl, (h3 (openSpan_mono S h h2)).elim, zero_le_one, le_rfl])
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) fun _ _ ↦ le_rfl
  simp only [one_mul] at h1
  linarith

/-! ### A system inside of another one -/

variable {V' E' : Type*} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']

/-- A system of spins `V'` with the sets `S'` inside of `(V, S)`. -/
structure IsBox (S' : E' → Finset V') (S : E → Finset V) (ι : V' ↪ V) (j : E' ↪ E) : Prop where
  map_eq : ∀ e, S (j e) = (S' e).map ι

/-- A configuration of the box, continued by `+1`. -/
def extend (ι : V' ↪ V) (σ : V' → ℤˣ) (v : V) : ℤˣ :=
  if h : ∃ v', ι v' = v then σ h.choose else 1

theorem extend_apply (ι : V' ↪ V) (σ : V' → ℤˣ) (v : V') : extend ι σ (ι v) = σ v := by
  have h : ∃ v', ι v' = ι v := ⟨v, rfl⟩
  rw [extend, dite_eq_left h, ι.injective h.choose_spec]

theorem extend_of_notMem (ι : V' ↪ V) (σ : V' → ℤˣ) {v : V} (h : ∀ v', ι v' ≠ v) :
    extend ι σ v = 1 := dite_eq_right fun ⟨v', h'⟩ ↦ h v' h'

theorem spin_map (ι : V' ↪ V) (A : Finset V') (σ : V → ℤˣ) :
    spin (A.map ι) σ = spin A (σ ∘ ι) := by
  rw [spin, spin, prod_map]
  rfl

variable {S' : E' → Finset V'} {ι : V' ↪ V} {j : E' ↪ E}

/-- A product over `E` as a product over the box and the rest. -/
theorem prod_eq_mul_prod_compl (j : E' ↪ E) (f : E → ℝ) :
    ∏ e, f e = (∏ e', f (j e')) * ∏ e ∈ (univ.map j)ᶜ, f e := by
  rw [← prod_mul_prod_compl (univ.map j) f, prod_map]

namespace IsBox

variable (hbox : IsBox S' S ι j)
include hbox

/-- **Free spins outside.** -/
theorem coupledMean_free (h0 : ∀ e, (∀ e', j e' ≠ e) → t e = 0) (A : Finset V') :
    coupledMean S t (spin (A.map ι)) = coupledMean S' (t ∘ j) (spin A) := by
  have hw : ∀ σ : V → ℤˣ, coupledWeight S t σ = coupledWeight S' (t ∘ j) (σ ∘ ι) := fun σ ↦ by
    rw [coupledWeight, prod_eq_mul_prod_compl j, prod_eq_one (s := (univ.map j)ᶜ) fun e he ↦ by
      rw [h0 e fun e' h ↦ mem_compl.1 he (mem_map.2 ⟨e', mem_univ _, h⟩), zero_mul, add_zero],
      mul_one, coupledWeight]
    exact prod_congr rfl fun e' _ ↦ by rw [hbox.map_eq, spin_map]; rfl
  -- every configuration of the box has the same number of continuations
  have hsum : ∀ f : (V' → ℤˣ) → ℝ, ∑ σ : V → ℤˣ, f (σ ∘ ι) =
      (univ.filter fun η : V → ℤˣ ↦ η ∘ ι = 1).card * ∑ σ', f σ' := fun f ↦ by
    have h1 : ∀ σ', (univ.filter fun σ : V → ℤˣ ↦ σ ∘ ι = σ').card =
        (univ.filter fun η : V → ℤˣ ↦ η ∘ ι = 1).card := fun σ' ↦ by
      have hsq : ∀ σ : V → ℤˣ, σ * extend ι σ' * extend ι σ' = σ := fun σ ↦ by
        rw [mul_assoc, show extend ι σ' * extend ι σ' = 1 from funext fun _ ↦
          Int.units_mul_self _, mul_one]
      have hres : ∀ σ : V → ℤˣ, (σ * extend ι σ') ∘ ι = (σ ∘ ι) * σ' := fun σ ↦ funext fun v ↦ by
        simp only [Function.comp_apply, Pi.mul_apply, extend_apply]
      refine card_bij' (fun σ _ ↦ σ * extend ι σ') (fun σ _ ↦ σ * extend ι σ') (fun σ hσ ↦ ?_)
        (fun σ hσ ↦ ?_) (fun σ _ ↦ hsq σ) fun σ _ ↦ hsq σ
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [hres, (mem_filter.1 hσ).2]
        exact funext fun _ ↦ Int.units_mul_self _
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [hres, (mem_filter.1 hσ).2, one_mul]
    rw [← sum_fiberwise (s := univ) (g := fun σ : V → ℤˣ ↦ σ ∘ ι), mul_sum]
    refine sum_congr rfl fun σ' _ ↦ ?_
    rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2], sum_const, h1, nsmul_eq_mul]
  have hne : ((univ.filter fun η : V → ℤˣ ↦ η ∘ ι = 1).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 ⟨(1 : V → ℤˣ), mem_filter.2 ⟨mem_univ _, by
      funext v
      rfl⟩⟩).ne'
  have e1 := hsum fun σ' ↦ spin A σ' * coupledWeight S' (t ∘ j) σ'
  have e2 := hsum (coupledWeight S' (t ∘ j))
  rw [coupledMean, coupledMean]
  simp only [hw, spin_map]
  rw [e1, e2, mul_div_mul_left _ _ hne]

/-- **Fixed spins outside.** All spins outside the box are fixed, and the elements outside the box
contain only fixed spins. -/
theorem coupledMean_fixed (ht : ∀ e, 0 ≤ t e)
    (hfix : ∀ v, (∀ v', ι v' ≠ v) → ∃ e, S e = {v} ∧ t e = 1)
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ v', ι v' ∈ S e → ∃ e', S' e' = {v'} ∧ t (j e') = 1)
    (A : Finset V') :
    coupledMean S t (spin (A.map ι)) = coupledMean S' (t ∘ j) (spin A) := by
  -- a fixed spin
  have hone : ∀ (σ : V → ℤˣ) (v : V), (∃ e, S e = {v} ∧ t e = 1) → coupledWeight S t σ ≠ 0 →
      σ v = 1 := fun σ v ⟨e, he, hte⟩ hσ ↦ by
    by_contra h
    refine hσ (prod_eq_zero (mem_univ e) ?_)
    rw [he, hte, spin, prod_singleton, (Int.units_eq_one_or (σ v)).resolve_left h]
    norm_num
  have hone' : ∀ (σ : V' → ℤˣ) (v : V'), (∃ e', S' e' = {v} ∧ t (j e') = 1) →
      coupledWeight S' (t ∘ j) σ ≠ 0 → σ v = 1 := fun σ v ⟨e, he, hte⟩ hσ ↦ by
    by_contra h
    refine hσ (prod_eq_zero (mem_univ e) ?_)
    rw [he, Function.comp_apply, hte, spin, prod_singleton,
      (Int.units_eq_one_or (σ v)).resolve_left h]
    norm_num
  set C := ∏ e ∈ (univ.map j)ᶜ, (1 + t e) with hC
  have hC0 : C ≠ 0 := prod_ne_zero_iff.2 fun e _ ↦ by linarith [ht e]
  have hcomp : ∀ σ' : V' → ℤˣ, extend ι σ' ∘ ι = σ' := fun σ' ↦ funext fun v ↦ extend_apply ι σ' v
  have hw : ∀ σ' : V' → ℤˣ,
      coupledWeight S t (extend ι σ') = C * coupledWeight S' (t ∘ j) σ' := fun σ' ↦ by
    have h1 : ∏ e', (1 + t (j e') * spin (S (j e')) (extend ι σ')) =
        coupledWeight S' (t ∘ j) σ' :=
      prod_congr rfl fun e' _ ↦ by rw [hbox.map_eq, spin_map, hcomp]; rfl
    rw [coupledWeight, prod_eq_mul_prod_compl j, h1]
    by_cases h2 : coupledWeight S' (t ∘ j) σ' = 0
    · rw [h2, zero_mul, mul_zero]
    · rw [mul_comm]
      congr 1
      refine prod_congr rfl fun e he ↦ ?_
      have h3 : spin (S e) (extend ι σ') = 1 := prod_eq_one fun v hv ↦ by
        by_cases h4 : ∃ v', ι v' = v
        · obtain ⟨v', rfl⟩ := h4
          rw [extend_apply, hone' σ' v' (hout e (fun e' h ↦ mem_compl.1 he
            (mem_map.2 ⟨e', mem_univ _, h⟩)) v' hv) h2]
          norm_num
        · push Not at h4
          rw [extend_of_notMem ι σ' h4]
          norm_num
      rw [h3, mul_one]
  have hsum : ∀ f : (V → ℤˣ) → ℝ, ∑ σ, f σ * coupledWeight S t σ =
      ∑ σ', f (extend ι σ') * coupledWeight S t (extend ι σ') := fun f ↦ by
    have hinj : Function.Injective (extend ι) := fun σ τ h ↦ by rw [← hcomp σ, h, hcomp]
    rw [← sum_image (s := univ) (g := extend ι) (f := fun σ ↦ f σ * coupledWeight S t σ)
      fun _ _ _ _ h ↦ hinj h]
    symm
    refine sum_subset (subset_univ _) fun σ _ hσ ↦ ?_
    by_cases h1 : coupledWeight S t σ = 0
    · rw [h1, mul_zero]
    · refine (hσ (mem_image.2 ⟨σ ∘ ι, mem_univ _, funext fun v ↦ ?_⟩)).elim
      by_cases h4 : ∃ v', ι v' = v
      · obtain ⟨v', rfl⟩ := h4
        rw [extend_apply]
        rfl
      · push Not at h4
        rw [extend_of_notMem ι _ h4, hone σ v (hfix v h4) h1]
  have e1 := hsum (spin (A.map ι))
  have e2 := hsum fun _ ↦ 1
  simp only [one_mul] at e2
  rw [coupledMean, coupledMean, e1, e2]
  simp only [hw, spin_map, hcomp]
  rw [← mul_sum, sum_congr rfl fun σ' _ ↦ mul_left_comm _ C _, ← mul_sum,
    mul_div_mul_left _ _ hC0]

/-- **The mean between free and fixed spins outside the box.** `u` are the couplings of the box,
`u'` those with the boundary fixed. -/
theorem coupledMean_mem_Icc (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) {u' : E' → ℝ}
    (hu : ∀ e', t (j e') ≤ u' e') (hu1 : ∀ e', u' e' ≤ 1)
    (hfix : ∀ v, (∀ v', ι v' ≠ v) → ∃ e, S e = {v})
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ v', ι v' ∈ S e → ∃ e', S' e' = {v'} ∧ u' e' = 1)
    (A : Finset V') :
    coupledMean S t (spin (A.map ι)) ∈
      Set.Icc (coupledMean S' (t ∘ j) (spin A)) (coupledMean S' u' (spin A)) := by
  classical
  constructor
  · set s : E → ℝ := fun e ↦ if ∃ e', j e' = e then t e else 0 with hs
    have h1 : s ∘ j = t ∘ j := funext fun e' ↦ ite_eq_left ⟨e', rfl⟩
    rw [← h1, ← hbox.coupledMean_free (t := s) fun e he ↦ ite_eq_right fun ⟨e', h⟩ ↦ he e' h]
    refine coupledMean_spin_mono (fun e ↦ ?_) (fun e ↦ ?_) ht1 _ <;> rw [hs] <;> dsimp only <;>
      split_ifs
    exacts [ht e, le_rfl, le_rfl, ht e]
  · set s : E → ℝ := fun e ↦ if h : ∃ e', j e' = e then u' h.choose else 1 with hs
    have h1 : ∀ e', s (j e') = u' e' := fun e' ↦ by
      have h : ∃ e'', j e'' = j e' := ⟨e', rfl⟩
      rw [hs]
      dsimp only
      rw [dite_eq_left h, j.injective h.choose_spec]
    have h2 : ∀ e, (∀ e', j e' ≠ e) → s e = 1 := fun e he ↦ dite_eq_right fun ⟨e', h⟩ ↦ he e' h
    have h3 : ∀ e, t e ≤ s e ∧ s e ≤ 1 := fun e ↦ by
      by_cases h : ∃ e', j e' = e
      · obtain ⟨e', rfl⟩ := h
        rw [h1]
        exact ⟨hu e', hu1 e'⟩
      · push Not at h
        rw [h2 e h]
        exact ⟨ht1 e, le_rfl⟩
    have h4 : s ∘ j = u' := funext h1
    rw [← h4, ← hbox.coupledMean_fixed (t := s) (fun e ↦ (ht e).trans (h3 e).1) (fun v hv ↦ ?_)
      fun e he v' hv' ↦ ?_]
    · exact coupledMean_spin_mono ht (fun e ↦ (h3 e).1) (fun e ↦ (h3 e).2) _
    · obtain ⟨e, he⟩ := hfix v hv
      refine ⟨e, he, h2 e fun e' h ↦ ?_⟩
      have h5 : v ∈ S (j e') := by rw [h, he]; exact mem_singleton_self v
      rw [hbox.map_eq] at h5
      obtain ⟨v', -, h6⟩ := mem_map.1 h5
      exact hv v' h6
    · obtain ⟨e', h5, h6⟩ := hout e he v' hv'
      exact ⟨e', h5, by rw [h1, h6]⟩

end IsBox

/-! ### The field on the observed spin -/

/-- **An external field on the observed product of spins** lowers the difference of two means. For
`x ≤ y` in `[0, ∞)` and `0 ≤ s`. -/
theorem field_sub_le {x y s : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    (y + s) / (1 + s * y) - (x + s) / (1 + s * x) ≤ y - x := by
  have h1 : 0 < 1 + s * x := by positivity
  have h2 : 0 < 1 + s * y := by have := hx.trans hxy; positivity
  have h3 : (y + s) / (1 + s * y) - (x + s) / (1 + s * x) =
      (y - x) * ((1 - s ^ 2) / ((1 + s * y) * (1 + s * x))) := by
    rw [div_sub_div _ _ h2.ne' h1.ne', ← mul_div_assoc]
    congr 1
    ring
  rw [h3]
  refine mul_le_of_le_one_right (sub_nonneg.2 hxy) ?_
  rw [div_le_one (by positivity)]
  have h4 : 0 ≤ s * y := mul_nonneg hs (hx.trans hxy)
  have h5 : 0 ≤ s * x := mul_nonneg hs hx
  nlinarith [sq_nonneg s, mul_nonneg h4 h5]

/-- The same with the factor `1 - s²`, which is of the order of the time step for the couplings
`s = e^{-2 Δ κ}` in time. -/
theorem field_sub_le_mul {x y s : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (y + s) / (1 + s * y) - (x + s) / (1 + s * x) ≤ (1 - s ^ 2) * (y - x) := by
  have hy := hx.trans hxy
  have h1 : 1 ≤ 1 + s * x := by linarith [mul_nonneg hs hx]
  have h2 : 1 ≤ 1 + s * y := by linarith [mul_nonneg hs hy]
  have h0 : 0 ≤ (1 - s ^ 2) * (y - x) :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ hs hs1)) (sub_nonneg.2 hxy)
  have h3 : (y + s) / (1 + s * y) - (x + s) / (1 + s * x) =
      ((1 - s ^ 2) * (y - x)) / ((1 + s * y) * (1 + s * x)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]
    congr 1
    ring
  rw [h3]
  exact div_le_self h0 (one_le_mul_of_one_le_of_one_le h2 h1)

/-- The mean with the coupling `t e₀` of the observed product and the mean without it. -/
theorem coupledMean_eq_field (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (e₀ : E) :
    coupledMean S t (spin (S e₀)) =
      (coupledMean S (Function.update t e₀ 0) (spin (S e₀)) + t e₀) /
        (1 + t e₀ * coupledMean S (Function.update t e₀ 0) (spin (S e₀))) := by
  set t₀ := Function.update t e₀ 0 with ht₀
  have h0 : ∀ e, 0 ≤ t₀ e := fun e ↦ by
    rw [ht₀, Function.update_apply]
    split_ifs
    exacts [le_rfl, ht e]
  have h1 : ∀ e, t₀ e ≤ 1 := fun e ↦ by
    rw [ht₀, Function.update_apply]
    split_ifs
    exacts [zero_le_one, ht1 e]
  have hZ := sum_coupledWeight_pos (S := S) h0 h1
  have hw : ∀ σ, coupledWeight S t σ = (1 + t e₀ * spin (S e₀) σ) * coupledWeight S t₀ σ :=
      fun σ ↦ by
    rw [coupledWeight, coupledWeight, ← mul_prod_erase _ _ (mem_univ e₀),
      ← mul_prod_erase univ (fun e ↦ 1 + t₀ e * spin (S e) σ) (mem_univ e₀), ht₀,
      Function.update_self, zero_mul, add_zero, one_mul]
    congr 1
    exact prod_congr rfl fun e he ↦ by rw [Function.update_of_ne (ne_of_mem_erase he)]
  set Z := ∑ σ, coupledWeight S t₀ σ with hZdef
  set X := ∑ σ, spin (S e₀) σ * coupledWeight S t₀ σ with hX
  have e1 : ∑ σ, coupledWeight S t σ = Z + t e₀ * X := by
    rw [hZdef, hX, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ by rw [hw]; ring
  have e2 : ∑ σ, spin (S e₀) σ * coupledWeight S t σ = X + t e₀ * Z := by
    rw [hZdef, hX, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    have h2 : spin (S e₀) σ * spin (S e₀) σ = 1 := by
      rcases spin_eq (S e₀) σ with h | h <;> rw [h] <;> norm_num
    rw [hw]
    linear_combination (t e₀ * coupledWeight S t₀ σ) * h2
  have h2 : Z ≠ 0 := hZ.ne'
  rw [coupledMean, coupledMean, e1, e2, ← hX, ← hZdef]
  have h3 : X / Z + t e₀ = (X + t e₀ * Z) / Z := by field_simp
  have h4 : 1 + t e₀ * (X / Z) = (Z + t e₀ * X) / Z := by field_simp
  rw [h3, h4, div_div_div_cancel_right₀ h2]

/-- **The field on the observed product can be dropped** in the difference of two means. -/
theorem coupledMean_field_sub_le (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e) (ht1 : ∀ e, t' e ≤ 1)
    {e₀ : E} (he₀ : t' e₀ = t e₀) :
    coupledMean S t' (spin (S e₀)) - coupledMean S t (spin (S e₀)) ≤
      coupledMean S (Function.update t' e₀ 0) (spin (S e₀)) -
        coupledMean S (Function.update t e₀ 0) (spin (S e₀)) := by
  have htl : ∀ e, t e ≤ 1 := fun e ↦ (htt e).trans (ht1 e)
  have h0 : ∀ e, 0 ≤ Function.update t e₀ 0 e := fun e ↦ by
    rw [Function.update_apply]
    split_ifs
    exacts [le_rfl, ht e]
  have h1 : ∀ e, Function.update t e₀ 0 e ≤ Function.update t' e₀ 0 e := fun e ↦ by
    rw [Function.update_apply, Function.update_apply]
    split_ifs
    exacts [le_rfl, htt e]
  have h2 : ∀ e, Function.update t' e₀ 0 e ≤ 1 := fun e ↦ by
    rw [Function.update_apply]
    split_ifs
    exacts [zero_le_one, ht1 e]
  rw [coupledMean_eq_field (fun e ↦ (ht e).trans (htt e)) ht1, coupledMean_eq_field ht htl, he₀]
  exact field_sub_le (coupledMean_nonneg h0 (fun e ↦ (h1 e).trans (h2 e)) (isPositive_spin _))
    (coupledMean_spin_mono h0 h1 h2 _) (ht e₀)

/-- The same with the factor `1 - t²`, `t` the coupling of the observed product. -/
theorem coupledMean_field_sub_le_mul (ht : ∀ e, 0 ≤ t e) (htt : ∀ e, t e ≤ t' e)
    (ht1 : ∀ e, t' e ≤ 1) {e₀ : E} (he₀ : t' e₀ = t e₀) :
    coupledMean S t' (spin (S e₀)) - coupledMean S t (spin (S e₀)) ≤ (1 - t e₀ ^ 2) *
      (coupledMean S (Function.update t' e₀ 0) (spin (S e₀)) -
        coupledMean S (Function.update t e₀ 0) (spin (S e₀))) := by
  have htl : ∀ e, t e ≤ 1 := fun e ↦ (htt e).trans (ht1 e)
  have h0 : ∀ e, 0 ≤ Function.update t e₀ 0 e := fun e ↦ by
    rw [Function.update_apply]
    split_ifs
    exacts [le_rfl, ht e]
  have h1 : ∀ e, Function.update t e₀ 0 e ≤ Function.update t' e₀ 0 e := fun e ↦ by
    rw [Function.update_apply, Function.update_apply]
    split_ifs
    exacts [le_rfl, htt e]
  have h2 : ∀ e, Function.update t' e₀ 0 e ≤ 1 := fun e ↦ by
    rw [Function.update_apply]
    split_ifs
    exacts [zero_le_one, ht1 e]
  rw [coupledMean_eq_field (fun e ↦ (ht e).trans (htt e)) ht1, coupledMean_eq_field ht htl, he₀]
  exact field_sub_le_mul (coupledMean_nonneg h0 (fun e ↦ (h1 e).trans (h2 e)) (isPositive_spin _))
    (coupledMean_spin_mono h0 h1 h2 _) (ht e₀) (htl e₀)

end LGT.SpinClusters

end
