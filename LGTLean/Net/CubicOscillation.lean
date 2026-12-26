/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CubicCells
import LGTLean.Net.ShellComparison

/-!
# The influence of the outside on a cell of a box

* `LGT.SpinClusters.openProb_eq` — an element with the coupling `t` is open with the probability
  `t/(1 + t) (1 + ⟨σ_{S i}⟩)`.
* `LGT.SpinClusters.IsBox.openProb_sub_le` — **let all elements outside a box be revealed, with any
  values. Then the probability that an element `i` of the box is open changes by at most
  `t_i (1 - t_i) φ`** when more outside elements are open, where `φ` is the change of the mean of
  `σ_{S i}` in the box, without the coupling of `i`, between free and fixed spins at the boundary.
  For the couplings `tanh (Δ b)` in space and `e^{-2 Δ κ}` in time `t (1 - t)` is of the order of
  the time step `Δ`.
* `LGT.CubicCells.isBox_sub` — a box at any place in a larger box, and
  `LGT.CubicCells.openProb_sub_le` — the statement for it.

This is the hypothesis `hosc` of `LGT.SpinClusters.openProb_sub_le_exp`
(`LGTLean/Net/ShellIteration.lean`), with `c i = t_i (1 - t_i)`.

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

/-- The probability `p = 2t/(1 + t)` of the coupling `t`. -/
def couplingProb (t : E → ℝ) (e : E) : ℝ := 2 * t e / (1 + t e)

theorem couplingProb_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (e : E) :
    0 ≤ couplingProb t e := (two_mul_div_mem (ht e) (ht1 e)).1

theorem couplingProb_le_one (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (e : E) :
    couplingProb t e ≤ 1 := (two_mul_div_mem (ht e) (ht1 e)).2

/-- **The probability that an element is open.** -/
theorem openProb_eq (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (i : E) :
    openProb S (couplingProb t) i = t i / (1 + t i) * (1 + coupledMean S t (spin (S i))) := by
  classical
  set p := couplingProb t with hp
  have hp0 := couplingProb_nonneg ht ht1
  have hp1 := couplingProb_le_one ht ht1
  have hZ := sum_weight_pos_of_mem (S := S) hp0 hp1
  have hmean : coupledMean S t (spin (S i)) =
      mean S p fun O ↦ if indicatorTwo (S i) ∈ openSpan S O then 1 else 0 := coupledMean_eq ht (S i)
  -- pairs of sets with and without `i`
  have hpair : ∀ F : Finset E → ℝ, ∑ O, F O * weight S p O =
      ∑ O with i ∉ O, (F (insert i O) * weight S p (insert i O) + F O * weight S p O) := fun F ↦ by
    rw [← sum_filter_add_sum_filter_not univ (fun O : Finset E ↦ i ∉ O), sum_add_distrib, add_comm]
    congr 1
    refine sum_nbij' (fun O ↦ O.erase i) (fun O ↦ insert i O) (fun O hO ↦ ?_) (fun O hO ↦ ?_)
      (fun O hO ↦ ?_) (fun O hO ↦ ?_) fun O hO ↦ ?_
    · exact mem_filter.2 ⟨mem_univ _, notMem_erase i O⟩
    · exact mem_filter.2 ⟨mem_univ _, not_not.2 (mem_insert_self i O)⟩
    · exact insert_erase (not_not.1 (mem_filter.1 hO).2)
    · exact erase_insert (mem_filter.1 hO).2
    · rw [insert_erase (not_not.1 (mem_filter.1 hO).2)]
  have h1t : 0 < 1 + t i := by linarith [ht i]
  have hpi : t i / (1 + t i) = p i / 2 := by
    rw [hp, couplingProb]
    field_simp
  have hone : 1 + mean S p (fun O ↦ if indicatorTwo (S i) ∈ openSpan S O then 1 else 0) =
      mean S p fun O ↦ 1 + if indicatorTwo (S i) ∈ openSpan S O then 1 else 0 := by
    rw [mean_add, mean_const hp0 hp1]
  rw [hpi, hmean, hone, ← mean_const_mul, openProb, mean, mean, hpair, hpair]
  congr 1
  refine sum_congr rfl fun O hO ↦ ?_
  have hi : i ∉ O := (mem_filter.1 hO).2
  have h1 := one_sub_mul_weight_insert (S := S) (p := p) hi
  have h2 : indicatorTwo (S i) ∈ openSpan S (insert i O) :=
    Submodule.subset_span ⟨i, mem_coe.2 (mem_insert_self i O), rfl⟩
  rw [ite_eq_left (mem_insert_self i O), ite_eq_right hi, ite_eq_left h2]
  split_ifs at h1 ⊢ <;> linarith

/-- The outside elements as couplings. -/
theorem outerValues_couplingProb (K : Finset E) (t : E → ℝ) (η : Finset E) :
    outerValues K (couplingProb t) η = couplingProb (outerValues K t η) := funext fun e ↦ by
  unfold couplingProb outerValues
  split_ifs <;> norm_num

variable {V' E' : Type*} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
  {S' : E' → Finset V'} {ι : V' ↪ V} {j : E' ↪ E}

/-- The change of the mean of `σ_{S i}`, without the coupling of `i`, between two couplings. -/
def oscillation (S : E → Finset V) (t t' : E → ℝ) (i : E) : ℝ :=
  coupledMean S (Function.update t' i 0) (spin (S i)) -
    coupledMean S (Function.update t i 0) (spin (S i))

/-- **The influence of the outside.** `u'` are the couplings of the box with the boundary fixed. -/
theorem IsBox.openProb_sub_le (hbox : IsBox S' S ι j) (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1)
    {u' : E' → ℝ} (hu : ∀ e', t (j e') ≤ u' e') (hu1 : ∀ e', u' e' ≤ 1)
    (hfix : ∀ v, (∀ v', ι v' ≠ v) → ∃ e, S e = {v})
    (hout : ∀ e, (∀ e', j e' ≠ e) → ∀ v', ι v' ∈ S e → ∃ e', S' e' = {v'} ∧ u' e' = 1)
    {i : E'} (hi : u' i = t (j i)) (η η' : Finset E) :
    openProb S (outerValues (univ.map j) (couplingProb t) η') (j i) -
        openProb S (outerValues (univ.map j) (couplingProb t) η) (j i) ≤
      t (j i) * (1 - t (j i)) * oscillation S' (t ∘ j) u' i := by
  have hK : ∀ e', j e' ∈ univ.map j := fun e' ↦ mem_map_of_mem j (mem_univ e')
  have h0 := fun η ↦ outerValues_nonneg (univ.map j) ht η
  have h1 := fun η ↦ outerValues_le_one (univ.map j) ht1 η
  have hin : ∀ η, outerValues (univ.map j) t η ∘ j = t ∘ j := fun η ↦ funext fun e' ↦
    ite_eq_left (hK e')
  have hii : ∀ η, outerValues (univ.map j) t η (j i) = t (j i) := fun η ↦ ite_eq_left (hK i)
  have hmem : ∀ η, coupledMean S (outerValues (univ.map j) t η) (spin (S (j i))) ∈
      Set.Icc (coupledMean S' (t ∘ j) (spin (S' i))) (coupledMean S' u' (spin (S' i))) := fun η ↦ by
    have h2 := hbox.coupledMean_mem_Icc (h0 η) (h1 η) (u' := u') (fun e' ↦ by
      rw [show outerValues (univ.map j) t η (j e') = t (j e') from ite_eq_left (hK e')]
      exact hu e') hu1 hfix hout (S' i)
    rwa [hin, ← hbox.map_eq] at h2
  have h2 := coupledMean_field_sub_le_mul (S := S') (t := t ∘ j) (t' := u') (fun e' ↦ ht _) hu hu1
    (e₀ := i) hi
  rw [outerValues_couplingProb, outerValues_couplingProb, openProb_eq (h0 η') (h1 η'),
    openProb_eq (h0 η) (h1 η), hii, hii, ← mul_sub]
  have h3 : 0 ≤ t (j i) := ht _
  have h4 : 0 < 1 + t (j i) := by linarith
  have h5 : 1 + coupledMean S (outerValues (univ.map j) t η') (spin (S (j i))) -
      (1 + coupledMean S (outerValues (univ.map j) t η) (spin (S (j i)))) ≤
        (1 - t (j i) ^ 2) * oscillation S' (t ∘ j) u' i := by
    have h6 := (hmem η').2
    have h7 := (hmem η).1
    simp only [Function.comp_apply] at h2
    unfold oscillation
    linarith
  refine (mul_le_mul_of_nonneg_left h5 (div_nonneg h3 h4.le)).trans (le_of_eq ?_)
  field_simp
  ring

end LGT.SpinClusters

namespace LGT.CubicCells

open LGT.SpinClusters

variable {n s : Fin 3 → ℕ}

/-! ### A box in a larger box -/

/-- The place of a vertex of the smaller box. -/
def subPlace (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) (x : BoxVertex s) : BoxVertex n :=
  fun j ↦ ⟨o j + x j, by have := (x j).isLt; have := h j; omega⟩

theorem subPlace_injective (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) :
    Function.Injective (subPlace o h) := fun x y hxy ↦ funext fun j ↦ Fin.ext (by
  have h1 := congrArg Fin.val (congrFun hxy j)
  simp only [subPlace] at h1
  omega)

theorem subPlace_boxShift (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) (x : BoxVertex s) (i : Fin 3)
    (hx : (x i : ℕ) < s i) (hx' : (subPlace o h x i : ℕ) < n i) :
    subPlace o h (boxShift x i hx) = boxShift (subPlace o h x) i hx' := by
  funext j
  by_cases hj : j = i
  · subst hj
    refine Fin.ext ?_
    simp only [subPlace, boxShift, Function.update_self]
    omega
  · simp only [subPlace, boxShift, Function.update_of_ne hj]

/-- The links of the smaller box. -/
def subLink (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) : BoxLink s ↪ BoxLink n where
  toFun l := ⟨(subPlace o h l.val.1, l.val.2), by
    have h1 := l.property
    have h2 := h l.val.2
    change o l.val.2 + l.val.1 l.val.2 < n l.val.2
    omega⟩
  inj' l l' hl := by
    have h1 := congrArg Subtype.val hl
    exact Subtype.ext (Prod.ext (subPlace_injective o h (Prod.ext_iff.1 h1).1)
      (Prod.ext_iff.1 h1).2)

/-- The plaquettes of the smaller box. -/
def subPlaq (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) : BoxPlaq s ↪ BoxPlaq n where
  toFun p := ⟨(subPlace o h p.val.1, p.val.2), by
    have h1 := p.property
    have h2 := h (p.val.2 + 1)
    have h3 := h (p.val.2 + 2)
    change o (p.val.2 + 1) + p.val.1 (p.val.2 + 1) < n (p.val.2 + 1) ∧
      o (p.val.2 + 2) + p.val.1 (p.val.2 + 2) < n (p.val.2 + 2)
    omega⟩
  inj' p p' hp := by
    have h1 := congrArg Subtype.val hp
    exact Subtype.ext (Prod.ext (subPlace_injective o h (Prod.ext_iff.1 h1).1)
      (Prod.ext_iff.1 h1).2)

/-- The cells of the smaller box. -/
def subCell (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) :
    BoxPlaq s ⊕ BoxLink s ↪ BoxPlaq n ⊕ BoxLink n :=
  (subPlaq o h).sumMap (subLink o h)

/-- **A box in a larger box.** -/
theorem isBox_sub (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) :
    IsBox (boxSet s) (boxSet n) (subLink o h) (subCell o h) := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with p | l
  · change ({_, _, _, _} : Finset (BoxLink n)) = (({_, _, _, _} : Finset (BoxLink s))).map _
    simp only [map_insert, map_singleton]
    have hB : subLink o h (plaqLinkB p) = plaqLinkB (subPlaq o h p) :=
      Subtype.ext (Prod.ext (subPlace_boxShift o h _ _ p.property.1 (subPlaq o h p).property.1) rfl)
    have hC : subLink o h (plaqLinkC p) = plaqLinkC (subPlaq o h p) :=
      Subtype.ext (Prod.ext (subPlace_boxShift o h _ _ p.property.2 (subPlaq o h p).property.2) rfl)
    rw [hB, hC]
    rfl
  · change ({_} : Finset (BoxLink n)) = ({_} : Finset (BoxLink s)).map _
    rw [map_singleton]

theorem boxShift_injective {x y : BoxVertex n} {i : Fin 3} {hx : (x i : ℕ) < n i}
    {hy : (y i : ℕ) < n i} (h : boxShift x i hx = boxShift y i hy) : x = y := by
  funext j
  have h1 := congrFun h j
  by_cases hj : j = i
  · subst hj
    simp only [boxShift, Function.update_self, Fin.mk.injEq, add_left_inj] at h1
    exact Fin.ext h1
  · simpa only [boxShift, Function.update_of_ne hj] using h1

/-- A plaquette with a link in the interior of the smaller box belongs to it. -/
theorem isBoundary_of_mem_sub (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j) (p : BoxPlaq n)
    (hp : ∀ e', subCell o h e' ≠ .inl p) (l : BoxLink s)
    (hl : subLink o h l ∈ boxSet n (.inl p)) : IsBoundary l := by
  by_contra hint
  obtain ⟨⟨x, i⟩, hx⟩ := l
  obtain ⟨⟨y, k⟩, hy⟩ := p
  have hint' : ∀ j, j ≠ i → (x j : ℕ) ≠ 0 ∧ (x j : ℕ) ≠ s j := fun j hj ↦
    ⟨fun h ↦ hint ⟨j, hj, .inl h⟩, fun h ↦ hint ⟨j, hj, .inr h⟩⟩
  have hlt : ∀ j, (x j : ℕ) < s j := fun j ↦ by
    by_cases hj : j = i
    · rw [hj]; exact hx
    · have h1 := (hint' j hj).2
      have h2 := (x j).isLt
      omega
  have hlt' : ∀ (z : BoxVertex s) j, (z j : ℕ) < s j → (subPlace o h z j : ℕ) < n j :=
    fun z j hz ↦ by
      have := h j
      change o j + z j < n j
      omega
  obtain ⟨-, -, hk⟩ := fin_ne k
  have key : ∀ z : BoxVertex s, (z (k + 1) : ℕ) < s (k + 1) → (z (k + 2) : ℕ) < s (k + 2) →
      subPlace o h z ≠ y := fun z h1 h2 hz ↦ hp (.inl ⟨(z, k), h1, h2⟩) (congrArg Sum.inl
        (Subtype.ext (Prod.ext hz rfl)))
  have hmem : subLink o h ⟨(x, i), hx⟩ ∈ ({plaqLinkA ⟨(y, k), hy⟩, plaqLinkB ⟨(y, k), hy⟩,
      plaqLinkC ⟨(y, k), hy⟩, plaqLinkD ⟨(y, k), hy⟩} : Finset (BoxLink n)) := hl
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1 | h1 <;>
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (congrArg Subtype.val h1)
  · exact key x (hlt _) (hlt _) h2
  · have hi : i = k + 2 := h3
    subst hi
    obtain ⟨z, hz, hzx, hzj⟩ := exists_boxShift_eq x (k + 1) (hint' _ hk).1
    refine key z hz (by rw [hzj _ hk.symm]; exact hlt _) ?_
    have h4 : subPlace o h x = boxShift y (k + 1) hy.1 := h2
    rw [← hzx, subPlace_boxShift o h z _ hz (hlt' z _ hz)] at h4
    exact boxShift_injective h4
  · have hi : i = k + 1 := h3
    subst hi
    obtain ⟨z, hz, hzx, hzj⟩ := exists_boxShift_eq x (k + 2) (hint' _ hk.symm).1
    refine key z (by rw [hzj _ hk]; exact hlt _) hz ?_
    have h4 : subPlace o h x = boxShift y (k + 2) hy.2 := h2
    rw [← hzx, subPlace_boxShift o h z _ hz (hlt' z _ hz)] at h4
    exact boxShift_injective h4
  · exact key x (hlt _) (hlt _) h2

/-- A cell is a link in the boundary. -/
def IsBoundaryCell : BoxPlaq n ⊕ BoxLink n → Prop
  | .inl _ => False
  | .inr l => IsBoundary l

/-- **The influence of the outside of a box on a cell in it.** The cells outside the smaller box are
revealed, with any values. -/
theorem openProb_sub_le {tp tl : Fin 3 → ℝ} (hp : ∀ k, 0 ≤ tp k) (hp1 : ∀ k, tp k ≤ 1)
    (hl : ∀ i, 0 ≤ tl i) (hl1 : ∀ i, tl i ≤ 1) (o : Fin 3 → ℕ) (h : ∀ j, o j + s j ≤ n j)
    {i : BoxPlaq s ⊕ BoxLink s} (hi : ¬ IsBoundaryCell i) (η η' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    openProb (boxSet n) (outerValues (univ.map (subCell o h))
        (couplingProb (freeCoupling n tp tl)) η') (subCell o h i) -
      openProb (boxSet n) (outerValues (univ.map (subCell o h))
        (couplingProb (freeCoupling n tp tl)) η) (subCell o h i) ≤
      freeCoupling s tp tl i * (1 - freeCoupling s tp tl i) *
        oscillation (boxSet s) (freeCoupling s tp tl) (fixedCoupling s tp tl) i := by
  have hcomp : freeCoupling n tp tl ∘ subCell o h = freeCoupling s tp tl :=
    funext fun e ↦ by rcases e with p | l <;> rfl
  have hle : ∀ e, freeCoupling s tp tl e ≤ fixedCoupling s tp tl e ∧ fixedCoupling s tp tl e ≤ 1 :=
    fun e ↦ by
      rcases e with p | l
      · exact ⟨le_rfl, hp1 _⟩
      · change tl l.val.2 ≤ (if IsBoundary l then 1 else tl l.val.2) ∧
          (if IsBoundary l then 1 else tl l.val.2) ≤ 1
        split_ifs
        exacts [⟨hl1 _, le_rfl⟩, ⟨le_rfl, hl1 _⟩]
  have h1 := (isBox_sub o h).openProb_sub_le (t := freeCoupling n tp tl)
    (u' := fixedCoupling s tp tl) (fun e ↦ by rcases e with p | l; exacts [hp _, hl _])
    (fun e ↦ by rcases e with p | l; exacts [hp1 _, hl1 _])
    (fun e ↦ by rw [← Function.comp_apply (f := freeCoupling n tp tl), hcomp]; exact (hle e).1)
    (fun e ↦ (hle e).2) (fun v _ ↦ ⟨.inr v, rfl⟩) (fun e he v hv ↦ by
      refine ⟨.inr v, rfl, ite_eq_left ?_⟩
      rcases e with p | l
      · exact isBoundary_of_mem_sub o h p he v hv
      · exact (he (.inr v) (congrArg Sum.inr (mem_singleton.1 hv))).elim) (i := i) (by
      rw [← Function.comp_apply (f := freeCoupling n tp tl), hcomp]
      rcases i with p | l
      · rfl
      · exact ite_eq_right hi) η η'
  rw [hcomp, ← Function.comp_apply (f := freeCoupling n tp tl) (g := subCell o h), hcomp] at h1
  exact h1

end LGT.CubicCells

end
