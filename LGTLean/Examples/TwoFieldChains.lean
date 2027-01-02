/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterPressure
import LGTLean.Examples.TwoFieldGoodCells
import LGTLean.Net.ChainCount

/-!
# The weight of the chains of bad cells on the torus

The theory in two fields of a finite group `G` with `q = t ^ 1024` elements on the `L × L` torus,
`L = 2 ℓ`. Consider three copies of the histories of events with slabs of the length `τ`. For half a
slab let `α = τ a / 2`, `γ = τ J / 2`, `β = τ b / 2` be the couplings.

* `LGT.MatterCells.sum_boxes_le`: the weight of the histories in which given boxes are off.
* `LGT.MatterCells.sum_family_boxes_le`: the same for three copies.
* `LGT.MatterCells.chainBound_torus`: **the estimate `LGT.EventHistory.ChainBound` holds** with the
  rate `g`, if `39690 · e^{7 g τ / 2} ≤ t` and the couplings satisfy the conditions of
  `LGT.MatterCells.sum_off_le`. Here `39690 = 18 · 2205`, and each box has at most 2205 neighbours
  in a chain, in all copies. There is no condition on `L`.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard EventHistory Surface

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-- The histories of events on the torus. -/
abbrev TorusHistory (G : Type*) (L n : ℕ) : Type _ :=
  History ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) (Con L) G G n

/-- The weight of a history with `n` steps of the length `δ`. -/
def eventWeight (δ a b J h : ℝ) {L n : ℕ} [NeZero L] (x : TorusHistory G L n) : ℝ :=
  EventHistory.weight (gaugeLines G (squareTorus L))
    (twoFieldSat (squareTorus L) (squareTorusPlaquettes L))
    (((twoFieldRates G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) (ZMod L × ZMod L) a b J
      h).factors δ).toFactors n) x

/-! ### The conditions -/

/-- **The conditions on the couplings of half a slab.** -/
structure IsLarge (G : Type*) [Fintype G] (t α β γ M : ℝ) : Prop where
  one_le : 1 ≤ t
  card : t ^ 1024 = Fintype.card G
  links : 8 * Real.log (Fintype.card G) ≤ α
  links_le : α ≤ M
  vertices : 8 * Real.log (Fintype.card G) ≤ γ
  vertices_le : γ ≤ M
  plaquettes : 4 * Real.log (Fintype.card G) ≤ β
  size : 51 * M ≤ t ^ 8
  order : β + Real.log (Fintype.card G) < 2 * α

/-- For short steps confinement has a larger weight than topological order. -/
theorem IsLarge.eventually_order {t α β γ M : ℝ} (H : IsLarge G t α β γ M) :
    ∀ᶠ r : ℕ in atTop, Real.exp ((β + Real.log (Fintype.card G)) / r) ≤ (1 + α / r) ^ 2 := by
  set u := β + Real.log (Fintype.card G) with hu
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + α * s) ^ 2 - Real.exp (u * s)) (2 * α - u) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + α * s) ^ 2) (2 * α) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1).fun_pow 2
      simpa using this
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (u * s)) u 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul u).exp
      simpa using this
    exact h2.sub h3
  have h4 := VariableRates.eventually_pos h1 (by simp) (by linarith [H.order])
  have h5 := (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually h4
  filter_upwards [h5] with r h6
  simp only [comp_apply] at h6
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith

/-! ### One copy -/

/-- The number of the slabs of a closed history, in halves: one more slab joins its ends. -/
theorem closed_length (M₀ r : ℕ) :
    2 * (M₀ + 3) * r = steps (M₀ + 1) r + (2 * r - 1) + 1 - if r = 0 then 1 else 0 := by
  unfold steps
  split_ifs with h
  · subst h; simp
  · have : 2 * (M₀ + 3) * r = (M₀ + 1 + 1) * (2 * r) + 2 * r := by ring
    omega

open scoped Classical in
/-- **The weight of the histories in which given boxes are off.** -/
theorem sum_boxes_le {t a b J h τ M : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M) {M₀ r : ℕ} [NeZero r]
    (hM₀ : 1557 ≤ M₀) (hr : M ≤ r)
    (horder : Real.exp ((τ * b / 2 + Real.log (Fintype.card G)) / r) ≤ (1 + τ * a / 2 / r) ^ 2)
    (A : Finset ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2)))) :
    (∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e) *
      ∑ x : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r),
        (if ∀ c ∈ A, IsOff r c.1 (fun j ↦ eventPath x (r * c.2 + j)) then
          eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h x else 0) ≤
      (∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
        (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
          (Real.exp (τ * h / 2 / (4 * r))) g) * (18 / t) ^ #A := by
  have hr0 : 0 < r := NeZero.pos r
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set δ := (r : ℝ)⁻¹ * (τ / 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set n := steps (M₀ + 1) r with hn
  have hR : 2 * (M₀ + 3) * r = n + (2 * r - 1) + 1 := by
    have := closed_length M₀ r
    rw [ite_eq_right hr0.ne'] at this
    exact this
  -- the event as a function of the path
  let Φ : (Fin (n + 1) → Var (2 * ℓ) → G) → ℝ := fun γ ↦
    if ∀ c ∈ A, IsOff r c.1 (fun j ↦ γ ⟨min (r * c.2 + j) n, by omega⟩) then 1 else 0
  have hΦ : ∀ γ, 0 ≤ Φ γ := fun γ ↦ by
    simp only [Φ]
    split_ifs <;> norm_num
  have hbox : ∀ c : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2)), ∀ j ≤ r,
      r * (c.2 : ℕ) + j ≤ n := fun c j hj ↦ by
    have h1 : r * ((c.2 : ℕ) + 1) ≤ r * (2 * (M₀ + 2)) := Nat.mul_le_mul_left _ c.2.isLt
    have h2 : n = r * (2 * (M₀ + 2)) := by rw [hn, steps]; ring
    rw [mul_add] at h1
    omega
  have h1 := sum_weight_le_closed (G := G) (ℓ := ℓ) (m := M₀ + 3) (r := r) (k := 2 * r - 1) hδ0 ha
    hb hJ hh hR hΦ
  have e1 : ∀ c : ℝ, δ * (c * (Fintype.card G : ℝ)⁻¹) = τ * c / 2 / (r * Fintype.card G) :=
    fun c ↦ by rw [hδ]; field_simp
  have e2 : δ * b / 2 = τ * b / 2 / (2 * r) := by rw [hδ]; field_simp
  have e3 : δ * h / 4 = τ * h / 2 / (4 * r) := by rw [hδ]; field_simp
  have e4 : ∀ c : ℝ, ((2 * r - 1 + 1 : ℕ) : ℝ) * (τ * c / 2 / (r * Fintype.card G)) =
      τ * c / Fintype.card G := fun c ↦ by
    rw [Nat.sub_add_cancel (by omega)]
    push_cast
    field_simp
  rw [e1, e1, e2, e3] at h1
  simp only [rate_smul, e4] at h1
  have h2 : ∀ x : TorusHistory G (2 * ℓ) n, (if ∀ c ∈ A, IsOff r c.1
      (fun j ↦ eventPath x (r * c.2 + j)) then eventWeight δ a b J h x else 0) =
        eventWeight δ a b J h x * Φ fun T ↦ eventPath x T := fun x ↦ by
    have h3 : (∀ c ∈ A, IsOff r c.1 (fun j ↦ eventPath x (r * c.2 + j))) ↔
        ∀ c ∈ A, IsOff r c.1 (fun j ↦ eventPath x (min (r * c.2 + j) n)) :=
      forall₂_congr fun c _ ↦ isOff_congr fun j hj e _ ↦ by rw [min_eq_left (hbox c j hj)]
    simp only [Φ, h3]
    split_ifs <;> simp
  rw [sum_congr rfl fun x _ ↦ h2 x]
  refine h1.trans ?_
  -- the closed histories
  let f : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2)) ↪ LongCell ℓ (M₀ + 3) :=
    ⟨fun c ↦ (c.1, ((c.2 : ℕ) : ZMod (2 * (M₀ + 3)))), fun c c' hc ↦ by
      have h3 := congrArg ZMod.val (congrArg Prod.snd hc)
      simp only [ZMod.val_natCast] at h3
      have := c.2.isLt
      have := c'.2.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      have h4 : c.1 = c'.1 := congrArg (fun z : LongCell ℓ (M₀ + 3) ↦ z.1) hc
      exact Prod.ext h4 (Fin.ext h3)⟩
  have h3 := sum_off_le (G := G) (ℓ := ℓ) (m := M₀ + 3) (r := r) (η := τ * h / 2) H.one_le H.card
    H.links H.links_le H.vertices H.vertices_le H.plaquettes (by positivity) H.size (by omega) hr
      horder (A.map f)
  rw [card_map] at h3
  refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h3
  have h4 : (∀ c ∈ A.map f, IsOff r c.1 (slab g c.2)) ↔ ∀ c ∈ A, IsOff r c.1
      (fun j ↦ conf g ((min (r * (c.2 : ℕ) + j) n : ℕ) : ZMod (2 * (M₀ + 3) * r))) := by
    simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun c _ ↦ isOff_congr fun j hj e _ ↦ ?_
    rw [min_eq_left (hbox c j hj)]
    change g (e, slabStart (M₀ + 3) r ((c.2 : ℕ) : ZMod (2 * (M₀ + 3))) + ((j : ℕ) : ZMod _)) =
      g (e, ((r * (c.2 : ℕ) + j : ℕ) : ZMod _))
    rw [slabStart_natCast]
    push_cast
    rw [mul_comm (r : ZMod (2 * (M₀ + 3) * r))]
  simp only [Φ, h4]
  split_ifs <;> simp

/-! ### Three copies -/

theorem eventWeight_nonneg {δ a b J h : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) {n : ℕ} (x : TorusHistory G (2 * ℓ) n) : 0 ≤ eventWeight δ a b J h x :=
  weight_factors_nonneg (fun _ _ ↦ by simp only [twoFieldRates]; positivity)
    (fun _ _ ↦ by simp only [twoFieldRates]; positivity)
      (by rintro (_ | _); exacts [hb, hh]) hδ x

/-- A box of a copy. -/
abbrev Site (ℓ M₀ : ℕ) : Type :=
  Fin 3 × ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2)))

/-- The box is off in the copy. -/
def IsOffAt {M₀ r : ℕ} (x : Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) (i : Site ℓ M₀) :
    Prop := IsOff r i.2.1 fun j ↦ eventPath (x i.1) (r * i.2.2 + j)

open scoped Classical in
/-- **The weight of the families of three histories in which given boxes are off.** -/
theorem sum_family_boxes_le {t a b J h τ M : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M) {M₀ r : ℕ} [NeZero r]
    (hM₀ : 1557 ≤ M₀) (hr : M ≤ r)
    (horder : Real.exp ((τ * b / 2 + Real.log (Fintype.card G)) / r) ≤ (1 + τ * a / 2 / r) ^ 2)
    (A : Finset (Site ℓ M₀)) :
    (∑ x : Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r), if ∀ i ∈ A, IsOffAt x i then
      ∏ k, eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h (x k) else 0) ≤
      ((∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e)⁻¹ *
        ∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
          (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
            (Real.exp (τ * h / 2 / (4 * r))) g) ^ 3 * (18 / t) ^ #A := by
  set c := ∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e with hc
  set Z := ∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
    (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
      (Real.exp (τ * h / 2 / (4 * r))) g with hZ
  have hc0 : 0 < c := prod_pos fun e _ ↦ by
    rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> positivity
  set W : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r) → ℝ :=
    eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h with hW
  have hW0 : ∀ x, 0 ≤ W x := eventWeight_nonneg (by positivity) ha.le hb hJ.le hh
  -- the boxes of one copy
  let B : Fin 3 → Finset ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (2 * (M₀ + 2))) := fun k ↦
    univ.filter fun c ↦ (k, c) ∈ A
  have hB : ∑ k, #(B k) = #A := by
    have h1 : #A = ∑ k, #(A.filter fun i ↦ i.1 = k) :=
      card_eq_sum_card_fiberwise fun i _ ↦ mem_coe.2 (mem_univ i.1)
    rw [h1]
    refine sum_congr rfl fun k _ ↦ ?_
    refine card_bij (fun c _ ↦ (k, c)) (fun c hc ↦ ?_) (fun c _ c' _ h ↦ congrArg Prod.snd h)
      fun i hi ↦ ?_
    · exact mem_filter.2 ⟨(mem_filter.1 hc).2, rfl⟩
    · obtain ⟨h2, h3⟩ := mem_filter.1 hi
      exact ⟨i.2, mem_filter.2 ⟨mem_univ _, by rw [← h3]; exact h2⟩, by rw [← h3]⟩
  let P : Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r) → Prop := fun k x ↦
    ∀ c ∈ B k, IsOff r c.1 fun j ↦ eventPath x (r * c.2 + j)
  have h1 : ∀ k, (∑ x, if P k x then W x else 0) ≤ c⁻¹ * Z * (18 / t) ^ #(B k) := fun k ↦ by
    have h2 := sum_boxes_le hτ.le ha.le hb hJ.le hh H hM₀ hr horder (B k)
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hc0]
    convert h2
  have h2 : ∀ x : Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r),
      (if ∀ i ∈ A, IsOffAt x i then ∏ k, W (x k) else 0) =
        ∏ k, if P k (x k) then W (x k) else 0 := fun x ↦ by
    have h3 : (∀ i ∈ A, IsOffAt x i) ↔ ∀ k, P k (x k) := by
      refine ⟨fun h k c hc ↦ h (k, c) (mem_filter.1 hc).2, fun h i hi ↦ ?_⟩
      exact h i.1 i.2 (mem_filter.2 ⟨mem_univ _, hi⟩)
    by_cases h4 : ∀ k, P k (x k)
    · rw [ite_eq_left (h3.2 h4)]
      exact prod_congr rfl fun k _ ↦ (ite_eq_left (h4 k)).symm
    · rw [ite_eq_right fun h5 ↦ h4 (h3.1 h5)]
      push Not at h4
      obtain ⟨k, hk⟩ := h4
      exact (prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm
  have h3 := prod_univ_sum (fun _ : Fin 3 ↦ (univ : Finset (TorusHistory G (2 * ℓ)
    (steps (M₀ + 1) r)))) fun k x ↦ if P k x then W x else 0
  rw [Fintype.piFinset_univ] at h3
  rw [sum_congr rfl fun x _ ↦ h2 x, ← h3]
  refine (prod_le_prod₀ (fun k _ ↦ sum_nonneg fun x _ ↦ ?_) fun k _ ↦ h1 k).trans (le_of_eq ?_)
  · split_ifs
    exacts [hW0 x, le_rfl]
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum, hB]

/-! ### Chains -/

/-- Two boxes are related if plaquettes near them have a common vertex, up to three steps of the
lattice in each direction, and their times differ by at most seven half slabs. -/
def SiteNear {M₀ : ℕ} (i j : Site ℓ M₀) : Prop :=
  (∃ d : Fin 7 × Fin 7, (j.2.1.1 + 3 = i.2.1.1 + ((d.1 : ℕ) : ZMod (2 * ℓ))) ∧
    j.2.1.2 + 3 = i.2.1.2 + ((d.2 : ℕ) : ZMod (2 * ℓ))) ∧
      (i.2.2 : ℕ) ≤ j.2.2 + 7 ∧ (j.2.2 : ℕ) ≤ i.2.2 + 7

omit [NeZero ℓ] in
theorem SiteNear.symm {M₀ : ℕ} {i j : Site ℓ M₀} (h : SiteNear i j) : SiteNear j i := by
  obtain ⟨⟨d, h1, h2⟩, h3, h4⟩ := h
  have h5 : ∀ d : Fin 7, ((d.rev : ℕ) : ZMod (2 * ℓ)) = 6 - ((d : ℕ) : ZMod (2 * ℓ)) := fun d ↦ by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨⟨(d.1.rev, d.2.rev), ?_, ?_⟩, h4, h3⟩
  · rw [h5]
    linear_combination -h1
  · rw [h5]
    linear_combination -h2

open scoped Classical in
/-- **A box has at most 2205 related ones**, in all copies. -/
theorem card_siteNear_le {M₀ : ℕ} (i : Site ℓ M₀) : #{j | SiteNear i j} ≤ 2205 := by
  have h1 : #{j | SiteNear i j} ≤ #(univ : Finset (Fin 3 × (Fin 7 × Fin 7) × Fin 15)) := by
    let f : Fin 3 × (Fin 7 × Fin 7) × Fin 15 →
        Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ℤ := fun z ↦
      (z.1, (i.2.1.1 + ((z.2.1.1 : ℕ) : ZMod (2 * ℓ)) - 3,
        i.2.1.2 + ((z.2.1.2 : ℕ) : ZMod (2 * ℓ)) - 3), (i.2.2 : ℕ) + ((z.2.2 : ℕ) : ℤ) - 7)
    let e : Site ℓ M₀ → Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × ℤ := fun j ↦
      (j.1, j.2.1, ((j.2.2 : ℕ) : ℤ))
    have he : Injective e := fun j j' h ↦ by
      simp only [e, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Fin.ext (by exact_mod_cast h.2.2)))
    have key : ∀ j, SiteNear i j → ∃ z, f z = e j := fun j hj ↦ by
      obtain ⟨⟨d, h1, h2⟩, h3, h4⟩ := hj
      refine ⟨(j.1, d, ⟨(j.2.2 : ℕ) + 7 - i.2.2, by omega⟩), ?_⟩
      simp only [f, e, Prod.mk.injEq, true_and]
      refine ⟨Prod.ext ?_ ?_, ?_⟩
      · linear_combination -h1
      · linear_combination -h2
      · push_cast [Nat.cast_sub (by omega : (i.2.2 : ℕ) ≤ (j.2.2 : ℕ) + 7)]
        ring
    refine card_le_card_of_injOn
      (fun j ↦ if h : SiteNear i j then (key j h).choose else (0, (0, 0), 0))
        (fun j _ ↦ mem_coe.2 (mem_univ _)) fun j hj j' hj' h ↦ he ?_
    have h1 : SiteNear i j := (mem_filter.1 (mem_coe.1 hj)).2
    have h2 : SiteNear i j' := (mem_filter.1 (mem_coe.1 hj')).2
    dsimp only at h
    rw [dite_eq_left h1, dite_eq_left h2] at h
    rw [← (key j h1).choose_spec, h, (key j' h2).choose_spec]
  refine h1.trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]

/-! ### The boxes near cells that are not good -/

theorem exists_of_mem_corners {L : ℕ} {p v : ZMod L × ZMod L} (h : v ∈ corners p) :
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ v.1 = p.1 + i ∧ v.2 = p.2 + j := by
  rcases mem_corners.1 h with rfl | rfl | rfl | rfl
  exacts [⟨0, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩]

theorem exists_offset {L : ℕ} {x y z w : ZMod L} {i₁ i₂ i₃ i₄ i₅ i₆ : ℕ} (h₁ : i₁ ≤ 1)
    (h₂ : i₂ ≤ 1) (h₃ : i₃ ≤ 1) (h₄ : i₄ ≤ 1) (h₅ : i₅ ≤ 1) (h₆ : i₆ ≤ 1)
    (e₁ : x + i₁ = y + i₂) (e₂ : y + i₃ = z + i₄) (e₃ : w + i₅ = z + i₆) :
    ∃ d : Fin 7, w + 3 = x + ((d : ℕ) : ZMod L) := by
  refine ⟨⟨3 + i₁ + i₃ + i₆ - (i₂ + i₄ + i₅), by omega⟩, ?_⟩
  dsimp only
  rw [Nat.cast_sub (by omega)]
  push_cast
  linear_combination e₃ - e₂ - e₁

/-- **The chain of boxes that are off**, for valid histories with a chain of cells that are not
good from the first slab to one of the last two. -/
theorem exists_chain_off {M₀ r : ℕ} (hr : 0 < r) (hM₀ : 1 ≤ M₀)
    {x : Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)}
    (hv : ∀ k, Valid (gaugeLines G (squareTorus (2 * ℓ)))
      (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) (x k))
    {c : Con (2 * ℓ) × Fin (M₀ + 1 + 1)} (hc : M₀ ≤ c.2)
    (hbelow : Below (CellNear (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
      (EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x) c) :
    ∃ γ : Fin ((2 * M₀ - 1) / 7 + 1) → Site ℓ M₀, ((γ 0).2.2 : ℕ) ≤ 5 ∧
      ChainCount.IsChain SiteNear γ ∧ ∀ k, IsOffAt x (γ k) := by
  classical
  have h1 : ∀ c : Con (2 * ℓ) × Fin (M₀ + 1 + 1), ∃ i : Site ℓ M₀,
      ¬ EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x c →
        (∃ v ∈ corners i.2.1, v ∈ corners (base c.1)) ∧ 2 * (c.2 : ℕ) ≤ i.2.2 + 2 ∧
          (i.2.2 : ℕ) ≤ 2 * c.2 + 3 ∧ IsOffAt x i := fun c ↦ by
    by_cases h : EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x c
    · exact ⟨(0, (0, 0), ⟨0, by omega⟩), fun h' ↦ (h' h).elim⟩
    · obtain ⟨k, p, n, h2, h3, h4, h5, h6⟩ := exists_off hr hv h
      exact ⟨(k, p, ⟨n, by omega⟩), fun _ ↦ ⟨h2, h3, h4, h6⟩⟩
  choose f hf using h1
  have hnot : ¬ EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x c := by
    cases hbelow with
    | start p => exact absurd hc (by simp; omega)
    | step _ _ h => exact h
  have h2 := hf c hnot
  have hnear : ∀ b b', ¬ EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x b →
      ¬ EventHistory.IsGoodCell (torusGeometry G (2 * ℓ)) 1 IsNeutral x b' →
        Adj (CellNear (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) b b' →
          SiteNear (f b) (f b') := fun b b' hb hb' hadj ↦ by
    obtain ⟨⟨v, v1, v2⟩, t1, t2, -⟩ := hf b hb
    obtain ⟨⟨v', v1', v2'⟩, t1', t2', -⟩ := hf b' hb'
    obtain ⟨⟨u, u1, u2⟩, s1, s2⟩ := hadj
    obtain ⟨i₁, j₁, a1, a1', a2, a2'⟩ := exists_of_mem_corners v1
    obtain ⟨i₂, j₂, b1, b1', b2, b2'⟩ := exists_of_mem_corners v2
    obtain ⟨i₃, j₃, c1, c1', c2, c2'⟩ := exists_of_mem_corners (mem_corners_of_cellsAt u1)
    obtain ⟨i₄, j₄, d1, d1', d2, d2'⟩ := exists_of_mem_corners (mem_corners_of_cellsAt u2)
    obtain ⟨i₅, j₅, e1, e1', e2, e2'⟩ := exists_of_mem_corners v1'
    obtain ⟨i₆, j₆, f1, f1', f2, f2'⟩ := exists_of_mem_corners v2'
    obtain ⟨d, hd⟩ := exists_offset a1 b1 c1 d1 e1 f1 (a2.symm.trans b2) (c2.symm.trans d2)
      (e2.symm.trans f2)
    obtain ⟨d', hd'⟩ := exists_offset a1' b1' c1' d1' e1' f1' (a2'.symm.trans b2')
      (c2'.symm.trans d2') (e2'.symm.trans f2')
    exact ⟨⟨(d, d'), hd, hd'⟩, by omega, by omega⟩
  obtain ⟨b, hb, hb1, γ, h3, h4, h5⟩ := ChainCount.exists_isChain_of_below (R := SiteNear)
    (bad := IsOffAt x) (f := f) (ht := fun i : Site ℓ M₀ ↦ (i.2.2 : ℕ)) (κ := 7) (h₀ := 5)
    (N := (2 * M₀ - 1) / 7) hbelow (by omega) (fun _ _ ↦ SiteNear.symm) (fun b hb ↦ (hf b hb).2.2.2)
    (fun b b' hb hb' hadj ↦ .inr (hnear b b' hb hb' hadj)) (by norm_num) (fun i j h ↦ h.2.2)
    (fun b hb h ↦ by have := (hf b hb).2.2.1; omega) (by
      have := h2.2.1
      have := Nat.mul_div_le (2 * M₀ - 1) 7
      omega)
  exact ⟨γ, by rw [h3]; have := (hf b hb).2.2.1; omega, h4, h5⟩

/-! ### The total weight -/

/-- The positive eigenvector on the links gives one with the matter variables. -/
theorem isTop_dress {a b J h l : ℝ} {Ω : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω) :
    VariableRates.IsTop (rate a J) (pot b h) l fun U : Var (2 * ℓ) → G ↦ Ω (dress U) := by
  refine ⟨fun U ↦ hΩ _, fun U ↦ ?_⟩
  rw [op_dress, show l * Ω (dress U) = (l • Ω) (dress U) from rfl, ← hl, eventMatrix_mulVec, linkOp]
  congr!

/-- **The total weight of the closed histories**, for short steps. -/
theorem eventually_total_le {a b J h l τ : ℝ} (ha : 0 < a) (hJ : 0 < J) (hτ : 0 < τ)
    {Ω : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω)
    (m : ℕ) [NeZero m] : ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : LongHist G ℓ m r, circleWeight (τ * a / 2 / (r * Fintype.card G))
        (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
          (Real.exp (τ * h / 2 / (4 * r))) g ≤
        Real.exp 1 * Fintype.card (Var (2 * ℓ) → G) * Real.exp (m * (τ * l)) := by
  have h1 := CircleLaw.eventually_log_sum (ℓ := m) (a := fun e ↦ τ / 2 * rate a J e)
    (fun e ↦ mul_nonneg (by positivity) (rate_nonneg ha.le hJ.le e))
      ((isTop_dress hΩ hl).scale (τ / 2)) one_pos
  filter_upwards [h1] with r h2 hr
  have h3 := (abs_le.1 h2).2
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have h4 : ∀ g : LongHist G ℓ m r, CircleLaw.law
      (fun e ↦ (r : ℝ)⁻¹ * (τ / 2 * rate a J e / Fintype.card G))
        (fun U ↦ Real.exp ((r : ℝ)⁻¹ * (τ / 2 * pot b h U))) g =
      circleWeight (τ * a / 2 / (r * Fintype.card G)) (τ * J / 2 / (r * Fintype.card G))
        (Real.exp (τ * b / 2 / (2 * r))) (Real.exp (τ * h / 2 / (4 * r))) g := fun g ↦ by
    have e1 : (fun e : Var (2 * ℓ) ↦ (r : ℝ)⁻¹ * (τ / 2 * rate a J e / Fintype.card G)) =
        rate (τ * a / 2 / (r * Fintype.card G)) (τ * J / 2 / (r * Fintype.card G)) := by
      funext e
      rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> field_simp
    have e2 : (fun U : Var (2 * ℓ) → G ↦ Real.exp ((r : ℝ)⁻¹ * (τ / 2 * pot b h U))) =
        weight (Real.exp (τ * b / 2 / (2 * r)) ^ 2) (Real.exp (τ * h / 2 / (4 * r)) ^ 4) := by
      funext U
      rw [weight_eq_exp hr0]
      congr 1
      simp only [pot]
      ring
    rw [e1, e2]
    rfl
  rw [sum_congr rfl fun g _ ↦ h4 g] at h3
  set Z := ∑ g : LongHist G ℓ m r, circleWeight (τ * a / 2 / (r * Fintype.card G))
    (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
      (Real.exp (τ * h / 2 / (4 * r))) g with hZ
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hZ0 : 0 < Z := sum_circleWeight_pos (by positivity) (by positivity) (Real.exp_pos _)
    (Real.exp_pos _)
  have hX : (0 : ℝ) < Fintype.card (Var (2 * ℓ) → G) := Nat.cast_pos.2 Fintype.card_pos
  calc Z = Real.exp (Real.log Z) := (Real.exp_log hZ0).symm
    _ ≤ Real.exp (1 + Real.log (Fintype.card (Var (2 * ℓ) → G)) + m * (τ * l)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hX]

/-! ### The estimate -/

open scoped Classical in
/-- The number of the boxes at the beginning does not depend on the length. -/
theorem card_first_le (M₀ : ℕ) : #{i : Site ℓ M₀ | (i.2.2 : ℕ) ≤ 5} ≤
    Fintype.card (Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin 6) := by
  rw [← card_univ]
  refine card_le_card_of_injOn (fun i ↦ (i.1, i.2.1, Fin.ofNat 6 i.2.2))
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) fun i hi j hj h ↦ ?_
  have h1 := (mem_filter.1 (mem_coe.1 hi)).2
  have h2 := (mem_filter.1 (mem_coe.1 hj)).2
  simp only [Prod.mk.injEq] at h
  have h3 := congrArg Fin.val h.2.2
  simp only [Fin.val_ofNat] at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Prod.ext h.1 (Prod.ext h.2.1 (Fin.ext h3))

open scoped Classical in
/-- **The weight of the bad families** for a fixed length and number of steps. -/
theorem badWeight_le {t a b J h τ M : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M) {M₀ r : ℕ} [NeZero r]
    (hM₀ : 1557 ≤ M₀) (hr : M ≤ r)
    (horder : Real.exp ((τ * b / 2 + Real.log (Fintype.card G)) / r) ≤ (1 + τ * a / 2 / r) ^ 2) :
    badWeight (torusGeometry G (2 * ℓ)) 1 IsNeutral
        (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
        ((twoFieldRates G (ZMod (2 * ℓ) × ZMod (2 * ℓ)) ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
          (ZMod (2 * ℓ) × ZMod (2 * ℓ)) a b J h).factors ((r : ℝ)⁻¹ * (τ / 2))) M₀ r ≤
      Fintype.card (Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin 6) *
        ((∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e)⁻¹ *
          ∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
            (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
              (Real.exp (τ * h / 2 / (4 * r))) g) ^ 3 *
          (18 / t * 2205 ^ ((2 * M₀ - 1) / 7) * (18 / t) ^ ((2 * M₀ - 1) / 7)) := by
  have ht : 0 < t := one_pos.trans_le H.one_le
  set Y := (∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e)⁻¹ *
    ∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
      (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
        (Real.exp (τ * h / 2 / (4 * r))) g with hY
  have hY0 : 0 ≤ Y := by
    refine mul_nonneg (inv_nonneg.2 (prod_nonneg fun e _ ↦ rate_nonneg (by positivity)
      (by positivity) e)) (sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity)
        (by positivity) _ _ g)
  set W : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r) → ℝ :=
    eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h with hW
  have hW0 : ∀ x, 0 ≤ W x := eventWeight_nonneg (by positivity) ha.le hb hJ.le hh
  have h1 := ChainCount.sum_chains_le (R := SiteNear)
    (Ω := Fin 3 → TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) (W := fun x ↦ ∏ k, W (x k))
    (bad := IsOffAt) (Z := Y ^ 3) (u := 18 / t) (fun x ↦ prod_nonneg fun k _ ↦ hW0 _)
    (by positivity) (by positivity) (sum_family_boxes_le hτ ha hb hJ hh H hM₀ hr horder)
    card_siteNear_le {i : Site ℓ M₀ | (i.2.2 : ℕ) ≤ 5} ((2 * M₀ - 1) / 7)
  refine le_trans ?_ (h1.trans ?_)
  · rw [badWeight, sum_filter]
    refine sum_le_sum fun x _ ↦ ?_
    have h2 : 0 ≤ ∏ k, W (x k) := prod_nonneg fun k _ ↦ hW0 _
    split_ifs with h3 h4
    · exact le_rfl
    · -- a history that is not valid has the weight zero
      refine le_of_eq (by_contra fun h0 ↦ h4 ?_)
      obtain ⟨c, hc, hbelow⟩ := h3
      have hv : ∀ k, Valid (gaugeLines G (squareTorus (2 * ℓ)))
          (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ))) (x k) := fun k ↦ by
        by_contra hk
        exact h0 (prod_eq_zero (mem_univ k) (ite_eq_right hk))
      obtain ⟨γ, h4, h5, h6⟩ := exists_chain_off (NeZero.pos r) (by omega) hv hc hbelow
      exact ⟨γ, by simpa using h4, h5, h6⟩
    · exact h2
    · exact le_rfl
  · have h2 : (#{i : Site ℓ M₀ | (i.2.2 : ℕ) ≤ 5} : ℝ) ≤
        Fintype.card (Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin 6) := by
      exact_mod_cast card_first_le M₀
    calc _ = (#{i : Site ℓ M₀ | (i.2.2 : ℕ) ≤ 5} : ℝ) * (Y ^ 3 *
          (18 / t * 2205 ^ ((2 * M₀ - 1) / 7) * (18 / t) ^ ((2 * M₀ - 1) / 7))) := by
          rw [pow_succ]
          push_cast
          ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq
          (mul_assoc _ _ _).symm

/-- The decay of the weight of the chains. -/
theorem decay_le {t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s)
    (hsmall : 39690 * Real.exp (7 / 2 * s) ≤ t) (M₀ : ℕ) :
    18 / t * 2205 ^ ((2 * M₀ - 1) / 7) * (18 / t) ^ ((2 * M₀ - 1) / 7) ≤
      Real.exp (6 * s) * Real.exp (-(s * (M₀ + 2))) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  set N := (2 * M₀ - 1) / 7 with hN
  have h1 : 2205 * (18 / t) ≤ Real.exp (-(7 / 2 * s)) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_one ht0]
    linarith
  have h2 : 18 / t ≤ 1 := by
    rw [div_le_one ht0]
    have := Real.one_le_exp (by positivity : 0 ≤ 7 / 2 * s)
    linarith
  have h3 : (2 * M₀ : ℝ) ≤ 7 * N + 7 := by
    have h4 : 2 * M₀ ≤ 7 * N + 7 := by omega
    exact_mod_cast h4
  calc _ = 18 / t * (2205 * (18 / t)) ^ N := by rw [mul_pow]; ring
    _ ≤ 1 * Real.exp (-(7 / 2 * s)) ^ N := by gcongr
    _ = Real.exp (N * -(7 / 2 * s)) := by rw [one_mul, Real.exp_natCast_mul]
    _ ≤ Real.exp (6 * s + -(s * (M₀ + 2))) := Real.exp_le_exp.2 (by nlinarith)
    _ = _ := Real.exp_add _ _

/-- **The estimate of the chains of bad cells holds on the torus.** -/
theorem chainBound_torus {t a b J h τ M g l : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h) (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M) (hg : 0 ≤ g)
    (hsmall : 39690 * Real.exp (7 / 2 * (g * τ)) ≤ t) {Ω : LinkConf G (2 * ℓ) → ℝ}
    (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)) a b J h *ᵥ Ω = l • Ω) :
    ChainBound (torusGeometry G (2 * ℓ)) 1 IsNeutral
      (twoFieldSat (squareTorus (2 * ℓ)) (squareTorusPlaquettes (2 * ℓ)))
        (twoFieldRates G (ZMod (2 * ℓ) × ZMod (2 * ℓ)) ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool)
          (ZMod (2 * ℓ) × ZMod (2 * ℓ)) a b J h) τ l g := by
  set I : ℝ := ((Fintype.card (Fin 3 × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin 6) : ℕ) : ℝ) with hI
  set c := ∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e with hc
  have hc0 : 0 < c := prod_pos fun e _ ↦ by
    rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> positivity
  set X : ℝ := Real.exp 1 * Fintype.card (Var (2 * ℓ) → G) with hX
  refine ⟨I * (c⁻¹ * X * Real.exp (τ * l)) ^ 3 * Real.exp (6 * (g * τ)),
    (eventually_ge_atTop 1557).frequently.mono fun M₀ hM₀ ↦ ?_⟩
  have h1 : ∀ᶠ r : ℕ in atTop, M ≤ r :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop M)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (h1.and (H.eventually_order.and (eventually_total_le ha hJ hτ hΩ hl (M₀ + 3))))] with m hm
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have h2 := badWeight_le (G := G) (ℓ := ℓ) (r := m + 1) hτ ha hb hJ hh H hM₀ hm1 hm2
  have h3 : (((m + 1 : ℕ) : ℝ))⁻¹ = ((m : ℝ) + 1)⁻¹ := by push_cast; rfl
  rw [h3] at h2
  refine h2.trans ?_
  have h4 : 0 ≤ ∑ g : LongHist G ℓ (M₀ + 3) (m + 1),
      circleWeight (τ * a / 2 / ((m + 1 : ℕ) * Fintype.card G))
        (τ * J / 2 / ((m + 1 : ℕ) * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * (m + 1 : ℕ))))
          (Real.exp (τ * h / 2 / (4 * (m + 1 : ℕ)))) g :=
    sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity) (by positivity) _ _ g
  have h5 := decay_le H.one_le (by positivity : 0 ≤ g * τ) hsmall M₀
  have ht : 0 < t := one_pos.trans_le H.one_le
  have h6 : Real.exp (((M₀ + 3 : ℕ) : ℝ) * (τ * l)) =
      Real.exp (τ * l) * Real.exp ((M₀ + 2) * τ * l) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have h7 := hm3
  rw [h6] at h7
  calc _ ≤ I * (c⁻¹ * (X * (Real.exp (τ * l) * Real.exp ((M₀ + 2) * τ * l)))) ^ 3 *
        (Real.exp (6 * (g * τ)) * Real.exp (-(g * τ * (M₀ + 2)))) := by gcongr
    _ = _ := by
        rw [show g * τ * (M₀ + 2) = g * ((M₀ + 2) * τ) by ring]
        ring

end LGT.MatterCells

end
