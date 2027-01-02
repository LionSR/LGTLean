/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldChains

/-!
# The change of the field for histories with many cells of one regime

The closed histories of `LGTLean/Examples/MatterBadCells.lean` on the `L × L` torus, `L = 2 ℓ`, and
the histories of events of the theory in two fields.

* `LGT.MatterCells.alignedCount`: the number of the pairs of an aligned link and a step.
* `LGT.MatterCells.circleWeight_tilt`: **the weights for two values of the field differ by the
  exponential of this number.**
* `LGT.MatterCells.alignedCount_le`, `LGT.MatterCells.le_alignedCount`: `N` cells in the confinement
  regime contain at least `2 r N` pairs of a link and a step that are not aligned, and `N` cells in
  the Higgs regime contain at least `2 r N` aligned ones, since a link is in two plaquettes.
* `LGT.MatterCells.sum_phase_le`: **the weight of the histories with at least `N` half slabs in the
  confinement regime for the field `h`** is at most the total weight of the closed histories for the
  field `h - λ`, times `e^{τ λ (2 L² m - N)}`; for the Higgs regime it is that for the field
  `h + λ`, times `e^{-τ λ N}`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard EventHistory Surface

variable {G : Type*} [Group G] {ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]

/-! ### Closed histories -/

open scoped Classical in
/-- The number of the pairs of an aligned link and a step. -/
def alignedCount (g : LongHist G ℓ m r) : ℝ :=
  ∑ t, ∑ e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool, if Aligned e (conf g t) then 1 else 0

/-- **The change of the field of the aligned links.** -/
theorem circleWeight_tilt [DecidableEq G] (x y b u u' : ℝ) (g : LongHist G ℓ m r) :
    circleWeight x y b (Real.exp u) g =
      circleWeight x y b (Real.exp u') g * Real.exp (4 * (u - u') * alignedCount g) := by
  classical
  have h1 : ∀ v : ℝ, Real.exp v ^ 4 = Real.exp (4 * v) := fun v ↦ by
    rw [← Real.exp_natCast_mul]; norm_num
  have h2 : ∀ U : Var (2 * ℓ) → G, weight (b ^ 2) (Real.exp u ^ 4) U =
      weight (b ^ 2) (Real.exp u' ^ 4) U * Real.exp (4 * (u - u') *
        ∑ e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool, if Aligned e U then 1 else 0) := fun U ↦ by
    rw [weight, weight, mul_sum, Real.exp_sum, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun e _ ↦ ?_
    split_ifs
    · rw [h1, h1, ← Real.exp_add]
      congr 1
      ring
    · simp
  simp only [circleWeight, h2, alignedCount]
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ by ring

/-- The times as slabs and steps. -/
theorem sum_slab (F : ZMod (2 * m * r) → ℝ) :
    ∑ n : ZMod (2 * m), ∑ j ∈ range r, F (slabStart m r n + (j : ℕ)) = ∑ t, F t := by
  refine Real.exp_injective ?_
  rw [Real.exp_sum, Real.exp_sum, ← prod_slab]
  exact prod_congr rfl fun n _ ↦ Real.exp_sum _ _

/-- **Pairs of a link and a step in given cells**: a link is in two plaquettes. -/
theorem card_mul_le_sum {F : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → ZMod (2 * m * r) → ℝ}
    (hF : ∀ e t, 0 ≤ F e t) (B : Finset (LongCell ℓ m))
    (hB : ∀ c ∈ B, ∀ e ∈ plaquetteLinks c.1, ∀ j < r, 1 ≤ F e (slabStart m r c.2 + (j : ℕ))) :
    2 * r * #B ≤ ∑ t, ∑ e, F e t := by
  have h1 : ∀ c ∈ B, (4 * r : ℝ) ≤ ∑ j ∈ range r, ∑ e ∈ plaquetteLinks c.1,
      F e (slabStart m r c.2 + (j : ℕ)) := fun c hc ↦ by
    have h2 : ∑ j ∈ range r, ∑ _e ∈ plaquetteLinks c.1, (1 : ℝ) = 4 * r := by
      simp only [sum_const, nsmul_eq_mul, mul_one, card_sideSet two_le, card_range]
      ring
    rw [← h2]
    exact sum_le_sum fun j hj ↦ sum_le_sum fun e he ↦ hB c hc e he j (mem_range.1 hj)
  have h2 : ∑ c : LongCell ℓ m, ∑ j ∈ range r, ∑ e ∈ plaquetteLinks c.1,
      F e (slabStart m r c.2 + (j : ℕ)) = 2 * ∑ t, ∑ e, F e t := by
    rw [Fintype.sum_prod_type, sum_comm, ← sum_slab fun t ↦ ∑ e, F e t, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_sum_sideSet (L := 2 * ℓ) two_le
      fun e ↦ F e (slabStart m r n + (j : ℕ))
  have h3 : ∑ _c ∈ B, (4 * r : ℝ) ≤ 2 * ∑ t, ∑ e, F e t := by
    rw [← h2]
    exact (sum_le_sum h1).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦
      sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦ hF _ _)
  rw [sum_const, nsmul_eq_mul] at h3
  linarith

/-- The links of a cell in one regime. -/
theorem HasPhase.aligned_iff {g : LongHist G ℓ m r} {c : LongCell ℓ m} {κ : Bool}
    (h : HasPhase r (slab g c.2) c.1 0 κ) {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool}
    (he : e ∈ plaquetteLinks c.1) {j : ℕ} (hj : j ≤ r) :
    Aligned e (conf g (slabStart m r c.2 + (j : ℕ))) ↔ κ = true := by
  have h1 := h.sat_iff (c := .inr e) (mem_insert_of_mem (mem_map.2 ⟨e, he, rfl⟩)) hj
  rwa [mul_zero, zero_add] at h1

/-- Cells in the Higgs regime. -/
theorem le_alignedCount (g : LongHist G ℓ m r) (B : Finset (LongCell ℓ m))
    (hB : ∀ c ∈ B, HasPhase r (slab g c.2) c.1 0 true) : 2 * r * #B ≤ alignedCount g := by
  classical
  refine card_mul_le_sum (fun e t ↦ by split_ifs <;> norm_num) B fun c hc e he j hj ↦ ?_
  rw [ite_eq_left (((hB c hc).aligned_iff he hj.le).2 rfl)]

/-- Cells in the confinement regime. -/
theorem alignedCount_le (g : LongHist G ℓ m r) (B : Finset (LongCell ℓ m))
    (hB : ∀ c ∈ B, HasPhase r (slab g c.2) c.1 0 false) :
    alignedCount g ≤ 2 * r * (2 * (2 * ℓ) ^ 2 * m - #B) := by
  classical
  have h1 := card_mul_le_sum (F := fun e t ↦ if Aligned e (conf g t) then 0 else 1)
    (fun e t ↦ by split_ifs <;> norm_num) B fun c hc e he j hj ↦ by
      rw [ite_eq_right fun h ↦ absurd (((hB c hc).aligned_iff he hj.le).1 h) (by simp)]
  have h2 : alignedCount g + ∑ t : ZMod (2 * m * r), ∑ e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool,
      (if Aligned e (conf g t) then (0 : ℝ) else 1) = 2 * m * r * ((2 * ℓ) ^ 2 * 2) := by
    rw [alignedCount, ← sum_add_distrib]
    have h3 : ∀ t : ZMod (2 * m * r), (∑ e, if Aligned e (conf g t) then (1 : ℝ) else 0) +
        ∑ e, (if Aligned e (conf g t) then (0 : ℝ) else 1) = (2 * ℓ) ^ 2 * 2 := fun t ↦ by
      rw [← sum_add_distrib, sum_congr rfl fun e _ ↦ (by split_ifs <;> norm_num :
        ((if Aligned e (conf g t) then (1 : ℝ) else 0) +
          if Aligned e (conf g t) then (0 : ℝ) else 1) = 1)]
      simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool,
        nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [sum_congr rfl fun t _ ↦ h3 t, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  linarith

/-- **The weight of a closed history with many cells in one regime**, by that for another value of
the field: smaller for confinement, and larger for the Higgs regime. -/
theorem circleWeight_le_of_phase [Fintype G] [DecidableEq G] {τ h lam x y : ℝ} (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) (κ : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) (b : ℝ) {g : LongHist G ℓ m r}
    {B : Finset (LongCell ℓ m)}
    (hB : ∀ c ∈ B, HasPhase r (slab g c.2) c.1 0 κ) {N : ℕ} (hN : (N : ℝ) ≤ #B) :
    circleWeight x y b (Real.exp (τ * h / 2 / (4 * r))) g ≤
      circleWeight x y b (Real.exp (τ * (h + bif κ then lam else -lam) / 2 / (4 * r))) g *
        Real.exp (τ * lam * ((bif κ then 0 else 2 * (2 * ℓ) ^ 2 * (m : ℝ)) - N)) := by
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  rw [circleWeight_tilt _ _ _ _ (τ * (h + bif κ then lam else -lam) / 2 / (4 * r))]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (circleWeight_nonneg hx hy _ _ g)
  have hτl : 0 ≤ τ * lam := mul_nonneg hτ hlam
  cases κ with
  | false =>
    have h4 := alignedCount_le g B hB
    have h5 : 4 * (τ * h / 2 / (4 * r) - τ * (h + -lam) / 2 / (4 * r)) = τ * lam / (2 * r) := by
      field_simp
      ring
    simp only [Bool.cond_false]
    rw [h5]
    calc _ ≤ τ * lam / (2 * r) * (2 * r * (2 * (2 * ℓ) ^ 2 * (m : ℝ) - #B)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = τ * lam * (2 * (2 * ℓ) ^ 2 * (m : ℝ) - #B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hτl
  | true =>
    have h4 := le_alignedCount g B hB
    have h5 : 4 * (τ * h / 2 / (4 * r) - τ * (h + lam) / 2 / (4 * r)) = -(τ * lam / (2 * r)) := by
      field_simp
      ring
    simp only [Bool.cond_true]
    rw [h5, zero_sub, neg_mul, mul_neg, neg_le_neg_iff]
    calc _ ≤ τ * lam * #B := mul_le_mul_of_nonneg_left hN hτl
      _ = τ * lam / (2 * r) * (2 * r * #B) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### Histories of events -/

variable [Fintype G] [DecidableEq G]

/-- The boxes of a history of events that are in one regime in the first half of a slab. -/
def PhaseAt {M₀ : ℕ} (x : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r)) (κ : Bool)
    (c : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1)) : Prop :=
  HasPhase r (eventPath x) c.1 (2 * c.2) κ

open scoped Classical in
/-- **The weight of the histories with many cells in one regime**, by the closed histories for
another value of the field: smaller for confinement, and larger for the Higgs regime. -/
theorem sum_phase_le {a b J h lam τ : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hlam : 0 ≤ lam) (κ : Bool) (M₀ N : ℕ) :
    (∏ e : Var (2 * ℓ), rate (τ * a / Fintype.card G) (τ * J / Fintype.card G) e) *
      ∑ x : TorusHistory G (2 * ℓ) (steps (M₀ + 1) r),
        (if N ≤ #{c | PhaseAt x κ c} then eventWeight ((r : ℝ)⁻¹ * (τ / 2)) a b J h x else 0) ≤
      (∑ g : LongHist G ℓ (M₀ + 3) r, circleWeight (τ * a / 2 / (r * Fintype.card G))
        (τ * J / 2 / (r * Fintype.card G)) (Real.exp (τ * b / 2 / (2 * r)))
          (Real.exp (τ * (h + bif κ then lam else -lam) / 2 / (4 * r))) g) *
        Real.exp (τ * lam * ((bif κ then 0 else 2 * (2 * ℓ) ^ 2 * ((M₀ + 3 : ℕ) : ℝ)) - N)) := by
  have hr0 : 0 < r := NeZero.pos r
  have hr1 : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set δ := (r : ℝ)⁻¹ * (τ / 2) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set n := steps (M₀ + 1) r with hn
  have hR : 2 * (M₀ + 3) * r = n + (2 * r - 1) + 1 := by
    have := closed_length M₀ r
    rw [ite_eq_right hr0.ne'] at this
    exact this
  let Φ : (Fin (n + 1) → Var (2 * ℓ) → G) → ℝ := fun γ ↦ if N ≤ #{c : (ZMod (2 * ℓ) ×
    ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) | HasPhase r (fun T ↦ γ ⟨min T n, by omega⟩) c.1 (2 * c.2) κ}
      then 1 else 0
  have hΦ : ∀ γ, 0 ≤ Φ γ := fun γ ↦ by
    simp only [Φ]
    split_ifs <;> norm_num
  have hbox : ∀ c : Fin (M₀ + 1 + 1), ∀ j ≤ r, r * (2 * (c : ℕ)) + j ≤ n := fun c j hj ↦ by
    have h1 : r * (2 * ((c : ℕ) + 1)) ≤ r * (2 * (M₀ + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c.isLt)
    have h2 : n = r * (2 * (M₀ + 2)) := by rw [hn, steps]; ring
    rw [mul_add, mul_add] at h1
    omega
  -- the regime depends on the steps of the box
  have hcongr : ∀ (U U' : ℕ → Var (2 * ℓ) → G) (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (k k' : ℕ),
      (∀ j ≤ r, U (r * k + j) = U' (r * k' + j)) → (HasPhase r U p k κ ↔ HasPhase r U' p k' κ) :=
    fun U U' p k k' H ↦ isGoodCell_congr (by cases κ <;> simp)
      fun j hj e _ ↦ congrFun (H j hj) e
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
  have h2 : ∀ x : TorusHistory G (2 * ℓ) n, (if N ≤ #{c | PhaseAt x κ c} then
      eventWeight δ a b J h x else 0) = eventWeight δ a b J h x * Φ fun T ↦ eventPath x T :=
    fun x ↦ by
      have h3 : ∀ c : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1), PhaseAt x κ c ↔
          HasPhase r (fun T ↦ eventPath x (min T n)) c.1 (2 * c.2) κ := fun c ↦
        hcongr _ _ _ _ _ fun j hj ↦ by rw [min_eq_left (hbox c.2 j hj)]
      simp only [Φ, h3]
      split_ifs <;> simp
  rw [sum_congr rfl fun x _ ↦ h2 x]
  refine h1.trans ?_
  rw [sum_mul]
  refine sum_le_sum fun g _ ↦ ?_
  have hx : 0 ≤ τ * a / 2 / (r * Fintype.card G) := by positivity
  have hy : 0 ≤ τ * J / 2 / (r * Fintype.card G) := by positivity
  have hw := circleWeight_nonneg hx hy (Real.exp (τ * b / 2 / (2 * r)))
    (Real.exp (τ * (h + bif κ then lam else -lam) / 2 / (4 * r))) g
  simp only [Φ]
  split_ifs with h3
  swap
  · rw [mul_zero]
    exact mul_nonneg hw (Real.exp_pos _).le
  rw [mul_one]
  -- the cells of the closed history
  let f : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) ↪ LongCell ℓ (M₀ + 3) :=
    ⟨fun c ↦ (c.1, ((2 * (c.2 : ℕ) : ℕ) : ZMod (2 * (M₀ + 3)))), fun c c' hc ↦ by
      have h3 := congrArg ZMod.val (congrArg Prod.snd hc)
      simp only [ZMod.val_natCast] at h3
      have := c.2.isLt
      have := c'.2.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      have h4 : c.1 = c'.1 := congrArg (fun z : LongCell ℓ (M₀ + 3) ↦ z.1) hc
      exact Prod.ext h4 (Fin.ext (by omega))⟩
  set B := ({c : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Fin (M₀ + 1 + 1) | HasPhase r
    (fun T ↦ conf g ((min T n : ℕ) : ZMod (2 * (M₀ + 3) * r))) c.1 (2 * c.2) κ} :
      Finset _).map f with hBd
  have hN : (N : ℝ) ≤ #B := by
    rw [hBd, card_map]
    exact_mod_cast h3
  have hB : ∀ c ∈ B, HasPhase r (slab g c.2) c.1 0 κ := fun c hc ↦ by
    obtain ⟨c, hc', rfl⟩ := mem_map.1 hc
    refine (hcongr _ _ _ _ _ fun j hj ↦ ?_).1 (mem_filter.1 hc').2
    rw [min_eq_left (hbox c.2 j hj), mul_zero, zero_add]
    funext e
    change g (e, ((r * (2 * (c.2 : ℕ)) + j : ℕ) : ZMod _)) =
      g (e, slabStart (M₀ + 3) r ((2 * (c.2 : ℕ) : ℕ) : ZMod (2 * (M₀ + 3))) + ((j : ℕ) : ZMod _))
    rw [slabStart_natCast]
    push_cast
    rw [mul_comm (r : ZMod (2 * (M₀ + 3) * r))]
  exact circleWeight_le_of_phase hτ hlam κ hx hy _ hB hN

end LGT.MatterCells

end
