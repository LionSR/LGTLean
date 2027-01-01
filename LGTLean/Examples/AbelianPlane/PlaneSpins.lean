/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianLocalOperators
import LGTLean.Examples.AbelianPlane.Potential
import LGTLean.Net.TwistedPottsLevels

/-!
# The spins of the dual model on the plane and on the torus

The dual Potts model of the gauge theory has its spins on the plaquettes. The torus is placed on the
plane with the middle at the origin (`LGT.GroupPlane.planeLink`).

* `LGT.AbelianPotts.planeRatio_planeSpins`: the ratios of the spins at the links agree.
* `LGT.AbelianPotts.exists_planeRatio_eq`: **if characters `χ` on the links that are trivial outside
  of a square are the ratios of a configuration on one large torus, they are those of a
  configuration of the plane that is trivial outside of the square**, and conversely
  (`LGT.AbelianPotts.ratio_torusSpins`) for all large tori.
* `LGT.AbelianPotts.isBulkLink_of_near`: the links near the origin are far from the seam.
* `LGT.AbelianPotts.exists_tendsto_mean`: if the means of the local operators
  of the dual model in the states `e^{-L H}` converge as the torus grows, so do those in functions
  that look like these states locally (`LGT.AbelianPotts.TendsToGibbs`).
-/

open Finset Filter
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupPlane TwistedPotts
open SpaceTime (HasLocalLimits gibbsMean placeFun placeShift)
open Z2 (centred apply_eq_apply_zero_of_add_one)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {K : Type*} [CommGroup K] {L : ℕ} [NeZero L]

/-! ### The spins -/

/-- The ratio of the spins at the two ends of a dual link of the plane. -/
def planeRatio (σ : (Fin 2 → ℤ) → K) (e : 𝔼) : K :=
  if e.2 then σ ![e.1.1 - 1, e.1.2] * (σ ![e.1.1, e.1.2])⁻¹
  else σ ![e.1.1, e.1.2] * (σ ![e.1.1, e.1.2 - 1])⁻¹

/-- The spins of the torus around the middle, as spins of the plane. -/
def planeSpins (s : ZMod L × ZMod L → K) (y : Fin 2 → ℤ) : K :=
  s ((y 0 : ZMod L) + (middle L).1, (y 1 : ZMod L) + (middle L).2)

/-- Spins of the plane on the torus. -/
def torusSpins (L : ℕ) [NeZero L] (σ : (Fin 2 → ℤ) → K) (p : ZMod L × ZMod L) : K :=
  σ ![(planeVertex L p).1, (planeVertex L p).2]

theorem planeVertex_eq (p : ZMod L × ZMod L) :
    planeVertex L p = ((p.1 - (middle L).1).valMinAbs, (p.2 - (middle L).2).valMinAbs) := rfl

theorem cast_planeVertex (p : ZMod L × ZMod L) :
    ((planeVertex L p).1 : ZMod L) + (middle L).1 = p.1 ∧
      ((planeVertex L p).2 : ZMod L) + (middle L).2 = p.2 := by
  rw [planeVertex_eq]
  simp only [ZMod.coe_valMinAbs, sub_add_cancel, and_self]

/-- **The ratios of the spins of the torus.** -/
theorem planeRatio_planeSpins (s : ZMod L × ZMod L → K) (e : TorusLink L L) :
    planeRatio (planeSpins s) (planeLink L e) = ratio s e := by
  obtain ⟨p, i⟩ := e
  obtain ⟨h1, h2⟩ := cast_planeVertex p
  have h3 : (((planeVertex L p).1 - 1 : ℤ) : ZMod L) + (middle L).1 = p.1 - 1 := by
    rw [← h1]; push_cast; ring
  have h4 : (((planeVertex L p).2 - 1 : ℤ) : ZMod L) + (middle L).2 = p.2 - 1 := by
    rw [← h2]; push_cast; ring
  rw [planeLink_apply]
  cases i <;> simp only [planeRatio, planeSpins, ratio, Matrix.cons_val_zero, Matrix.cons_val_one,
    h1, h2, h3, h4, Bool.false_eq_true, ite_true, ite_false]

/-- The predecessor in the cut circle is the predecessor, or both are far from zero. -/
theorem centred_sub_one (x : ZMod L) {r : ℕ} (hr : 2 * r + 6 < L) :
    (x - 1).valMinAbs = x.valMinAbs - 1 ∨
      (r + 1 < x.valMinAbs.natAbs ∧ r + 1 < (x - 1).valMinAbs.natAbs ∧
        r + 1 < (x.valMinAbs - 1).natAbs) := by
  by_cases hx : 2 * (x.valMinAbs - 1).natAbs < L
  · left
    have h1 := Z2.centred_intCast L hx
    push_cast at h1
    exact h1
  · right
    have h1 := ZMod.natAbs_valMinAbs_add_le (x - 1) 1
    have h2 : ((1 : ZMod L).valMinAbs).natAbs ≤ 1 := by
      have h2 := ZMod.valMinAbs_natAbs_eq_min (1 : ZMod L)
      have h3 : (1 : ZMod L).val ≤ 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      omega
    rw [sub_add_cancel] at h1
    omega

/-- **A configuration that is trivial outside of a square, on a large torus.** -/
theorem ratio_torusSpins {σ : (Fin 2 → ℤ) → K} {r : ℕ}
    (hσ : ∀ y : Fin 2 → ℤ, r < (y 0).natAbs ∨ r < (y 1).natAbs → σ y = 1) (hr : 2 * r + 6 < L)
    (e : TorusLink L L) : ratio (torusSpins L σ) e = planeRatio σ (planeLink L e) := by
  obtain ⟨p, i⟩ := e
  have hbig : ∀ x y : ℤ, r < x.natAbs ∨ r < y.natAbs → σ ![x, y] = 1 := fun x y h ↦ hσ _ h
  have h1 : σ ![(planeVertex L (p.1 - 1, p.2)).1, (planeVertex L (p.1 - 1, p.2)).2] =
      σ ![(planeVertex L p).1 - 1, (planeVertex L p).2] := by
    simp only [planeVertex_eq]
    rw [sub_right_comm]
    rcases centred_sub_one (p.1 - (middle L).1) hr with h | ⟨-, h1, h2⟩
    · rw [h]
    · rw [hbig _ _ (.inl (by omega)), hbig _ _ (.inl (by omega))]
  have h2 : σ ![(planeVertex L (p.1, p.2 - 1)).1, (planeVertex L (p.1, p.2 - 1)).2] =
      σ ![(planeVertex L p).1, (planeVertex L p).2 - 1] := by
    simp only [planeVertex_eq]
    rw [sub_right_comm p.2]
    rcases centred_sub_one (p.2 - (middle L).2) hr with h | ⟨-, h1, h2⟩
    · rw [h]
    · rw [hbig _ _ (.inr (by omega)), hbig _ _ (.inr (by omega))]
  rw [planeLink_apply]
  cases i
  · simp only [ratio, planeRatio, torusSpins, h2, Bool.false_eq_true, ite_false]
  · simp only [ratio, planeRatio, torusSpins, h1, ite_true]

theorem middle_val : ((L / 2 : ℕ) : ZMod L).val = L / 2 :=
  ZMod.val_natCast_of_lt (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne L)) (by norm_num))

/-- The coordinate `0` is far from the middle. -/
theorem far_zero {r : ℕ} (hr : 2 * r + 6 < L) :
    r + 1 < ((0 : ZMod L) - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs := by
  rw [zero_sub, ZMod.natAbs_valMinAbs_neg, ZMod.valMinAbs_natAbs_eq_min, middle_val]
  omega

/-- **Outside of a square the spins with trivial ratios are equal.** -/
theorem eq_apply_zero {t : ZMod L × ZMod L → K} {r : ℕ} (hr : 2 * r + 6 < L)
    (ht : ∀ e : TorusLink L L, r < (planeVertex L e.1).1.natAbs ∨
      r < (planeVertex L e.1).2.natAbs → ratio t e = 1) {p : ZMod L × ZMod L}
    (hp : r < (planeVertex L p).1.natAbs ∨ r < (planeVertex L p).2.natAbs) : t p = t (0, 0) := by
  have hc : ∀ x : ZMod L, r < (planeVertex L (x, 0)).2.natAbs := fun x ↦
    (Nat.lt_succ_self r).trans (far_zero hr)
  have hr' : ∀ y : ZMod L, r < (planeVertex L (0, y)).1.natAbs := fun y ↦
    (Nat.lt_succ_self r).trans (far_zero hr)
  have hv : ∀ x y : ZMod L, r < (planeVertex L (x, y)).1.natAbs ∨
      r < (planeVertex L (x, y)).2.natAbs → t (x, y) = t (x, y - 1) := fun x y h ↦ by
    have h1 := ht ((x, y), false) h
    simp only [ratio, Bool.false_eq_true, ite_false] at h1
    exact mul_inv_eq_one.1 h1
  have hh : ∀ x y : ZMod L, r < (planeVertex L (x, y)).1.natAbs ∨
      r < (planeVertex L (x, y)).2.natAbs → t (x, y) = t (x - 1, y) := fun x y h ↦ by
    have h1 := ht ((x, y), true) h
    simp only [ratio, ite_true] at h1
    exact (mul_inv_eq_one.1 h1).symm
  obtain ⟨x, y⟩ := p
  rcases hp with hp | hp
  · have h1 : t (x, y) = t (x, 0) := apply_eq_apply_zero_of_add_one (fun y ↦ t (x, y)) (fun y ↦ by
      have h2 := hv x (y + 1) (.inl hp)
      rwa [add_sub_cancel_right] at h2) y
    have h2 : t (x, 0) = t (0, 0) := apply_eq_apply_zero_of_add_one (fun x ↦ t (x, 0)) (fun x ↦ by
      have h2 := hh (x + 1) 0 (.inr (hc _))
      rwa [add_sub_cancel_right] at h2) x
    rw [h1, h2]
  · have h1 : t (x, y) = t (0, y) := apply_eq_apply_zero_of_add_one (fun x ↦ t (x, y)) (fun x ↦ by
      have h2 := hh (x + 1) y (.inr hp)
      rwa [add_sub_cancel_right] at h2) x
    have h2 : t (0, y) = t (0, 0) := apply_eq_apply_zero_of_add_one (fun y ↦ t (0, y)) (fun y ↦ by
      have h2 := hv 0 (y + 1) (.inl (hr' _))
      rwa [add_sub_cancel_right] at h2) y
    rw [h1, h2]

/-- A small position on the plane is that of a point of the torus. -/
theorem planeVertex_cast {z : ℤ × ℤ} (h1 : 2 * z.1.natAbs < L) (h2 : 2 * z.2.natAbs < L) :
    planeVertex L ((z.1 : ZMod L) + (middle L).1, (z.2 : ZMod L) + (middle L).2) = z := by
  rw [planeVertex_eq, add_sub_cancel_right, add_sub_cancel_right]
  exact Prod.ext (Z2.centred_intCast L h1) (Z2.centred_intCast L h2)

/-- **From a large torus to the plane.** -/
theorem exists_planeRatio_eq {χ : 𝔼 → K} {r : ℕ}
    (hχ : ∀ e : 𝔼, r < e.1.1.natAbs ∨ r < e.1.2.natAbs → χ e = 1) (hr : 2 * r + 6 < L)
    {t : ZMod L × ZMod L → K} (ht : ∀ e, ratio t e = χ (planeLink L e)) :
    ∃ σ : (Fin 2 → ℤ) → K, (∀ y : Fin 2 → ℤ, r < (y 0).natAbs ∨ r < (y 1).natAbs → σ y = 1) ∧
      ∀ e, planeRatio σ e = χ e := by
  classical
  set σ : (Fin 2 → ℤ) → K := fun y ↦ if r < (y 0).natAbs ∨ r < (y 1).natAbs then 1 else
    planeSpins t y * (t (0, 0))⁻¹ with hσ
  have h1 : ∀ y : Fin 2 → ℤ, r < (y 0).natAbs ∨ r < (y 1).natAbs → σ y = 1 := fun y h ↦
    ite_eq_left h
  -- near the square it is the configuration of the torus
  have h2 : ∀ x y : ℤ, x.natAbs ≤ r + 2 → y.natAbs ≤ r + 2 →
      σ ![x, y] = planeSpins t ![x, y] * (t (0, 0))⁻¹ := fun x y hx hy ↦ by
    by_cases h : r < x.natAbs ∨ r < y.natAbs
    · rw [h1 _ h]
      have h3 := planeVertex_cast (L := L) (z := (x, y)) (by dsimp only; omega)
        (by dsimp only; omega)
      have h4 : planeSpins t ![x, y] = t (0, 0) := by
        refine eq_apply_zero hr (fun e he ↦ ?_) ?_
        · rw [ht, hχ _ he]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [h3]
          exact h
      rw [h4, mul_inv_cancel]
    · exact ite_eq_right h
  have hbig : ∀ x y : ℤ, r < x.natAbs ∨ r < y.natAbs → σ ![x, y] = 1 := fun x y h ↦ h1 _ h
  refine ⟨σ, h1, fun ⟨⟨x, y⟩, i⟩ ↦ ?_⟩
  by_cases h : r + 1 < x.natAbs ∨ r + 1 < y.natAbs
  · rw [hχ _ (h.imp (fun h ↦ by dsimp only; omega) fun h ↦ by dsimp only; omega), planeRatio,
      hbig (x - 1) y (by omega), hbig x y (by omega), hbig x (y - 1) (by omega)]
    split_ifs <;> simp
  · push Not at h
    have h3 := planeVertex_cast (L := L) (z := (x, y)) (by dsimp only; omega) (by dsimp only; omega)
    have h4 := ht (((x : ZMod L) + (middle L).1, (y : ZMod L) + (middle L).2), i)
    rw [← planeRatio_planeSpins, planeLink_apply, h3] at h4
    rw [← h4]
    have h5 : ∀ p q k : K, p * k⁻¹ * (q * k⁻¹)⁻¹ = p * q⁻¹ := fun p q k ↦ by
      rw [mul_inv, inv_inv, mul_mul_mul_comm, inv_mul_cancel, mul_one]
    simp only [planeRatio]
    rw [h2 (x - 1) y (by omega) (by omega), h2 x y (by omega) (by omega),
      h2 x (y - 1) (by omega) (by omega), h5, h5]

/-! ### The bulk -/

/-- The points near the origin are far from the seam. -/
theorem isBulk_of_near {p : ZMod L × ZMod L} {r : ℕ} (hr : 8 * r + 32 < L)
    (h1 : (planeVertex L p).1.natAbs ≤ r) (h2 : (planeVertex L p).2.natAbs ≤ r) : IsBulk p := by
  have key : ∀ x : ZMod L, (x - ((L / 2 : ℕ) : ZMod L)).valMinAbs.natAbs ≤ r →
      L / 8 + 1 ≤ x.val ∧ x.val + (L / 8 + 1) ≤ L := fun x hx ↦ by
    set z := (x - ((L / 2 : ℕ) : ZMod L)).valMinAbs with hz
    have hzc : (z : ZMod L) = x - ((L / 2 : ℕ) : ZMod L) := ZMod.coe_valMinAbs _
    have h3 : x = ((((L / 2 : ℕ) : ℤ) + z).toNat : ZMod L) := by
      have h4 : ((((L / 2 : ℕ) : ℤ) + z).toNat : ℤ) = (L / 2 : ℕ) + z :=
        Int.toNat_of_nonneg (by omega)
      have h5 := congrArg (fun n : ℤ ↦ (n : ZMod L)) h4
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, hzc, add_sub_cancel] at h5
      exact h5.symm
    have h6 : x.val = (((L / 2 : ℕ) : ℤ) + z).toNat := by
      conv_lhs => rw [h3]
      exact ZMod.val_natCast_of_lt (by omega)
    omega
  exact ⟨key p.1 h1, key p.2 h2⟩

theorem isBulkLink_of_near {e : TorusLink L L} {r : ℕ} (hr : 8 * r + 40 < L)
    (h1 : (planeVertex L e.1).1.natAbs ≤ r) (h2 : (planeVertex L e.1).2.natAbs ≤ r) :
    IsBulkLink e := by
  refine ⟨isBulk_of_near (r := r) (by omega) h1 h2, ?_⟩
  obtain ⟨⟨x, y⟩, i⟩ := e
  simp only [planeVertex_eq] at h1 h2
  have h3 : ∀ x : ZMod L, x.valMinAbs.natAbs ≤ r → (x - 1).valMinAbs.natAbs ≤ r + 1 :=
    fun x hx ↦ by
    rcases centred_sub_one x (r := r) (by omega) with h | ⟨h, -⟩ <;> omega
  cases i
  · refine isBulk_of_near (r := r + 1) (by omega) ?_ ?_
    · simp only [planeVertex_eq, Bool.false_eq_true, ite_false]
      omega
    · simp only [planeVertex_eq, Bool.false_eq_true, ite_false]
      rw [sub_right_comm]
      exact h3 _ h2
  · refine isBulk_of_near (r := r + 1) (by omega) ?_ ?_
    · simp only [planeVertex_eq, ite_true]
      rw [sub_right_comm]
      exact h3 _ h1
    · simp only [planeVertex_eq, ite_true]
      omega

/-! ### The means -/

variable [Fintype K] [DecidableEq K]

/-- The means of the local operators away from the seam in the real function `φ` are those of the
state `e^{-L H}` of the untwisted model, up to `δ`. -/
def IsNearGibbs (a b : ℝ) (φ : (ZMod L × ZMod L → K) → ℝ) (δ : ℝ) : Prop :=
  ∀ (F : (ZMod L × ZMod L → K) → ℝ) (t : ZMod L × ZMod L → K), (∀ s, 0 ≤ F s) → (∀ s, F s ≤ 1) →
    (∀ s s', (∀ p, IsBulk p → s p = s' p) → F s = F s') →
      |gibbsMean a b (fun s ↦ F (configEquiv K L s)) ((configEquiv K L).symm t) -
        ∑ s, F s * (φ (s * t) * φ s)| ≤ δ

/-- The same for the operators of the square of the radius `r` around the middle of the torus. -/
def IsNearGibbsAt (r : ℕ) (a b : ℝ) (φ : (ZMod L × ZMod L → K) → ℝ) (δ : ℝ) : Prop :=
  ∀ (F : (ZMod L × ZMod L → K) → ℝ) (t : ZMod L × ZMod L → K), (∀ s, 0 ≤ F s) → (∀ s, F s ≤ 1) →
    (∀ s s', (∀ p, (planeVertex L p).1.natAbs ≤ r → (planeVertex L p).2.natAbs ≤ r → s p = s' p) →
      F s = F s') →
    (∀ p, r < (planeVertex L p).1.natAbs ∨ r < (planeVertex L p).2.natAbs → t p = 1) →
      |gibbsMean a b (fun s ↦ F (configEquiv K L s)) ((configEquiv K L).symm t) -
        ∑ s, F s * (φ (s * t) * φ s)| ≤ δ

omit [NeZero L] in
/-- **The means of the local operators in the functions `φ n` on growing tori approach those of the
state `e^{-L H}`** of the untwisted model. -/
def TendsToGibbs (a b : ℝ) {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (φ : ∀ n, (ZMod (L n) × ZMod (L n) → K) → ℝ) : Prop :=
  ∀ (r : ℕ), ∀ ε > 0, ∀ᶠ n in atTop, IsNearGibbsAt r a b (φ n) ε

omit [NeZero L] in
theorem tendsToGibbs_of_isNearGibbs {a b : ℝ} {L : ℕ → ℕ} [∀ n, NeZero (L n)]
    (hL : Tendsto L atTop atTop) {φ : ∀ n, (ZMod (L n) × ZMod (L n) → K) → ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hφ : ∀ n, IsNearGibbs a b (φ n) (δ n)) : TendsToGibbs a b φ :=
  fun r ε hε ↦ by
    filter_upwards [hL.eventually_ge_atTop (8 * r + 33), hδ.eventually (ge_mem_nhds hε)]
      with n hn hδn F t h0 h1 hF _
    exact (hφ n F t h0 h1 fun s s' h ↦ hF s s' fun p h2 h3 ↦
      h p (isBulk_of_near (r := r) (by omega) h2 h3)).trans hδn

/-- The square of the points with coordinates at most `r`. -/
def square (r : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) r

theorem mem_square {r : ℕ} {y : Fin 2 → ℤ} :
    y ∈ square r ↔ (y 0).natAbs ≤ r ∧ (y 1).natAbs ≤ r := by
  simp only [square, Fintype.mem_piFinset, Fin.forall_fin_two, Finset.mem_Icc]
  omega

/-- **The means of local operators of the dual model converge.** -/
theorem exists_tendsto_mean_real {a b : ℝ} (H : HasLocalLimits 2 K a b) {r : ℕ}
    {F₀ : ((Fin 2 → ℤ) → K) → ℝ} {t₀ : (Fin 2 → ℤ) → K} (h0 : ∀ s, 0 ≤ F₀ s)
    (h1 : ∀ s, F₀ s ≤ 1) (hF₀ : ∀ s s', (∀ y ∈ square r, s y = s' y) → F₀ s = F₀ s')
    (ht₀ : ∀ y ∉ square r, t₀ y = 1) :
    ∃ z : ℝ, ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)], Tendsto L atTop atTop →
      ∀ φ : ∀ n, (ZMod (L n) × ZMod (L n) → K) → ℝ, TendsToGibbs a b φ →
          Tendsto (fun n ↦ ∑ s, F₀ (planeSpins s) * (φ n (s * torusSpins (L n) t₀) * φ n s)) atTop
            (𝓝 z) := by
  obtain ⟨z, hz⟩ := H h0 h1 hF₀ ht₀
  refine ⟨z, fun L _ hL φ hφ ↦ Metric.tendsto_atTop'.2 fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hz (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hL.eventually_ge_atTop (max M₀ (8 * r + 33))).and
    (hφ r (ε / 4) (by positivity)))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hn₀ n hn.le
  have h4 := hM₀ (L n) ((le_max_left _ _).trans h2) ![(middle (L n)).1, (middle (L n)).2]
  have h5 := h3 (fun s ↦ F₀ (planeSpins s)) (torusSpins (L n) t₀) (fun s ↦ h0 _)
    (fun s ↦ h1 _) (fun s s' h ↦ hF₀ _ _ fun y hy ↦ by
      obtain ⟨h6, h7⟩ := mem_square.1 hy
      have h8 := (le_max_right _ _).trans h2
      have h9 := planeVertex_cast (L := L n) (z := (y 0, y 1)) (by dsimp only; omega)
        (by dsimp only; omega)
      exact h _ (by rw [h9]; exact h6) (by rw [h9]; exact h7)) fun p hp ↦ ht₀ _ fun h ↦ by
        have h6 := mem_square.1 h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h6
        omega
  have h6 : (fun s ↦ F₀ (planeSpins (configEquiv K (L n) s))) =
      placeFun F₀ ![(middle (L n)).1, (middle (L n)).2] := by
    funext s
    rw [placeFun]
    congr 1
    funext y
    rw [planeSpins, configEquiv_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h7 : (configEquiv K (L n)).symm (torusSpins (L n) t₀) =
      placeShift t₀ ![(middle (L n)).1, (middle (L n)).2] := by
    rw [Equiv.symm_apply_eq]
    funext p
    rw [configEquiv_apply, placeShift, torusSpins]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h6, h7] at h5
  rw [Real.dist_eq]
  have h8 := abs_le.1 h4
  have h9 := abs_le.1 h5
  rw [abs_lt]
  constructor <;> linarith

/-- The same for complex functions of modulus at most one. -/
theorem exists_tendsto_mean {a b : ℝ} (H : HasLocalLimits 2 K a b) {r : ℕ}
    {F₀ : ((Fin 2 → ℤ) → K) → ℂ} {t₀ : (Fin 2 → ℤ) → K}
    (h1 : ∀ s, ‖F₀ s‖ ≤ 1) (hF₀ : ∀ s s', (∀ y ∈ square r, s y = s' y) → F₀ s = F₀ s')
    (ht₀ : ∀ y ∉ square r, t₀ y = 1) :
    ∃ z : ℂ, ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)], Tendsto L atTop atTop →
      ∀ φ : ∀ n, (ZMod (L n) × ZMod (L n) → K) → ℝ, TendsToGibbs a b φ →
          Tendsto (fun n ↦ ∑ s, F₀ (planeSpins s) *
            ((φ n (s * torusSpins (L n) t₀) * φ n s : ℝ) : ℂ)) atTop (𝓝 z) := by
  have key : ∀ g : ℂ → ℝ, (∀ w, |g w| ≤ ‖w‖) → ∃ z : ℝ, ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)],
      Tendsto L atTop atTop →
      ∀ φ : ∀ n, (ZMod (L n) × ZMod (L n) → K) → ℝ, TendsToGibbs a b φ →
          Tendsto (fun n ↦ ∑ s, max (g (F₀ (planeSpins s))) 0 *
            (φ n (s * torusSpins (L n) t₀) * φ n s)) atTop (𝓝 z) := fun g hg ↦
    exists_tendsto_mean_real (F₀ := fun s ↦ max (g (F₀ s)) 0) H
      (fun s ↦ le_max_right _ _)
      (fun s ↦ max_le ((le_abs_self _).trans ((hg _).trans (h1 s))) zero_le_one)
      (fun s s' h ↦ by rw [hF₀ s s' h]) ht₀
  obtain ⟨z₁, h₁⟩ := key Complex.re Complex.abs_re_le_norm
  obtain ⟨z₂, h₂⟩ := key (fun w ↦ -w.re) fun w ↦ by rw [abs_neg]; exact Complex.abs_re_le_norm w
  obtain ⟨z₃, h₃⟩ := key Complex.im Complex.abs_im_le_norm
  obtain ⟨z₄, h₄⟩ := key (fun w ↦ -w.im) fun w ↦ by rw [abs_neg]; exact Complex.abs_im_le_norm w
  refine ⟨((z₁ - z₂ : ℝ) : ℂ) + ((z₃ - z₄ : ℝ) : ℂ) * Complex.I, fun L _ hL φ hφ ↦ ?_⟩
  have h5 := (Complex.continuous_ofReal.tendsto _).comp
    ((h₁ L hL φ hφ).sub (h₂ L hL φ hφ))
  have h6 := (Complex.continuous_ofReal.tendsto _).comp
    ((h₃ L hL φ hφ).sub (h₄ L hL φ hφ))
  refine (h5.add (h6.mul_const Complex.I)).congr fun n ↦ ?_
  simp only [Function.comp_apply, ← sum_sub_distrib, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (F₀ (planeSpins s))]
  ring

end LGT.AbelianPotts

end
