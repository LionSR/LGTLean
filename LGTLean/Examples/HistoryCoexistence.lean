/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryBadCells
import LGTLean.Net.BadCells

/-!
# Flat and excited plaquettes do not coexist for a gauge group of large order

The closed histories of `LGTLean/Examples/HistoryChessboard.lean`, for a finite group `G` of large
order, abelian or not, `t ^ 224 = |G|`, on the `L × L` torus with `L = 2 ℓ ≥ 464`.

* `LGT.HistoryCells.closedSum_true_le_pow`: bad cells everywhere have at most the part `(24/t) ^ L³`
  of the total weight.
* `LGT.HistoryCells.flat_excited_le`: **the histories in which one plaquette is flat at the
  beginning of a slab, and another one is not at the beginning of another slab, have at most the
  part `(768 e + 2) u` of the total weight**, if bad cells in any set `A` have at most the part
  `u ^ (4 #A)`. Between an ordered cell and one that is not there is a bad cell
  (`LGT.HistoryCells.isBadBox_or`), and Peierls' argument applies (`LGT.BadCells.separated_le`).
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

noncomputable section

namespace LGT.HistoryCells

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-! ### The numbers -/

theorem exp_half_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp (y / 2) ≤ 1 + y := by
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := y / 2) (by linarith) (by linarith)
  refine h2.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

set_option maxRecDepth 3000 in
/-- **Bad cells everywhere are improbable** for a group of large order: `t ^ 224 = |G|`, the
electric coupling is `4 p log |G|` for a slab, and the magnetic one `4 β` with `β ≥ log |G|`. -/
theorem closedSum_true_le_pow_of_slab {t β p : ℝ} (hp : 1 ≤ p)
    (ht : 1 ≤ t) (hq : t ^ 224 = Fintype.card G)
    (hlog : p * 4928 * Real.log (t ^ 4) ≤ t ^ 4) (hℓ : 464 ≤ 2 * ℓ)
    (hr : p * (4 * Real.log (Fintype.card G)) ≤ r) (hβ : Real.log (Fintype.card G) ≤ β) :
    closedSum G r (p * (4 * Real.log (Fintype.card G)) / (r * Fintype.card G)) (Real.exp (β / r))
        (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      closedSum G r (p * (4 * Real.log (Fintype.card G)) / (r * Fintype.card G)) (Real.exp (β / r))
        (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) *
          (24 / t) ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)) := by
  have hp0 := zero_lt_one.trans_le hp
  have ht0 : 0 < t := one_pos.trans_le ht
  set q : ℝ := (Fintype.card G : ℝ) with hqd
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  set s := t ^ 4 with hs
  have hs1 : 1 ≤ s := one_le_pow₀ ht
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsq : s ^ 56 = q := by rw [hs, ← pow_mul, hq]
  have hq1 : 1 ≤ q := by rw [← hsq]; exact one_le_pow₀ hs1
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hlq : Real.log q = 56 * Real.log s := by
    rw [← hsq, Real.log_pow]
    norm_num
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hsq' : s ≤ q := by
    rw [← hsq]
    exact le_self_pow₀ hs1 (by norm_num)
  set x := p * (4 * Real.log q) / (r * q) with hx
  have hx0 : 0 ≤ x := by positivity
  have hw1 : 1 ≤ Real.exp (β / r) := Real.one_le_exp (div_nonneg (hlq0.trans hβ) hr0.le)
  refine (closedSum_true_le_mul hx0 hw1 hs1 hsq).trans
    (mul_le_mul_of_nonneg_left ?_ (closedSum_nonneg _ _ _))
  set L := 2 * ℓ with hL
  have hcard : Fintype.card (Fin 3 → ZMod L) = L ^ 3 := by simp [ZMod.card]
  -- the first factor
  have h1 : (1 + 11 * x * s ^ 55) ^ (L * r) ≤ Real.exp (L / 2) := by
    have h2 : 11 * x * s ^ 55 * (L * r) = p * 2464 * Real.log s / s * L := by
      rw [hx, hlq, ← hsq]
      field_simp
      ring
    calc _ ≤ Real.exp (11 * x * s ^ 55) ^ (L * r) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (11 * x * s ^ 55)]) _
      _ = Real.exp (p * 2464 * Real.log s / s * L) := by
          rw [← Real.exp_natCast_mul, ← h2]
          push_cast
          ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h3 : p * 2464 * Real.log s / s ≤ 1 / 2 := by
            rw [div_le_iff₀ hs0]
            linarith
          calc _ ≤ 1 / 2 * (L : ℝ) := by gcongr
            _ = _ := by ring
  have h2 : (2 * s ^ 58 * (1 + 11 * x * s ^ 55) ^ (L * r)) ^ (2 * L ^ 2) ≤
      (2 * t * Real.exp 1) ^ (L ^ 3) := by
    calc _ ≤ (2 * s ^ 58 * Real.exp (L / 2)) ^ (2 * L ^ 2) := by gcongr
      _ = 2 ^ (2 * L ^ 2) * t ^ (464 * L ^ 2) * Real.exp 1 ^ (L ^ 3) := by
          rw [mul_pow, mul_pow, hs, ← pow_mul, ← pow_mul, ← Real.exp_natCast_mul,
            ← Real.exp_natCast_mul]
          congr 2
          · ring_nf
          · push_cast
            ring
      _ ≤ 2 ^ (L ^ 3) * t ^ (L ^ 3) * Real.exp 1 ^ (L ^ 3) := by
          have h3 : 464 * L ^ 2 ≤ L ^ 3 := by
            rw [pow_succ' L 2]
            exact Nat.mul_le_mul_right _ hℓ
          have h4 : 2 * L ^ 2 ≤ L ^ 3 := (Nat.mul_le_mul_right _ (by norm_num)).trans h3
          gcongr
          exact one_le_two
      _ = _ := by rw [← mul_pow, ← mul_pow]
  -- the second factor
  have h3 : s⁻¹ + (Real.exp (β / r) ^ r)⁻¹ + 4 * ((1 + q * x) ^ r)⁻¹ + 4 * (s ^ 14)⁻¹ ≤
      (4 / t ^ 2) ^ 2 := by
    have e1 : (Real.exp (β / r) ^ r)⁻¹ ≤ s⁻¹ := by
      refine inv_anti₀ hs0 ?_
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hr0.ne']
      refine hsq'.trans ?_
      rw [← Real.exp_log hq0]
      exact Real.exp_le_exp.2 hβ
    have e2 : ((1 + q * x) ^ r)⁻¹ ≤ s⁻¹ := by
      refine inv_anti₀ hs0 (hsq'.trans ?_)
      have h4 : q * x = p * (4 * Real.log q) / r := by
        rw [hx]
        field_simp
      have h5 := exp_half_le (y := q * x) (by positivity) (by
        rw [h4, div_le_one hr0]
        exact hr)
      calc q = Real.exp (Real.log q) := (Real.exp_log hq0).symm
        _ ≤ Real.exp (q * x / 2) ^ r := by
            rw [← Real.exp_natCast_mul, h4]
            refine Real.exp_le_exp.2 ?_
            have : (r : ℝ) * (p * (4 * Real.log q) / r / 2) = p * 2 * Real.log q := by
              field_simp
              ring
            nlinarith [mul_le_mul_of_nonneg_right hp hlq0]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h5 _
    have e3 : (s ^ 14)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (le_self_pow₀ hs1 (by norm_num))
    have e4 : (4 / t ^ 2) ^ 2 = 16 * s⁻¹ := by
      rw [hs]
      field_simp
      norm_num
    rw [e4]
    have : 0 < s⁻¹ := by positivity
    linarith
  have h4 : 2 * (#(evenPlaqs ℓ) * L) = L ^ 3 := by
    rw [← mul_assoc, two_mul_card_evenPlaqs]
    ring
  rw [hcard]
  calc _ ≤ (2 * t * Real.exp 1) ^ (L ^ 3) * ((4 / t ^ 2) ^ 2) ^ (#(evenPlaqs ℓ) * L) := by gcongr
    _ = (2 * t * Real.exp 1 * (4 / t ^ 2)) ^ (L ^ 3) := by rw [← pow_mul, h4, ← mul_pow]
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h5 : 2 * t * Real.exp 1 * (4 / t ^ 2) = 8 * Real.exp 1 / t := by
          field_simp
          ring
        rw [h5]
        gcongr
        linarith [Real.exp_one_lt_three]

/-- **Bad cells everywhere are improbable** for a group of large order: `t ^ 224 = |G|`, the
electric coupling is `4 log |G|` for a slab, and the magnetic one `4 β` with `β ≥ log |G|`. -/
theorem closedSum_true_le_pow {t β : ℝ} (ht : 1 ≤ t) (hq : t ^ 224 = Fintype.card G)
    (hlog : 4928 * Real.log (t ^ 4) ≤ t ^ 4) (hℓ : 464 ≤ 2 * ℓ)
    (hr : 4 * Real.log (Fintype.card G) ≤ r) (hβ : Real.log (Fintype.card G) ≤ β) :
    closedSum G r (4 * Real.log (Fintype.card G) / (r * Fintype.card G)) (Real.exp (β / r))
        (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      closedSum G r (4 * Real.log (Fintype.card G) / (r * Fintype.card G)) (Real.exp (β / r))
        (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) *
          (24 / t) ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)) := by
  simpa only [one_mul] using closedSum_true_le_pow_of_slab (G := G) (ℓ := ℓ) (r := r)
    (p := 1) le_rfl ht hq (by simpa only [one_mul] using hlog) hℓ
    (by simpa only [one_mul] using hr) hβ

/-! ### Two plaquettes -/

/-- The cell is ordered. -/
def IsOrderedBox (g : Site ℓ r → G) (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  IsOrdered r (b 0, b 1) (slice g (b 2))

/-- The cell is bad. -/
def IsBadBox (g : Site ℓ r → G) (b : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  IsBad r (b 0, b 1) (slice g (b 2))

/-- A cell that is neither bad nor ordered is disordered. -/
theorem disordered_of_not {g : Site ℓ r → G} {b : Fin 3 → ZMod (2 * ℓ)} (h : ¬ IsBadBox g b)
    (h' : ¬ IsOrderedBox g b) : IsDisordered r (b 0, b 1) (slice g (b 2)) := by
  by_contra h2
  exact h ⟨h', h2⟩

theorem slice_succ (g : Site ℓ r → G) (n : ZMod (2 * ℓ)) : slice g (n + 1) 0 = slice g n r := by
  funext e
  simp only [slice, map_add, slabStart_one, Nat.cast_zero, add_zero]

/-- **Between an ordered cell and one that is not there is a bad cell.** -/
theorem isBadBox_or (g : Site ℓ r → G) (b : Fin 3 → ZMod (2 * ℓ)) (k : Fin 3)
    (h : ¬ (IsOrderedBox g b ↔ IsOrderedBox g (b + Pi.single k 1))) :
    IsBadBox g b ∨ IsBadBox g (b + Pi.single k 1) := by
  set c : Fin 3 → ZMod (2 * ℓ) := b + Pi.single k 1 with hc
  by_contra! hb
  obtain ⟨hb1, hb2⟩ := hb
  -- an ordered and a disordered cell with a common link or time
  have key : ∀ b b' : Fin 3 → ZMod (2 * ℓ), IsOrderedBox g b → ¬ IsBadBox g b' →
      ¬ IsOrderedBox g b' → ((∃ e, e ∈ plaquetteLinks (b 0, b 1) ∧ e ∈ plaquetteLinks (b' 0, b' 1))
          ∧
        b 2 = b' 2) ∨ ((b 0, b 1) = (b' 0, b' 1) ∧ (b' 2 = b 2 + 1 ∨ b 2 = b' 2 + 1)) → False :=
    fun b b' h1 h2 h3 h4 ↦ by
      obtain ⟨h5, h6⟩ := disordered_of_not h2 h3
      rcases h4 with ⟨⟨e, he, he'⟩, h8⟩ | ⟨h8, h9 | h9⟩
      · exact h5 e he' (h8 ▸ (h1 r le_rfl).1 e he)
      · have h7 := h6 0 (Nat.zero_le r)
        rw [← h8, h9, slice_succ] at h7
        exact h7 (h1 r le_rfl).2
      · have h10 := (h1 0 (Nat.zero_le r)).2
        rw [h9, slice_succ, h8] at h10
        exact h6 r le_rfl h10
  have hcommon : (∃ e, e ∈ plaquetteLinks (b 0, b 1) ∧ e ∈ plaquetteLinks (c 0, c 1)) ∧ b 2 = c 2 ∨
      (b 0, b 1) = (c 0, c 1) ∧ c 2 = b 2 + 1 := by
    fin_cases k
    · exact .inl ⟨⟨((b 0 + 1, b 1), true), by simp [mem_sideSet], by simp [hc, mem_sideSet]⟩,
        by simp [hc]⟩
    · exact .inl ⟨⟨((b 0, b 1 + 1), false), by simp [mem_sideSet], by simp [hc, mem_sideSet]⟩,
        by simp [hc]⟩
    · exact .inr ⟨by simp [hc], by simp [hc]⟩
  by_cases h1 : IsOrderedBox g b
  · have h2 : ¬ IsOrderedBox g c := fun h2 ↦ h ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    refine key b _ h1 hb2 h2 ?_
    rcases hcommon with h3 | ⟨h3, h4⟩
    exacts [.inl h3, .inr ⟨h3, .inl h4⟩]
  · have h2 : IsOrderedBox g c := by
      by_contra h2
      exact h (iff_of_false h1 h2)
    refine key _ b h2 hb1 h1 ?_
    rcases hcommon with ⟨⟨e, he, he'⟩, h3⟩ | ⟨h3, h4⟩
    exacts [.inl ⟨⟨e, he', he⟩, h3.symm⟩, .inr ⟨h3.symm, .inr h4⟩]

/-- **A flat and an excited plaquette together are improbable**, at the beginnings of any two
slabs. -/
theorem flat_excited_le {x w u : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1) (hz : 0 < ∑ g : Site ℓ r → G, circleWeight x w g)
    (h : ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)), closedSum G r x w (fun b ↦ decide (b ∈ A)) ≤
      (∑ g : Site ℓ r → G, circleWeight x w g) * (u ^ 4) ^ #A)
    (p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (n n' : ZMod (2 * ℓ)) :
    eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
        {g | Flat p (slice g n 0) ∧ ¬ Flat p' (slice g n' 0)} ≤
      (768 * Real.exp 1 + 2) * u * ∑ g : Site ℓ r → G, circleWeight x w g := by
  classical
  set z := ∑ g : Site ℓ r → G, circleWeight x w g with hzd
  set ρ : (Site ℓ r → G) → ℝ := fun g ↦ z⁻¹ * circleWeight x w g with hρd
  have hρ : ∀ g, 0 ≤ ρ g := fun g ↦ mul_nonneg (inv_nonneg.2 hz.le) (circleWeight_nonneg hx hw g)
  have hscale : ∀ S : Set (Site ℓ r → G),
      eventWeight ρ S = z⁻¹ * eventWeight (circleWeight x w) S := fun S ↦ by
      rw [eventWeight, eventWeight, mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      by_cases hg : g ∈ S <;> simp [hg, hρd]
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  have hbad : ∀ T : Finset (Fin 3 → ZMod (2 * ℓ)),
      eventWeight ρ {g | ∀ b ∈ T, IsBadBox g b} ≤ u ^ (4 * #T) := fun T ↦ by
    rw [hscale, inv_mul_le_iff₀ hz, pow_mul]
    refine le_trans (le_of_eq ?_) (h T)
    rw [closedSum_eq hx, eventWeight_eq_sum_filter, sum_filter]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    rfl
  have hone : ∀ b, eventWeight ρ {g | IsBadBox g b} ≤ u := fun b ↦ by
    have h1 := hbad {b}
    simp only [mem_singleton, forall_eq, card_singleton, mul_one] at h1
    exact h1.trans (pow_le_of_le_one hu0 hu1 (by norm_num))
  set b : Fin 3 → ZMod (2 * ℓ) := ![p.1, p.2, n] with hb
  set b' : Fin 3 → ZMod (2 * ℓ) := ![p'.1, p'.2, n'] with hb'
  have h3 := BadCells.separated_le hρ hbad (isBadBox_or (G := G) (ℓ := ℓ) (r := r)) (by norm_num)
    hu0 hu b b'
  have h4 : eventWeight ρ {g | Flat p (slice g n 0) ∧ ¬ Flat p' (slice g n' 0)} ≤
      (768 * Real.exp 1 + 2) * u := by
    calc _ ≤ eventWeight ρ ({g | IsBadBox g b} ∪ ({g | IsBadBox g b'} ∪
          {g | ¬ (IsOrderedBox g b ↔ IsOrderedBox g b')})) := by
          refine eventWeight_mono hρ fun g hg ↦ ?_
          by_contra h5
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h5
          obtain ⟨h6, h7, h8⟩ := h5
          have h9 : IsOrderedBox g b := by
            by_contra h9
            exact (disordered_of_not h6 h9).2 0 (Nat.zero_le r) hg.1
          exact hg.2 (h8.1 h9 0 (Nat.zero_le r)).2
      _ ≤ _ := (eventWeight_union_le hρ _ _).trans
          (add_le_add_right (eventWeight_union_le hρ _ _) _)
      _ ≤ u + (u + (3 : ℕ) * (256 * Real.exp 1 * u)) :=
          add_le_add (hone b) (add_le_add (hone b') h3)
      _ = _ := by push_cast; ring
  rw [hscale, inv_mul_le_iff₀ hz] at h4
  exact h4.trans_eq (mul_comm _ _)

end LGT.HistoryCells

end
