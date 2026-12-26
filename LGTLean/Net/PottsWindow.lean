/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsTransition

/-!
# The window of the transition in the inverse temperature

For the projection `h = 1 - P` on zero flux of a commutative group with `q` elements the link
weights of `e^{-s h}` are those of the Potts model with `b = 1 + q / (e^s - 1)` (`LGT.Potts.bond`).
The theorem of `LGTLean/Net/PottsTransition.lean` is written here in the variable `s`: there is
`s₀`, 
`|s₀ - (1 - 1/D) log q| ≤ 5`,

such that for `s ≤ s₀ - C / L^D` nearly all links are ordered and for `s ≥ s₀ + C / L^D` nearly all
are disordered (`LGT.Potts.exists_window`). This file mentions no gauge theory; it belongs in
QICLean.
-/

open Finset

namespace LGT

namespace Potts

/-- The weight of an ordered link relative to a disordered one, `1 + q / (e^s - 1)`. -/
noncomputable def bond (q s : ℝ) : ℝ := 1 + q / (Real.exp s - 1)

theorem exp_sub_one_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 :=
  sub_pos.2 (Real.one_lt_exp_iff.2 hs)

theorem one_le_bond {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) : 1 ≤ bond q s :=
  le_add_of_nonneg_right (div_nonneg hq (exp_sub_one_pos hs).le)

theorem bond_anti {q s s' : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (h : s ≤ s') : bond q s' ≤ bond q s := by
  have h1 := exp_sub_one_pos hs
  have h2 := Real.exp_le_exp.2 h
  exact add_le_add_right (div_le_div_of_nonneg_left hq h1 (by linarith)) 1

/-- **The change of the bond with `s`**: `b(s - x) ≥ e^{x/2} b(s)` as long as `b(s) ≥ 2`. -/
theorem exp_mul_bond_le {q s x : ℝ} (hx : 0 ≤ x) (hsx : 0 < s - x)
    (hb : 2 ≤ bond q s) : Real.exp (x / 2) * bond q s ≤ bond q (s - x) := by
  have hs : 0 < s := by linarith
  have h1 := exp_sub_one_pos hs
  have h2 := exp_sub_one_pos hsx
  set t := q / (Real.exp s - 1) with ht
  have ht1 : 1 ≤ t := by rw [bond] at hb; linarith
  set r := Real.exp (x / 2) with hr
  have hr1 : 1 ≤ r := Real.one_le_exp (by linarith)
  have hr2 : r ^ 2 = Real.exp x := by rw [hr, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  -- `(e^s - 1) / (e^{s-x} - 1) ≥ e^x`
  have h3 : r ^ 2 * t ≤ q / (Real.exp (s - x) - 1) := by
    have h4 : r ^ 2 * (Real.exp (s - x) - 1) ≤ Real.exp s - 1 := by
      rw [hr2, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
      have := Real.one_le_exp hx
      linarith
    rw [le_div_iff₀ h2]
    have h5 : t * (Real.exp s - 1) = q := div_mul_cancel₀ _ h1.ne'
    calc r ^ 2 * t * (Real.exp (s - x) - 1) = t * (r ^ 2 * (Real.exp (s - x) - 1)) := by ring
      _ ≤ t * (Real.exp s - 1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = q := h5
  rw [bond, bond, ← ht]
  nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hr1)
    (sub_nonneg.2 hr1)]

variable (D : ℕ)

/-- **The window.** Let `D ≥ 2`, `0 < ε ≤ 1/8` and `Y ≥ 1`. There is `q₀` such that for every set of
`q ≥ q₀` colours and all large `L = 4 ℓ` there is `s₀` with `|s₀ - (1 - 1/D) log q| ≤ 5`,
`Y ≤ e^{s₀} - 1`, `Y (e^{s₀} - 1) ≤ q` and the following property, `C = 2 log (16 / ε²)`: for the
Potts model with the bond `1 + q / (e^s - 1)` the mean fraction of the ordered links is at least
`1 - 4 ε` if `0 < s ≤ s₀ - C / L^D`, and at most `4 ε` if `s ≥ s₀ + C / L^D`. -/
theorem exists_window (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) {Y : ℝ} (hY : 1 ≤ Y) :
    ∃ q₀ : ℕ, ∀ {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X], q₀ ≤ Fintype.card X →
      ∃ ℓ₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], ℓ₀ ≤ ℓ → ∃ s₀ : ℝ, 0 < s₀ ∧
        |s₀ - (1 - (D : ℝ)⁻¹) * Real.log (Fintype.card X)| ≤ 5 ∧ Y ≤ Real.exp s₀ - 1 ∧
        Y * (Real.exp s₀ - 1) ≤ Fintype.card X ∧
        (∀ s, 0 < s → s ≤ s₀ - 2 * Real.log (16 / ε ^ 2) / ((2 * (2 * ℓ) : ℕ) : ℝ) ^ D →
          (1 - 4 * ε) * Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) *
            ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 (bond (Fintype.card X) s) g ≤
              ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X,
                weight 1 (bond (Fintype.card X) s) g * #(orderedLinks g)) ∧
        ∀ s, s₀ + 2 * Real.log (16 / ε ^ 2) / ((2 * (2 * ℓ) : ℕ) : ℝ) ^ D ≤ s →
          ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X,
              weight 1 (bond (Fintype.card X) s) g * #(orderedLinks g) ≤
            4 * ε * Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) *
              ∑ g : (Fin D → ZMod (2 * (2 * ℓ))) → X, weight 1 (bond (Fintype.card X) s) g := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  obtain ⟨q₁, hq₁⟩ := exists_jump D hD hε hε1
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (32 * (Y + 4))
  refine ⟨max q₁ (n₀ ^ D), fun {X} _ _ _ hq ↦ ?_⟩
  obtain ⟨ℓ₁, hℓ₁⟩ := hq₁ ((le_max_left _ _).trans hq)
  set q : ℝ := (Fintype.card X : ℝ) with hqdef
  set K : ℝ := 2 * Real.log (16 / ε ^ 2) with hK
  have hK0 : 0 ≤ K := by
    refine mul_nonneg zero_le_two (Real.log_nonneg ?_)
    rw [one_le_div (by positivity)]
    nlinarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (K / Real.log 2)
  -- the numbers `q` and `v = q^{1/D}`
  have hq32 : (n₀ : ℝ) ^ D ≤ q := by
    have h1 := (le_max_right _ _).trans hq
    rw [hqdef]
    exact_mod_cast h1
  have hn₀0 : (0 : ℝ) < n₀ := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq32
  set v : ℝ := q ^ ((D : ℝ)⁻¹) with hv
  have hvpos : 0 < v := Real.rpow_pos_of_pos hq0 _
  have hvD : v ^ D = q := Real.rpow_inv_natCast_pow hq0.le (by omega)
  have hvY : 32 * (Y + 4) ≤ v :=
    hn₀.trans (le_of_pow_le_pow_left₀ (by omega) hvpos.le (hvD ▸ hq32))
  refine ⟨max ℓ₁ (n₁ + 1), fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨b₀, hb1, hbl, hbu, -, hup, hdown⟩ := hℓ₁ ℓ ((le_max_left _ _).trans hℓ)
  have hbY : Y + 4 ≤ b₀ := by linarith
  -- the point `s₀`
  set y : ℝ := q / (b₀ - 1) with hy
  have hb0' : 0 < b₀ - 1 := by linarith
  have hy0 : 0 < y := div_pos hq0 hb0'
  set s₀ : ℝ := Real.log (1 + y) with hs₀
  have hes : Real.exp s₀ = 1 + y := Real.exp_log (by linarith)
  have hs0 : 0 < s₀ := Real.log_pos (by linarith)
  have hbond : bond q s₀ = b₀ := by
    rw [bond, hes, add_sub_cancel_left, hy, div_div_cancel₀ hq0.ne', add_sub_cancel]
  -- the bounds of `y`
  have hqv : v * v ≤ q := by
    rw [← hvD, ← sq]
    exact pow_le_pow_right₀ (by linarith) hD
  have hylow : q / v / 32 ≤ y := by
    rw [hy, div_div, div_le_div_iff₀ (by positivity) hb0']
    exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
  have hyup : 1 + y ≤ 64 * (q / v) := by
    have h1 : y ≤ 2 * (32 * (q / v)) / 1.5 := by
      rw [hy, div_le_div_iff₀ hb0' (by norm_num)]
      have h2 : q / v * v = q := div_mul_cancel₀ _ hvpos.ne'
      have h3 : 0 < q / v := div_pos hq0 hvpos
      calc q * 1.5 = q / v * (1.5 * v) := by rw [mul_left_comm, h2, mul_comm]
        _ ≤ q / v * (64 * (b₀ - 1)) := mul_le_mul_of_nonneg_left (by linarith) h3.le
        _ = _ := by ring
    have h4 : v ≤ q / v := (le_div_iff₀ hvpos).2 hqv
    norm_num at h1
    linarith
  have hvq : v ≤ q / v := (le_div_iff₀ hvpos).2 hqv
  have hyY : Y ≤ y := by linarith
  -- the length of the window
  set M : ℝ := ((2 * (2 * ℓ) : ℕ) : ℝ) ^ D with hM
  have hℓ1 : 0 < ℓ := NeZero.pos ℓ
  have hMℓ : (n₁ + 1 : ℝ) ≤ M := by
    have h1 : (n₁ + 1 : ℝ) ≤ ((2 * (2 * ℓ) : ℕ) : ℝ) := by
      have h2 : n₁ + 1 ≤ 2 * (2 * ℓ) := ((le_max_right _ _).trans hℓ).trans (by omega)
      exact_mod_cast h2
    refine h1.trans (le_self_pow₀ ?_ (by omega))
    exact_mod_cast (by omega : 1 ≤ 2 * (2 * ℓ))
  have hM0 : 0 < M := by have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _; linarith
  have h𝒩 : (Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) : ℝ) = M * D := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, hM]
    push_cast
    ring
  set x : ℝ := K / M with hx
  have hx0 : 0 ≤ x := div_nonneg hK0 hM0.le
  have hx2 : x ≤ Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [div_le_iff₀ hl2] at hn₁
    rw [hx, div_le_iff₀ hM0]
    nlinarith
  have hshift : ∀ r : ℝ, Real.exp (x / 2) ≤ r →
      16 / ε ^ 2 ≤ r ^ Fintype.card ((Fin D → ZMod (2 * (2 * ℓ))) × Fin D) := fun r hr ↦ by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hr _)
    rw [← Real.exp_natCast_mul, h𝒩]
    have h1 : M * D * (x / 2) = D * Real.log (16 / ε ^ 2) := by
      rw [hx, hK]
      field_simp
    have hlog : 0 ≤ Real.log (16 / ε ^ 2) := by linarith
    rw [h1]
    calc 16 / ε ^ 2 = Real.exp (Real.log (16 / ε ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_left hlog
        (by exact_mod_cast (by omega : 1 ≤ D)))
  refine ⟨s₀, hs0, ?_, by rw [hes]; linarith, ?_, fun s hs hss ↦ ?_, fun s hss ↦ ?_⟩
  · -- the location
    have h1 : Real.log (q / v) = (1 - (D : ℝ)⁻¹) * Real.log q := by
      rw [Real.log_div hq0.ne' hvpos.ne', hv, Real.log_rpow hq0]
      ring
    have hqv0 : 0 < q / v := div_pos hq0 hvpos
    have h64 : Real.log 64 ≤ 5 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h2 : s₀ ≤ Real.log 64 + Real.log (q / v) := by
      rw [← Real.log_mul (by norm_num) hqv0.ne', hs₀]
      exact Real.log_le_log (by linarith) hyup
    have h3 : Real.log (q / v) - Real.log 64 ≤ s₀ := by
      rw [← Real.log_div hqv0.ne' (by norm_num), hs₀]
      refine Real.log_le_log (by positivity) ?_
      have : q / v / 64 ≤ q / v / 32 := by linarith
      linarith
    rw [← h1, abs_le]
    constructor <;> linarith
  · rw [hes, add_sub_cancel_left, hy, mul_div_assoc', div_le_iff₀ hb0']
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
  · -- the ordered side
    have hxs : 0 < s₀ - x := lt_of_lt_of_le hs hss
    have h1 := exp_mul_bond_le hx0 hxs (hbond ▸ by linarith : 2 ≤ bond q s₀)
    rw [hbond] at h1
    have h2 := h1.trans (bond_anti hq0.le hs hss)
    have hb0 : 0 < b₀ := by linarith
    refine hup _ ?_ (hshift _ ((le_div_iff₀ hb0).2 h2))
    have := Real.one_le_exp (by linarith : 0 ≤ x / 2)
    exact (le_mul_of_one_le_left hb0.le this).trans h2
  · -- the disordered side
    have hs1 : 0 < s₀ + x := by linarith
    have h1 : 2 ≤ bond q (s₀ + x) := by
      have h2 : Real.exp (s₀ + x) - 1 ≤ q := by
        have h3 : Real.exp x ≤ 2 := by
          rw [← Real.exp_log (two_pos : (0 : ℝ) < 2)]
          exact Real.exp_le_exp.2 hx2
        have h4 : y ≤ q / 4 := by
          rw [hy]
          exact div_le_div_of_nonneg_left hq0.le (by norm_num) (by linarith)
        rw [Real.exp_add, hes]
        have h5 : (1 + y) * Real.exp x ≤ (1 + y) * 2 :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        have h6 : 4 ≤ q := (by linarith : 4 ≤ v).trans
          ((le_mul_of_one_le_left hvpos.le (by linarith)).trans hqv)
        linarith
      rw [bond]
      have := (one_le_div (exp_sub_one_pos hs1)).2 h2
      linarith
    have h2 := exp_mul_bond_le hx0 (by rw [add_sub_cancel_right]; exact hs0 : 0 < s₀ + x - x) h1
    rw [add_sub_cancel_right, hbond] at h2
    have hs' : 0 < s := lt_of_lt_of_le hs1 hss
    have h3 := bond_anti hq0.le hs1 hss
    have hbs := one_le_bond hq0.le hs'
    have h4 : Real.exp (x / 2) * bond q s ≤ b₀ :=
      (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans h2
    refine hdown _ hbs ?_ (hshift _ ((le_div_iff₀ (by linarith)).2 h4))
    have := Real.one_le_exp (by linarith : 0 ≤ x / 2)
    exact (le_mul_of_one_le_left (by linarith) this).trans h4

end Potts

end LGT
