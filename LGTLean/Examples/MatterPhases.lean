/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLaw
import LGTLean.Examples.MatterBadCells

/-!
# Three phases that do not coexist, for links with matter variables

The closed histories of `LGTLean/Examples/MatterBadCells.lean` for a finite group `G` with
`q = t ^ 1024` elements, abelian or not. For one slab let `α` and `γ` be the couplings of the links
and vertices, `β` that of the flat plaquettes and `η` that of the aligned links.

* `LGT.MatterCells.sum_badEverywhere_le_pow`: the next bound for closed histories of any length and
  for any set of kinds of good cells with an energy inequality.
* `LGT.MatterCells.total_true_le_pow`: **bad cells everywhere have at most the part `(18/t) ^ L³` of
  the total weight**, if `α, γ ∈ [8 log q, M]`, `β ≥ 4 log q`, `η ≥ 0`, `51 M ≤ t ^ 8`,
  `L ≥ 3120` and `r ≥ M`. No upper bound of `β` and `η` is needed.
* `LGT.MatterCells.isBad_or`: between a good cell of one kind and a cell that is not of this kind
  there is a bad cell.
* `LGT.MatterCells.aligned_density_le`, `LGT.MatterCells.flat_density_le`: **the density of the
  aligned links, and that of the flat plaquettes, is nearly zero or nearly one**, uniformly in the
  size of the torus, the number of the steps, and the couplings.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ m r : ℕ} [NeZero ℓ] [NeZero m]
  [NeZero r]

theorem circleWeight_eq_law (x y b n : ℝ) (g : Hist G ℓ r) :
    circleWeight x y b n g = CircleLaw.law (rate x y) (weight (b ^ 2) (n ^ 4)) g := rfl

/-! ### The numbers -/

theorem one_add_pow_le {z c : ℝ} (hz : 0 ≤ z) (m : ℕ) (h : z * m ≤ c) :
    (1 + z) ^ m ≤ Real.exp c := by
  calc _ ≤ Real.exp z ^ m := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp z]) _
    _ = Real.exp (z * m) := by rw [← Real.exp_natCast_mul, mul_comm]
    _ ≤ _ := Real.exp_le_exp.2 h

private theorem step_errors_le {M s : ℝ} {L T r : ℕ} (hM0 : 0 ≤ M) (hs0 : 0 < s)
    (hr0 : (0 : ℝ) < r) (hM : 51 * M ≤ s) :
    ((1 + 12 * M / (r * s)) ^ (T * r)) ^ (3 * L ^ 2) *
        ((((1 + 5 * M / (r * s)) ^ 3) ^ L ^ 2) ^ (T * r)) ≤
      Real.exp 1 ^ (L ^ 2 * T) := by
  have hζ0 : 0 ≤ 12 * M / (r * s) := by positivity
  have hξ0 : 0 ≤ 5 * M / (r * s) := by positivity
  have h1 : ((1 + 12 * M / (r * s)) ^ (T * r)) ^ (3 * L ^ 2) ≤
      Real.exp (36 * M / s * (L ^ 2 * T)) := by
    rw [← pow_mul]
    refine one_add_pow_le hζ0 _ (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have h2 : ((((1 + 5 * M / (r * s)) ^ 3) ^ L ^ 2) ^ (T * r)) ≤
      Real.exp (15 * M / s * (L ^ 2 * T)) := by
    rw [← pow_mul, ← pow_mul]
    refine one_add_pow_le hξ0 _ (le_of_eq ?_)
    push_cast
    field_simp
    ring
  calc _ ≤ Real.exp (36 * M / s * (L ^ 2 * T)) * Real.exp (15 * M / s * (L ^ 2 * T)) := by gcongr
    _ = Real.exp (51 * M / s * (L ^ 2 * T)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (1 * (L ^ 2 * T)) := by
        refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact (div_le_one hs0).2 hM
    _ = _ := by rw [← Real.exp_natCast_mul]; push_cast; rw [mul_one, one_mul]

private theorem initial_factor_le {t q : ℝ} {L T : ℕ} (ht : 1 ≤ t) (hq : t ^ 1024 = q)
    (hT : 3120 ≤ T) : (q * (t ^ 8) ^ 2 * 2) ^ (3 * L ^ 2) ≤ (2 * t) ^ (L ^ 2 * T) := by
  have h3 : 3120 * L ^ 2 ≤ L ^ 2 * T := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hT
  have h4 : 3 * L ^ 2 ≤ L ^ 2 * T := (Nat.mul_le_mul_right _ (by norm_num)).trans h3
  calc _ = 2 ^ (3 * L ^ 2) * t ^ (3120 * L ^ 2) := by
        rw [← hq, ← pow_mul, ← pow_add, mul_pow, ← pow_mul, mul_comm]
        congr 2
        ring
    _ ≤ 2 ^ (L ^ 2 * T) * t ^ (L ^ 2 * T) := by gcongr; exact one_le_two
    _ = _ := (mul_pow _ _ _).symm

private theorem bad_cells_sum_le {t q κ : ℝ} {r : ℕ} (ht : 1 ≤ t) (hq : t ^ 1024 = q)
    (hr0 : (0 : ℝ) < r) (hexp : Real.exp (4 * Real.log q / r) ≤ κ) :
    (t ^ 8)⁻¹ + (Real.exp (Real.log q / r) ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * ((t ^ 8) ^ 32)⁻¹ ≤
      (3 / t ^ 2) ^ 4 := by
  set s := t ^ 8 with hs
  have hs1 : 1 ≤ s := one_le_pow₀ ht
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsq : s ^ 128 = q := by rw [hs, ← pow_mul, hq]
  have hq1 : 1 ≤ q := by rw [← hsq]; exact one_le_pow₀ hs1
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hsq' : s ≤ q := by rw [← hsq]; exact le_self_pow₀ hs1 (by norm_num)
  have i1 : (Real.exp (Real.log q / r) ^ r)⁻¹ ≤ s⁻¹ := by
    refine inv_anti₀ hs0 ?_
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hr0.ne', Real.exp_log hq0]
    exact hsq'
  have i2 : (κ ^ r)⁻¹ ≤ s⁻¹ := by
    refine inv_anti₀ hs0 (hsq'.trans ?_)
    calc q = Real.exp (Real.log q) := (Real.exp_log hq0).symm
      _ ≤ Real.exp (4 * Real.log q / r) ^ r := by
          rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hr0.ne']
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexp _
  have i3 : (s ^ 32)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (le_self_pow₀ hs1 (by norm_num))
  have i4 : (3 / t ^ 2) ^ 4 = 81 * s⁻¹ := by
    rw [hs]
    field_simp
    norm_num
  rw [i4]
  have : 0 < s⁻¹ := by positivity
  linarith

open scoped Classical in
/-- **Closed histories without good cells are improbable** for a group of large order, for any even
number `2 m ≥ 3120` of slabs and any set `K` of kinds of good cells for which the energy inequality
`hK` holds, `w = exp(log q / r)`. -/
theorem sum_badEverywhere_le_pow {K : ZMod (2 * ℓ) × ZMod (2 * ℓ) → Finset (Var (2 * ℓ)) → Prop}
    {t α β γ η M : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hα : 8 * Real.log (Fintype.card G) ≤ α) (hαM : α ≤ M)
    (hγ : 8 * Real.log (Fintype.card G) ≤ γ) (hγM : γ ≤ M)
    (hβ : 4 * Real.log (Fintype.card G) ≤ β) (hη : 0 ≤ η) (hM : 51 * M ≤ t ^ 8)
    (hm : 3120 ≤ 2 * m) (hr : M ≤ r)
    (hK : ∀ A B Λ w : ℝ, 1 + α / r ≤ A → 1 ≤ B → Real.exp (β / (2 * r)) ^ 2 * B ≤ Λ →
      A ^ 2 * B ≤ Λ → Real.exp (β / (2 * r)) ^ 2 * (Real.exp (η / (4 * r)) ^ 4) ^ 2 ≤ Λ →
      w = Real.exp (Real.log (Fintype.card G) / r) → w ^ 4 ≤ Real.exp (β / (2 * r)) ^ 2 →
      w ^ 4 ≤ B → ∀ (S : Finset (Var (2 * ℓ))) (U : Var (2 * ℓ) → G),
        (∀ c, Sat c U → bd c ⊆ S) →
          weight (Real.exp (β / (2 * r)) ^ 2) (Real.exp (η / (4 * r)) ^ 4) U *
              ∏ e, (if e ∈ S then 1 else rate A B e) ≤
            Λ ^ Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) *
              w⁻¹ ^ #(LinkHistory.costlyCells bd Sat var con K S U)) :
    ∑ g : LongHist G ℓ m r, (if ∀ p n, ∀ O, K p O → O ⊆ var p →
        ¬ LinkHistory.IsGoodCell bd Sat var con (slab g n) p O 0 r then
          circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
            (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g else 0) ≤
      (∑ g : LongHist G ℓ m r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) *
          (18 / t) ^ ((2 * ℓ) ^ 2 * (2 * m)) := by
  have ht0 : 0 < t := one_pos.trans_le ht
  set q : ℝ := (Fintype.card G : ℝ) with hqd
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  set s := t ^ 8 with hs
  have hs1 : 1 ≤ s := one_le_pow₀ ht
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hsq : s ^ 128 = q := by rw [hs, ← pow_mul, hq]
  have hq1 : 1 ≤ q := by rw [← hsq]; exact one_le_pow₀ hs1
  have hq0 : 0 < q := one_pos.trans_le hq1
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hsq' : s ≤ q := by rw [← hsq]; exact le_self_pow₀ hs1 (by norm_num)
  have hs96 : s ^ 96 ≤ q := by rw [← hsq]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have hs97 : s ^ 96 * s ≤ q := by
    rw [← pow_succ, ← hsq]
    exact pow_le_pow_right₀ hs1 (by norm_num)
  set lq := Real.log q with hlq
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hM0 : 0 ≤ M := hα0.trans hαM
  set x := α / (r * q) with hx
  set y := γ / (r * q) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hqx : q * x = α / r := by rw [hx]; field_simp
  have hqy : q * y = γ / r := by rw [hy]; field_simp
  set b := Real.exp (β / (2 * r)) with hb
  set n := Real.exp (η / (4 * r)) with hn
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hb1 : 1 ≤ b := Real.one_le_exp (by positivity)
  have hn1 : 1 ≤ n := Real.one_le_exp (by positivity)
  have hb2 : b ^ 2 = Real.exp (β / r) := by
    rw [hb, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  -- the small errors
  set ξ := 5 * M / (r * s) with hξ
  have hξ0 : 0 ≤ ξ := by positivity
  have herr : ∀ c, 0 ≤ c → c ≤ M → 5 * (c / (r * q)) * s ^ 96 ≤ ξ := fun c hc0 hc ↦ by
    rw [hξ, le_div_iff₀ (by positivity)]
    have h1 : 5 * (c / (r * q)) * s ^ 96 * (r * s) = 5 * c * (s ^ 96 * s / q) := by field_simp
    rw [h1]
    have h2 : s ^ 96 * s / q ≤ 1 := (div_le_one hq0).2 hs97
    have h3 : 0 ≤ s ^ 96 * s / q := by positivity
    nlinarith
  set A := 1 + x * (q + 5 * s ^ 96) with hA
  set B := 1 + y * (q + 5 * s ^ 96) with hB
  have hA' : A ≤ (1 + q * x) * (1 + ξ) := by
    have h1 := herr α hα0 hαM
    have h2 : 0 ≤ q * x * ξ := by positivity
    rw [hA]
    linarith
  have hB' : B ≤ (1 + q * y) * (1 + ξ) := by
    have h1 := herr γ hγ0 hγM
    have h2 : 0 ≤ q * y * ξ := by positivity
    rw [hB]
    linarith
  have hAq : 1 + q * x ≤ A := by
    have h2 : 0 ≤ 5 * x * s ^ 96 := by positivity
    rw [hA]
    linarith
  have hBq : 1 + q * y ≤ B := by
    have h2 : 0 ≤ 5 * y * s ^ 96 := by positivity
    rw [hB]
    linarith
  have hA0 : 0 < A := by have : 0 ≤ q * x := by positivity
                         linarith
  have hB0 : 0 < B := by have : 0 ≤ q * y := by positivity
                         linarith
  -- the weights of the phases
  set Λ₀ := max (max (b ^ 2 * (1 + q * y)) ((1 + q * x) ^ 2 * (1 + q * y))) (b ^ 2 * (n ^ 4) ^ 2)
    with hΛ₀
  have e1 : b ^ 2 * (1 + q * y) ≤ Λ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have e2 : (1 + q * x) ^ 2 * (1 + q * y) ≤ Λ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have e3 : b ^ 2 * (n ^ 4) ^ 2 ≤ Λ₀ := le_max_right _ _
  have hΛ₀0 : 0 < Λ₀ := lt_of_lt_of_le (by positivity) e3
  set Λ := Λ₀ * (1 + ξ) ^ 3 with hΛ
  have hξ1 : 1 ≤ 1 + ξ := by linarith
  have f1 : b ^ 2 * B ≤ Λ := by
    calc _ ≤ b ^ 2 * ((1 + q * y) * (1 + ξ)) := by gcongr
      _ = b ^ 2 * (1 + q * y) * (1 + ξ) := by ring
      _ ≤ Λ₀ * (1 + ξ) ^ 3 := mul_le_mul e1 (le_self_pow₀ hξ1 (by norm_num)) (by positivity)
          hΛ₀0.le
  have f2 : A ^ 2 * B ≤ Λ := by
    calc _ ≤ ((1 + q * x) * (1 + ξ)) ^ 2 * ((1 + q * y) * (1 + ξ)) := by gcongr
      _ = (1 + q * x) ^ 2 * (1 + q * y) * (1 + ξ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (by positivity)
  have f3 : b ^ 2 * (n ^ 4) ^ 2 ≤ Λ := e3.trans (le_mul_of_one_le_right hΛ₀0.le (one_le_pow₀ hξ1))
  -- the weight of a costly cell and of a variable without a cut
  set w := Real.exp (lq / r) with hw
  have hw1 : 1 ≤ w := Real.one_le_exp (by positivity)
  have hw4 : w ^ 4 = Real.exp (4 * lq / r) := by
    rw [hw, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hwb : w ^ 4 ≤ b ^ 2 := by
    rw [hw4, hb2]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hβ hr0.le)
  set κ := 1 + 8 * lq / r with hκ
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_right (by positivity)
  have hexp : Real.exp (4 * lq / r) ≤ κ := by
    have h1 := exp_half_le (y := 8 * lq / r) (by positivity) (by
      rw [div_le_one hr0]
      exact (hα.trans hαM).trans hr)
    rwa [show 8 * lq / r / 2 = 4 * lq / r by ring] at h1
  have hκA : κ ≤ A := le_trans (by
    rw [hqx]
    exact (add_le_add_iff_left 1).2 (div_le_div_of_nonneg_right hα hr0.le)) hAq
  have hκB : κ ≤ B := le_trans (by
    rw [hqy]
    exact (add_le_add_iff_left 1).2 (div_le_div_of_nonneg_right hγ hr0.le)) hBq
  have hwB : w ^ 4 ≤ B := by rw [hw4]; exact hexp.trans hκB
  -- the marked cuts
  set ζ := 12 * M / (r * s) with hζ
  have hζ0 : 0 ≤ ζ := by positivity
  have hrate : ∀ c, 0 ≤ c → c ≤ M → 2 * (c / (r * q) * (q + 5 * s ^ 96)) * s⁻¹ ≤ ζ :=
    fun c hc0 hc ↦ by
      have h1 : c / (r * q) * (q + 5 * s ^ 96) ≤ 6 * c / r := by
        calc _ ≤ c / (r * q) * (q + 5 * q) := by gcongr
          _ = _ := by field_simp; ring
      calc _ ≤ 2 * (6 * c / r) * s⁻¹ := by gcongr
        _ = 12 * c / (r * s) := by field_simp; ring
        _ ≤ _ := by rw [hζ]; gcongr
  have hΛp : 0 ≤ Λ := le_trans (by positivity) f3
  have key := sum_badEverywhere_le (G := G) (ℓ := ℓ) (m := m) (r := r) (K := K) (μ := 1 + ζ)
    hx0 hy0 hs1 hw1 hA hB hΛp
    (hK A B Λ w (by rw [← hqx]; exact hAq) (by have : 0 ≤ q * y := by positivity
                                               linarith) f1 f2 f3 hw hwb hwB) (by linarith) (by
      have := hrate α hα0 hαM
      rw [hA, add_sub_cancel_left]
      linarith) (by
      have := hrate γ hγ0 hγM
      rw [hB, add_sub_cancel_left]
      linarith) hκ1 hκA hκB
  refine key.trans ?_
  -- the total weight from below
  set Z := ∑ g : LongHist G ℓ m r, circleWeight x y b n g with hZ
  set L := 2 * ℓ with hL
  set T := 2 * m with hT
  have hlow : (Λ₀ ^ L ^ 2) ^ (T * r) ≤ Z := by
    rcases max_choice (max (b ^ 2 * (1 + q * y)) ((1 + q * x) ^ 2 * (1 + q * y)))
      (b ^ 2 * (n ^ 4) ^ 2) with h | h
    · rcases max_choice (b ^ 2 * (1 + q * y)) ((1 + q * x) ^ 2 * (1 + q * y)) with h' | h'
      · rw [hΛ₀, h, h']
        exact le_total_order hx0 hy0 hb1 hn1
      · rw [hΛ₀, h, h']
        exact le_total_confinement hx0 hy0 hb1 hn1
    · rw [hΛ₀, h]
      exact le_total_higgs hx0 hy0 hb1 hn1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hZ0 : 0 ≤ Z := le_trans (by positivity) hlow
  -- the errors of the steps, values at the beginning, and bad cells
  have g1 : ((1 + ζ) ^ (T * r)) ^ (3 * L ^ 2) * ((((1 + ξ) ^ 3) ^ L ^ 2) ^ (T * r)) ≤
      Real.exp 1 ^ (L ^ 2 * T) := step_errors_le hM0 hs0 hr0 hM
  have g2 : (q * s ^ 2 * 2) ^ (3 * L ^ 2) ≤ (2 * t) ^ (L ^ 2 * T) := initial_factor_le ht hq hm
  have g3 : s⁻¹ + (w ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * (s ^ 32)⁻¹ ≤ (3 / t ^ 2) ^ 4 :=
    bad_cells_sum_le ht hq hr0 hexp
  have h4 : 4 * (#(evenCells ℓ) * T) = (L ^ 2 * T) := by
    rw [← mul_assoc, four_mul_card_evenCells]
  have hbr : 0 ≤ s⁻¹ + (w ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * (s ^ 32)⁻¹ := by
    have : 0 < w := one_pos.trans_le hw1
    have : 0 < κ := one_pos.trans_le hκ1
    positivity
  calc _ = (Λ₀ ^ L ^ 2) ^ (T * r) * ((q * s ^ 2 * 2) ^ (3 * L ^ 2) *
        (((1 + ζ) ^ (T * r)) ^ (3 * L ^ 2) * ((((1 + ξ) ^ 3) ^ L ^ 2) ^ (T * r))) *
          (s⁻¹ + (w ^ r)⁻¹ + 8 * (κ ^ r)⁻¹ + 8 * (s ^ 32)⁻¹) ^ (#(evenCells ℓ) * T)) := by
        rw [hΛ, ← mul_assoc (q * s ^ 2), mul_pow (q * s ^ 2 * 2), mul_pow Λ₀, mul_pow (Λ₀ ^ L ^ 2)]
        ring
    _ ≤ Z * ((2 * t) ^ (L ^ 2 * T) * Real.exp 1 ^ (L ^ 2 * T) *
          ((3 / t ^ 2) ^ 4) ^ (#(evenCells ℓ) * T)) := by gcongr
    _ = Z * (2 * t * Real.exp 1 * (3 / t ^ 2)) ^ (L ^ 2 * T) := by
        rw [← pow_mul, h4, ← mul_pow, ← mul_pow]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hZ0
        have h5 : 2 * t * Real.exp 1 * (3 / t ^ 2) = 6 * Real.exp 1 / t := by
          field_simp
          ring
        rw [h5]
        gcongr
        linarith [Real.exp_one_lt_three]

/-- **Bad cells everywhere are improbable** for a group of large order. -/
theorem total_true_le_pow {t α β γ η M : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hα : 8 * Real.log (Fintype.card G) ≤ α) (hαM : α ≤ M)
    (hγ : 8 * Real.log (Fintype.card G) ≤ γ) (hγM : γ ≤ M)
    (hβ : 4 * Real.log (Fintype.card G) ≤ β) (hη : 0 ≤ η) (hM : 51 * M ≤ t ^ 8)
    (hℓ : 3120 ≤ 2 * ℓ) (hr : M ≤ r) :
    total r (cellFactor (G := G) r (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r)))) (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ true) ≤
      total r (cellFactor (G := G) r (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r)))) (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) *
          (18 / t) ^ Fintype.card (Fin 3 → ZMod (2 * ℓ)) := by
  classical
  have h0 : ∀ c, 8 * Real.log (Fintype.card G) ≤ c → 0 ≤ c / (r * Fintype.card G) := fun c hc ↦ by
    have h1 : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
    have h2 : 0 ≤ c := le_trans (by positivity) hc
    positivity
  have h1 := sum_badEverywhere_le_pow (ℓ := ℓ) (m := ℓ) (r := r) (K := Kind) ht hq hα hαM hγ hγM hβ
    hη hM hℓ hr fun A B Λ w hA hB f1 f2 f3 hw hwb hwB S U hS ↦ by
      have h2 : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
      have h3 : 0 ≤ α / r := div_nonneg (le_trans (by positivity) hα) (Nat.cast_nonneg _)
      have h4 : 0 ≤ β := le_trans (by positivity) hβ
      exact weight_mul_le (one_le_pow₀ (Real.one_le_exp (by positivity)))
        (one_le_pow₀ (Real.one_le_exp (by positivity))) (by linarith) hB f1 f2 f3
          (by rw [hw]; exact Real.one_le_exp (by positivity)) hwb hwB S U hS
  rw [total_false (h0 α hα) (h0 γ hγ), total_eq (h0 α hα) (h0 γ hγ)]
  have hcard : Fintype.card (Fin 3 → ZMod (2 * ℓ)) = (2 * ℓ) ^ 2 * (2 * ℓ) := by
    simp [ZMod.card, pow_succ]
  rw [hcard]
  refine le_trans (sum_le_sum fun g _ ↦ ?_) h1
  split_ifs with h h'
  · exact le_rfl
  · exact (h' fun p n O hO _ ↦ h ![p.1, p.2, n] rfl O hO).elim
  · exact circleWeight_nonneg (h0 α hα) (h0 γ hγ) _ _ g
  · exact le_rfl

/-! ### The three phases -/

/-- The phases. -/
inductive Phase
  | order
  | confinement
  | higgs

/-- The variables that do not change in a phase. -/
def fixedVars {L : ℕ} (p : ZMod L × ZMod L) : Phase → Finset (Var L)
  | .order => links p
  | .confinement => ∅
  | .higgs => var p

theorem kind_fixedVars {L : ℕ} (p : ZMod L × ZMod L) (τ : Phase) : Kind p (fixedVars p τ) := by
  cases τ
  exacts [.inr (.inl rfl), .inl rfl, .inr (.inr rfl)]

/-- The cell is good and in the phase `τ`. -/
def InPhase (τ : Phase) (g : Hist G ℓ r) (c : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  LinkHistory.IsGoodCell bd Sat var con (slab g (c 2)) (c 0, c 1) (fixedVars (c 0, c 1) τ) 0 r

/-- The cell is bad. -/
def IsBadBox (g : Hist G ℓ r) (c : Fin 3 → ZMod (2 * ℓ)) : Prop :=
  IsBad r (c 0, c 1) (slab g (c 2))

theorem exists_inPhase {g : Hist G ℓ r} {c : Fin 3 → ZMod (2 * ℓ)} (h : ¬ IsBadBox g c) :
    ∃ τ, InPhase τ g c := by
  unfold IsBadBox IsBad at h
  push Not at h
  obtain ⟨O, hO, h1⟩ := h
  rcases hO with rfl | rfl | rfl
  exacts [⟨.confinement, h1⟩, ⟨.order, h1⟩, ⟨.higgs, h1⟩]

theorem slab_succ (g : Hist G ℓ r) (n : ZMod (2 * ℓ)) : slab g (n + 1) 0 = slab g n r := by
  funext e
  simp only [slab, map_add, slabStart_one, Nat.cast_zero, add_zero]

theorem flat_iff_phase {τ : Phase} {g : Hist G ℓ r} {c : Fin 3 → ZMod (2 * ℓ)}
    (h : InPhase τ g c) {j : ℕ} (hj : j ≤ r) :
    Flat (c 0, c 1) (fun e ↦ slab g (c 2) j (.inl e)) ↔ τ ≠ .confinement := by
  have h1 := (h.1 j (Nat.zero_le j) hj).2 (.inl (c 0, c 1)) (mem_insert_self _ _)
  refine h1.trans ?_
  change links (c 0, c 1) ⊆ _ ↔ _
  cases τ
  · simp [fixedVars]
  · simp only [fixedVars, subset_empty, ne_eq, not_true_eq_false, iff_false]
    exact ne_empty_of_mem (inl_mem_links.2 (by simp [plaquetteLinks]) :
      (.inl ((c 0, c 1), false) : Var (2 * ℓ)) ∈ _)
  · simp [fixedVars, var]

theorem aligned_iff_phase {τ : Phase} {g : Hist G ℓ r} {c : Fin 3 → ZMod (2 * ℓ)}
    (h : InPhase τ g c) {j : ℕ} (hj : j ≤ r) {e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool}
    (he : e ∈ plaquetteLinks (c 0, c 1)) : Aligned e (slab g (c 2) j) ↔ τ = .higgs := by
  have h2 : (.inr e : Con (2 * ℓ)) ∈ con (c 0, c 1) := by simp [con, he]
  have h1 := (h.1 j (Nat.zero_le j) hj).2 _ h2
  refine h1.trans ?_
  have h3 : (.inr e.1 : Var (2 * ℓ)) ∈ bd (.inr e) := by simp [bd]
  cases τ
  · refine iff_of_false (fun h ↦ inr_notMem_links (h h3)) (by simp)
  · refine iff_of_false (fun h ↦ notMem_empty _ (h h3)) (by simp)
  · exact iff_of_true (bd_subset_var _ _ h2) rfl

/-- A variable of the cell changes in the slab exactly if it is not fixed. -/
theorem eq_iff_phase {τ : Phase} {g : Hist G ℓ r} {c : Fin 3 → ZMod (2 * ℓ)}
    (h : InPhase τ g c) {e : Var (2 * ℓ)} (he : e ∈ var (c 0, c 1)) :
    slab g (c 2) r e = slab g (c 2) 0 e ↔ e ∈ fixedVars (c 0, c 1) τ :=
  ⟨fun h1 ↦ by_contra fun h2 ↦ h.2 e he h2 h1, fun h1 ↦ (h.1 r (Nat.zero_le r) le_rfl).1 e h1⟩

/-- **Neighbours are in the same phase**, if both are good. -/
theorem phase_eq {τ τ' : Phase} {g : Hist G ℓ r} {c : Fin 3 → ZMod (2 * ℓ)} {k : Fin 3}
    (h : InPhase τ g c) (h' : InPhase τ' g (c + Pi.single k 1)) : τ = τ' := by
  -- a common link with its first vertex
  have space : ∀ {c c' : Fin 3 → ZMod (2 * ℓ)}, InPhase τ g c → InPhase τ' g c' → c 2 = c' 2 →
      ∀ e, e ∈ plaquetteLinks (c 0, c 1) → e ∈ plaquetteLinks (c' 0, c' 1) → τ = τ' :=
    fun {c c'} h h' h2 e he he' ↦ by
      have k1 := eq_iff_phase h (inl_mem_var.2 he)
      have k2 := eq_iff_phase h' (inl_mem_var.2 he')
      have k3 := eq_iff_phase h (inr_mem_var.2 (ends_mem_corners he).1)
      have k4 := eq_iff_phase h' (inr_mem_var.2 (ends_mem_corners he').1)
      rw [← h2] at k2 k4
      have k5 := k1.symm.trans k2
      have k6 := k3.symm.trans k4
      have v1 := (ends_mem_corners he).1
      have v2 := (ends_mem_corners he').1
      cases τ <;> cases τ' <;> first
        | rfl
        | simp [fixedVars, inl_mem_links, inl_mem_var, inr_mem_var, inr_notMem_links, he, he',
            v1, v2] at k5 k6
  fin_cases k
  · refine space h h' (by simp) ((c 0 + 1, c 1), true) (by simp [mem_sideSet])
      (by simp [mem_sideSet])
  · refine space h h' (by simp) ((c 0, c 1 + 1), false) (by simp [mem_sideSet])
      (by simp [mem_sideSet])
  · -- a common time
    set c' : Fin 3 → ZMod (2 * ℓ) := c + Pi.single 2 1 with hc'
    have h' : InPhase τ' g c' := h'
    have e0 : c' 0 = c 0 := by simp [hc']
    have e1 : c' 1 = c 1 := by simp [hc']
    have e2 : c' 2 = c 2 + 1 := by simp [hc']
    have k1 := flat_iff_phase h (le_refl r)
    have k2 := flat_iff_phase h' (Nat.zero_le r)
    have he : ((c 0, c 1), false) ∈ plaquetteLinks (c 0, c 1) := by simp [mem_sideSet]
    have k3 := aligned_iff_phase h (le_refl r) he
    have k4 := aligned_iff_phase h' (Nat.zero_le r) (e := ((c 0, c 1), false))
      (by rw [e0, e1]; exact he)
    rw [e0, e1, e2, slab_succ] at k2
    rw [e2, slab_succ] at k4
    have k5 := k1.symm.trans k2
    have k6 := k3.symm.trans k4
    cases τ <;> cases τ' <;> simp at k5 k6 ⊢

/-- **Between a cell in a phase and one that is not there is a bad cell.** -/
theorem isBad_or (τ : Phase) (g : Hist G ℓ r) (c : Fin 3 → ZMod (2 * ℓ)) (k : Fin 3)
    (h : ¬ (InPhase τ g c ↔ InPhase τ g (c + Pi.single k 1))) :
    IsBadBox g c ∨ IsBadBox g (c + Pi.single k 1) := by
  by_contra! hb
  obtain ⟨σ, h1⟩ := exists_inPhase hb.1
  obtain ⟨σ', h2⟩ := exists_inPhase hb.2
  obtain rfl := phase_eq h1 h2
  refine h ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
  · obtain rfl := phase_eq h3 h2
    exact h2
  · obtain rfl := phase_eq h1 h3
    exact h1

/-! ### Two cells -/

/-- **Two cells that show different phases are improbable**, at the beginnings of any two slabs. The
event `Q` implies that a cell `c` that is not bad is in the phase `τ`, or not in it, as said by
`P`, and `Q'` the opposite for `c'`. -/
theorem separated_le {x y b n u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1) (hz : 0 < ∑ g : Hist G ℓ r, circleWeight x y b n g)
    (h : ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)),
      total r (cellFactor (G := G) r x y b n) (fun c ↦ decide (c ∈ A)) ≤
        (∑ g : Hist G ℓ r, circleWeight x y b n g) * (u ^ 4) ^ #A)
    (τ : Phase) (c c' : Fin 3 → ZMod (2 * ℓ)) (T : Set (Hist G ℓ r))
    (hT : ∀ g ∈ T, ¬ IsBadBox g c → ¬ IsBadBox g c' → ¬ (InPhase τ g c ↔ InPhase τ g c')) :
    eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x y b n) T ≤
      (768 * Real.exp 1 + 2) * u * ∑ g : Hist G ℓ r, circleWeight x y b n g := by
  classical
  set z := ∑ g : Hist G ℓ r, circleWeight x y b n g with hzd
  set ρ : Hist G ℓ r → ℝ := fun g ↦ z⁻¹ * circleWeight x y b n g with hρd
  have hρ : ∀ g, 0 ≤ ρ g := fun g ↦
    mul_nonneg (inv_nonneg.2 hz.le) (circleWeight_nonneg hx hy b n g)
  have hscale : ∀ S : Set (Hist G ℓ r),
      eventWeight ρ S = z⁻¹ * eventWeight (circleWeight x y b n) S := fun S ↦ by
      rw [eventWeight, eventWeight, mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      by_cases hg : g ∈ S <;> simp [hg, hρd]
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  have hbad : ∀ T : Finset (Fin 3 → ZMod (2 * ℓ)),
      eventWeight ρ {g | ∀ b ∈ T, IsBadBox g b} ≤ u ^ (4 * #T) := fun T ↦ by
    rw [hscale, inv_mul_le_iff₀ hz, pow_mul]
    refine le_trans (le_of_eq ?_) (h T)
    rw [total_eq hx hy, eventWeight_eq_sum_filter, sum_filter]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    rfl
  have hone : ∀ b, eventWeight ρ {g | IsBadBox g b} ≤ u := fun b ↦ by
    have h1 := hbad {b}
    simp only [mem_singleton, forall_eq, card_singleton, mul_one] at h1
    exact h1.trans (pow_le_of_le_one hu0 hu1 (by norm_num))
  have h3 := BadCells.separated_le hρ hbad (isBad_or (G := G) (ℓ := ℓ) (r := r) τ) (by norm_num)
    hu0 hu c c'
  have h4 : eventWeight ρ T ≤ (768 * Real.exp 1 + 2) * u := by
    calc _ ≤ eventWeight ρ ({g | IsBadBox g c} ∪ ({g | IsBadBox g c'} ∪
          {g | ¬ (InPhase τ g c ↔ InPhase τ g c')})) := by
          refine eventWeight_mono hρ fun g hg ↦ ?_
          by_contra h5
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h5
          exact hT g hg h5.1 h5.2.1 h5.2.2
      _ ≤ _ := (eventWeight_union_le hρ _ _).trans
          (add_le_add_right (eventWeight_union_le hρ _ _) _)
      _ ≤ u + (u + (3 : ℕ) * (256 * Real.exp 1 * u)) :=
          add_le_add (hone c) (add_le_add (hone c') h3)
      _ = _ := by push_cast; ring
  rw [hscale, inv_mul_le_iff₀ hz] at h4
  exact h4.trans_eq (mul_comm _ _)

theorem slab_zero (g : Hist G ℓ r) (n : ZMod (2 * ℓ)) :
    slab g n 0 = CircleLaw.conf g (slabStart ℓ r n) := by
  funext e
  simp [slab, CircleLaw.conf]

omit [NeZero ℓ] in
theorem mem_sideSet_self (e : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool) : e ∈ plaquetteLinks e.1 := by
  obtain ⟨p, _ | _⟩ := e <;> simp [mem_sideSet]

/-- The hypotheses on the couplings of a slab. See `LGT.MatterCells.total_true_le_pow`. -/
structure IsLargeSlab (q : ℕ) (ℓ r : ℕ) (t u α β γ η M : ℝ) : Prop where
  one_le : 1 ≤ t
  card : t ^ 1024 = q
  links : 8 * Real.log q ≤ α
  links_le : α ≤ M
  vertices : 8 * Real.log q ≤ γ
  vertices_le : γ ≤ M
  plaquettes : 4 * Real.log q ≤ β
  aligned : 0 ≤ η
  large : 51 * M ≤ t ^ 8
  size : 3120 ≤ 2 * ℓ
  steps : M ≤ r
  small_nonneg : 0 ≤ u
  small : 32 * Real.exp 1 * u ≤ 1
  power : 18 / t ≤ u ^ 4

/-- The plaquette is flat in the configuration of the links and vertices. -/
def FlatAt {L : ℕ} (p : ZMod L × ZMod L) (U : Var L → G) : Prop := Flat p fun e ↦ U (.inl e)

section Large

variable {t u α β γ η M : ℝ} (H : IsLargeSlab (Fintype.card G) ℓ r t u α β γ η M)
include H

/-- The law of the histories for the couplings of a slab. -/
theorem slab_couplings : 0 ≤ α / (r * Fintype.card G) ∧ 0 ≤ γ / (r * Fintype.card G) ∧
    0 < ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
      (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g ∧
    ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)),
      total r (cellFactor (G := G) r (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r)))) (fun c ↦ decide (c ∈ A)) ≤
        (∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
          (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) * (u ^ 4) ^ #A := by
  have ht0 : 0 < t := one_pos.trans_le H.one_le
  have hq1 : (1 : ℝ) ≤ Fintype.card G := by rw [← H.card]; exact one_le_pow₀ H.one_le
  have hlq := Real.log_nonneg hq1
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hα0 : 0 ≤ α := le_trans (by positivity) H.links
  have hγ0 : 0 ≤ γ := le_trans (by positivity) H.vertices
  have hβ0 : 0 ≤ β := le_trans (by positivity) H.plaquettes
  have hη0 := H.aligned
  have hx0 : 0 ≤ α / (r * Fintype.card G) := by positivity
  have hy0 : 0 ≤ γ / (r * Fintype.card G) := by positivity
  have hz : 0 < ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G))
      (γ / (r * Fintype.card G)) (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g :=
    lt_of_lt_of_le (by positivity) (le_total_higgs hx0 hy0 (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity)))
  refine ⟨hx0, hy0, hz, fun A ↦ ?_⟩
  have h1 := total_true_le_pow (G := G) (ℓ := ℓ) (r := r) H.one_le H.card H.links H.links_le
    H.vertices H.vertices_le H.plaquettes H.aligned H.large H.size H.steps
  have h3 := total_le_pow_mul (isReflective r _ _ (Real.exp_pos _).le (Real.exp_pos _).le)
    (by positivity) h1 A
  rw [total_false hx0 hy0] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) H.power _) hz.le)

/-- **The density of the aligned links is nearly zero or nearly one.** -/
theorem aligned_density_le :
    ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g *
      (CircleLaw.density Aligned g * (1 - CircleLaw.density Aligned g)) ≤
      2 * ((768 * Real.exp 1 + 2) * u * ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G))
        (γ / (r * Fintype.card G)) (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) := by
  obtain ⟨hx, hy, hz, h⟩ := slab_couplings H
  have hW : ∀ U : Var (2 * ℓ) → G, 0 < weight (Real.exp (β / (2 * r)) ^ 2)
      (Real.exp (η / (4 * r)) ^ 4) U := fun U ↦ mul_pos
    (prod_pos fun p _ ↦ by split_ifs <;> positivity) (prod_pos fun e _ ↦ by
      split_ifs <;> positivity)
  refine CircleLaw.sum_density_le (ℓ := ℓ) (r := r) Aligned
    (CircleLaw.event_not_le_two (rate_nonneg hx hy) hW Aligned fun e e' n n' ↦ ?_)
  refine separated_le hx hy H.small_nonneg H.small hz h .higgs ![e.1.1, e.1.2, n]
    ![e'.1.1, e'.1.2, n'] _ fun g hg h1 h2 h3 ↦ ?_
  obtain ⟨τ, h4⟩ := exists_inPhase h1
  obtain ⟨τ', h5⟩ := exists_inPhase h2
  have k1 := aligned_iff_phase h4 (Nat.zero_le r) (mem_sideSet_self e)
  have k2 := aligned_iff_phase h5 (Nat.zero_le r) (mem_sideSet_self e')
  change Aligned e (slab g n 0) ↔ _ at k1
  change Aligned e' (slab g n' 0) ↔ _ at k2
  rw [slab_zero] at k1 k2
  have k3 := k1.1 hg.1
  subst k3
  have k4 := (aligned_iff_phase (h3.1 h4) (Nat.zero_le r) (mem_sideSet_self e')).2 rfl
  change Aligned e' (slab g n' 0) at k4
  rw [slab_zero] at k4
  exact hg.2 k4

/-- **The density of the flat plaquettes is nearly zero or nearly one.** -/
theorem flat_density_le :
    ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g *
      (CircleLaw.density FlatAt g * (1 - CircleLaw.density FlatAt g)) ≤
      2 * ((768 * Real.exp 1 + 2) * u * ∑ g : Hist G ℓ r, circleWeight (α / (r * Fintype.card G))
        (γ / (r * Fintype.card G)) (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) := by
  obtain ⟨hx, hy, hz, h⟩ := slab_couplings H
  have hW : ∀ U : Var (2 * ℓ) → G, 0 < weight (Real.exp (β / (2 * r)) ^ 2)
      (Real.exp (η / (4 * r)) ^ 4) U := fun U ↦ mul_pos
    (prod_pos fun p _ ↦ by split_ifs <;> positivity) (prod_pos fun e _ ↦ by
      split_ifs <;> positivity)
  refine CircleLaw.sum_density_le (ℓ := ℓ) (r := r) FlatAt
    (CircleLaw.event_not_le_two (rate_nonneg hx hy) hW FlatAt fun p p' n n' ↦ ?_)
  refine separated_le hx hy H.small_nonneg H.small hz h .confinement ![p.1, p.2, n]
    ![p'.1, p'.2, n'] _ fun g hg h1 h2 h3 ↦ ?_
  obtain ⟨τ, h4⟩ := exists_inPhase h1
  obtain ⟨τ', h5⟩ := exists_inPhase h2
  have k1 := flat_iff_phase h4 (Nat.zero_le r)
  have k2 := flat_iff_phase h5 (Nat.zero_le r)
  change Flat p (fun e ↦ slab g n 0 (.inl e)) ↔ _ at k1
  change Flat p' (fun e ↦ slab g n' 0 (.inl e)) ↔ _ at k2
  rw [slab_zero] at k1 k2
  have k3 : τ' = .confinement := by
    by_contra h6
    exact hg.2 (k2.2 h6)
  subst k3
  have k4 := flat_iff_phase (h3.2 h5) (Nat.zero_le r)
  change Flat p (fun e ↦ slab g n 0 (.inl e)) ↔ _ at k4
  rw [slab_zero] at k4
  exact k4.1 hg.1 rfl

end Large

end LGT.MatterCells

end
