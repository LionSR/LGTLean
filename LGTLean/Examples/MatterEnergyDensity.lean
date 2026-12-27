/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterPressure

/-!
# The energy per plaquette of a large torus with matter variables

For a finite group `G` let `l_L` be the eigenvalue with a positive eigenvector of
`Σ_e a P_e + Σ_v J P_v + b #{flat plaquettes} + h #{aligned links}` on the functions of the links
and matter variables of the `L × L` torus, `a, J > 0`, `b, h ≥ 0`.

* `LGT.MatterCells.exists_tendsto`: **`l_L / L²` has a limit as `L → ∞`, over all `L`.**

*Proof.* As for `LGT.TorusDensity.exists_tendsto`, with blocks of `(n + 1) × (n + 1)` vertices,
their variables and the links that begin in them.
-/

open Finset Function Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CircleLaw VariableRates TorusDensity

variable {G : Type*} [Group G]

/-! ### Blocks -/

/-- The variables of a block. -/
abbrev BlockVar (n : ℕ) : Type :=
  ((Fin (n + 1) × Fin (n + 1)) × Bool) ⊕ (Fin (n + 1) × Fin (n + 1))

open scoped Classical in
/-- The share of a plaquette in the potential, with the two links that begin at its first
vertex. -/
def plaqPot {L : ℕ} (b h : ℝ) (p : ZMod L × ZMod L) (U : Var L → G) : ℝ :=
  b * (if FlatAt p U then 1 else 0) +
    h * ((if Aligned (p, false) U then 1 else 0) + if Aligned (p, true) U then 1 else 0)

open scoped Classical in
/-- The potential of a block. -/
def blockPot (b h : ℝ) (n : ℕ) (U : BlockVar n → G) : ℝ :=
  ∑ p : Fin n × Fin n,
    (b * (if U (.inl ((p.1.castSucc, p.2.castSucc), false)) *
        U (.inl ((p.1.succ, p.2.castSucc), true)) =
          U (.inl ((p.1.castSucc, p.2.castSucc), true)) *
            U (.inl ((p.1.castSucc, p.2.succ), false)) then 1 else 0) +
      h * ((if U (.inl ((p.1.castSucc, p.2.castSucc), false)) *
          U (.inr (p.1.succ, p.2.castSucc)) = U (.inr (p.1.castSucc, p.2.castSucc)) then 1 else 0) +
        if U (.inl ((p.1.castSucc, p.2.castSucc), true)) *
          U (.inr (p.1.castSucc, p.2.succ)) = U (.inr (p.1.castSucc, p.2.castSucc)) then 1 else 0))

theorem plaqPot_mem {L : ℕ} {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (p : ZMod L × ZMod L)
    (U : Var L → G) : 0 ≤ plaqPot b h p U ∧ plaqPot b h p U ≤ b + 2 * h := by
  unfold plaqPot
  constructor
  · split_ifs <;> positivity
  · split_ifs <;> linarith

theorem pot_eq_sum {L : ℕ} [NeZero L] (b h : ℝ) (U : Var L → G) :
    pot b h U = ∑ p, plaqPot b h p U := by
  classical
  unfold pot plaqPot count
  have h1 : ∀ f : (ZMod L × ZMod L) × Bool → ℝ, ∑ e, f e = ∑ p, (f (p, false) + f (p, true)) :=
    fun f ↦ by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun p _ ↦ by rw [Fintype.sum_bool, add_comm]
  simp only [sum_add_distrib, ← mul_sum, h1]

variable {L : ℕ} [NeZero L] {m n : ℕ}

/-- The variables of the blocks. -/
def blockVar (L m n : ℕ) (x : (Fin m × Fin m) × BlockVar n) : Var L :=
  match x.2 with
  | .inl e => .inl (blockLink L m n (x.1, e))
  | .inr v => .inr (coord L (n + 1) x.1.1 v.1, coord L (n + 1) x.1.2 v.2)

omit [NeZero L] in
theorem blockVar_injective [NeZero L] (hm : m * (n + 1) ≤ L) :
    Injective (blockVar L m n) := by
  rintro ⟨t, e | v⟩ ⟨t', e' | v'⟩ h
  · have h1 := blockLink_injective (L := L) hm (Sum.inl_injective h)
    rw [Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (congrArg Sum.inl h1.2)
  · exact absurd h (by simp [blockVar])
  · exact absurd h (by simp [blockVar])
  · have h1 := Sum.inr_injective h
    rw [Prod.mk.injEq] at h1
    obtain ⟨h3, h4⟩ := coord_inj hm t.1.isLt t'.1.isLt v.1.isLt v'.1.isLt h1.1
    obtain ⟨h5, h6⟩ := coord_inj hm t.2.isLt t'.2.isLt v.2.isLt v'.2.isLt h1.2
    exact Prod.ext (Prod.ext (Fin.ext h3) (Fin.ext h5))
      (congrArg Sum.inr (Prod.ext (Fin.ext h4) (Fin.ext h6)))

omit [NeZero L] in
theorem sum_blockPot (b h : ℝ) (U : Var L → G) :
    ∑ t, blockPot b h n (fun e ↦ U (blockVar L m n (t, e))) =
      ∑ x : (Fin m × Fin m) × (Fin n × Fin n), plaqPot b h (blockPlaq L m n x) U := by
  classical
  rw [Fintype.sum_prod_type (α₁ := Fin m × Fin m) (α₂ := Fin n × Fin n)]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ i s : ℕ, coord L (n + 1) i (s + 1) = coord L (n + 1) i s + 1 := fun i s ↦ by
    simp only [coord]
    push_cast
    ring
  simp only [plaqPot, FlatAt, flat_iff, Aligned, target, blockPlaq, blockVar, blockLink,
    Fin.val_castSucc, Fin.val_succ, h1, Bool.false_eq_true, ite_false, ite_true]

/-- The potential by the blocks. -/
theorem pot_mem {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hm : m * (n + 1) ≤ L) (U : Var L → G) :
    ∑ t, blockPot b h n (fun e ↦ U (blockVar L m n (t, e))) ≤ pot b h U ∧
      pot b h U ≤ ∑ t, blockPot b h n (fun e ↦ U (blockVar L m n (t, e))) +
        (b + 2 * h) * ((L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  classical
  set A := (univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).map
    ⟨blockPlaq L m n, blockPlaq_injective hm⟩ with hA
  have h1 : pot b h U = ∑ t, blockPot b h n (fun e ↦ U (blockVar L m n (t, e))) +
      ∑ p ∈ Aᶜ, plaqPot b h p U := by
    rw [sum_blockPot, pot_eq_sum, ← sum_add_sum_compl A, hA, sum_map]
    rfl
  have h2 : 0 ≤ ∑ p ∈ Aᶜ, plaqPot b h p U := sum_nonneg fun p _ ↦ (plaqPot_mem hb hh p U).1
  have h3 : ∑ p ∈ Aᶜ, plaqPot b h p U ≤
      (b + 2 * h) * ((L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    calc _ ≤ ∑ _p ∈ Aᶜ, (b + 2 * h) := sum_le_sum fun p _ ↦ (plaqPot_mem hb hh p U).2
      _ = _ := by
        have h4 : #A ≤ Fintype.card (ZMod L × ZMod L) := card_le_univ A
        have h5 : #A = m * m * (n * n) := by
          rw [hA, card_map, card_univ]
          simp
        rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub h4, h5, Fintype.card_prod,
          ZMod.card]
        push_cast
        ring
  constructor <;> linarith

theorem sum_rate {A B : Type*} [Fintype A] [Fintype B] (a J : ℝ) :
    ∑ e : A ⊕ B, Sum.elim (fun _ ↦ a) (fun _ ↦ J) e = Fintype.card A * a + Fintype.card B * J := by
  rw [Fintype.sum_sum_type]
  simp

/-- **The energy per plaquette has a limit.** -/
theorem exists_tendsto [Fintype G] {a b J h : ℝ} (ha : 0 < a) (hJ : 0 < J) (hb : 0 ≤ b)
    (hh : 0 ≤ h) : ∃ g : ℝ, ∀ l : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) (l L) φ) →
        Tendsto (fun L : ℕ ↦ l L / (L : ℝ) ^ 2) atTop (𝓝 g) := by
  classical
  have hrate : ∀ {L : ℕ} (e : Var L), 0 < rate a J e := fun e ↦ by
    rcases e with e | v
    exacts [ha, hJ]
  have h0 : ∀ L : ℕ, ∃ l, ∀ [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) l φ := fun L ↦ by
    by_cases hL : L = 0
    · exact ⟨0, fun {h} ↦ absurd hL h.out⟩
    · have : NeZero L := ⟨hL⟩
      obtain ⟨l, φ, h⟩ := exists_isTop (G := G) (z := rate (L := L) a J) hrate (pot b h)
      exact ⟨l, ⟨φ, h⟩⟩
  choose l₀ hl₀ using h0
  suffices h : ∃ g, Tendsto (fun L : ℕ ↦ l₀ L / (L : ℝ) ^ 2) atTop (𝓝 g) by
    obtain ⟨g, hg⟩ := h
    refine ⟨g, fun l hl ↦ hg.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with L hL
    have : NeZero L := ⟨by omega⟩
    obtain ⟨φ, h1⟩ := hl L
    obtain ⟨φ', h2⟩ := hl₀ L
    rw [h1.unique h2]
  refine exists_tendsto_of_near fun ε hε ↦ ?_
  set β := b + 2 * h with hβ
  -- a large block
  have hlim : Tendsto (fun n : ℕ ↦ β * (1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
    have h1 := ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).pow 2).const_sub 1 |>.const_mul β
    simpa using h1
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨l', φ', hφ'⟩ := exists_isTop (G := G) (E := BlockVar n)
    (z := Sum.elim (fun _ ↦ a) fun _ ↦ J) (fun e ↦ by
      rcases e with e | v
      exacts [ha, hJ]) (blockPot b h n)
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨l' / ((n : ℝ) + 1) ^ 2, ?_⟩
  set s : ℕ → ℝ := fun L ↦ ((L / (n + 1) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 with hs
  have hsl : Tendsto s atTop (𝓝 (1 / ((n : ℝ) + 1) ^ 2)) := tendsto_div_sq n
  have hlow : Tendsto (fun L ↦ s L * l' + (2 * a + J) * (1 - s L * ((n : ℝ) + 1) ^ 2)) atTop
      (𝓝 (l' / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := (hsl.mul_const l').add
      (((hsl.mul_const (((n : ℝ) + 1) ^ 2)).const_sub 1).const_mul (2 * a + J))
    convert h1 using 2
    field_simp
    ring
  have hup : Tendsto (fun L ↦ β * (1 - s L * (n : ℝ) ^ 2)) atTop
      (𝓝 (β * (1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2))) := by
    have h1 := ((hsl.mul_const ((n : ℝ) ^ 2)).const_sub 1).const_mul β
    convert h1 using 3
    rw [div_pow]
    ring
  filter_upwards [eventually_ge_atTop 1, hlow.eventually (Metric.ball_mem_nhds _ (half_pos hε)),
    hup.eventually (gt_mem_nhds hn)] with L hL h1 h2
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨φ, hφ⟩ := hl₀ L
  have hm : L / (n + 1) * (n + 1) ≤ L := Nat.div_mul_le_self _ _
  have h3 := hφ.tile hφ' (blockVar_injective (L := L) hm) (fun t e ↦ by
      rcases e with e | v <;> rfl)
    (C := β * ((L : ℝ) ^ 2 - ((L / (n + 1) : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2))
    (fun U ↦ (pot_mem hb hh hm U).1) (fun U ↦ (pot_mem hb hh hm U).2)
  have e1 : ∑ e : Var L, rate a J e = (2 * a + J) * (L : ℝ) ^ 2 := by
    rw [rate, sum_rate]
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have e2 : ∑ e : BlockVar n, Sum.elim (fun _ ↦ a) (fun _ ↦ J) e =
      (2 * a + J) * ((n : ℝ) + 1) ^ 2 := by
    rw [sum_rate]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  have h4 : s L * l' + (2 * a + J) * (1 - s L * ((n : ℝ) + 1) ^ 2) =
      (((L / (n + 1) : ℕ) : ℝ) ^ 2 * l' + (2 * a + J) * ((L : ℝ) ^ 2 -
        ((L / (n + 1) : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)) / (L : ℝ) ^ 2 := by
    rw [hs]
    field_simp
  have h5 : β * (1 - s L * (n : ℝ) ^ 2) =
      β * ((L : ℝ) ^ 2 - ((L / (n + 1) : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2) / (L : ℝ) ^ 2 := by
    rw [hs]
    field_simp
  have h6 : (Fintype.card (Fin (L / (n + 1)) × Fin (L / (n + 1))) : ℝ) * l' +
      (∑ e : Var L, rate a J e - Fintype.card (Fin (L / (n + 1)) × Fin (L / (n + 1))) *
        ∑ e : BlockVar n, Sum.elim (fun _ ↦ a) (fun _ ↦ J) e) =
      ((L / (n + 1) : ℕ) : ℝ) ^ 2 * l' + (2 * a + J) * ((L : ℝ) ^ 2 -
        ((L / (n + 1) : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    rw [e1, e2]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [h6] at h3
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have h7 := div_le_div_of_nonneg_right h3.1 hL2.le
  have h8 := div_le_div_of_nonneg_right h3.2 hL2.le
  rw [← h4] at h7
  rw [add_div, ← h4, ← h5] at h8
  rw [Real.dist_eq, abs_lt] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

end LGT.MatterCells

end
