/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryChessboard
import LGTLean.Net.LinkPotential
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The energy per plaquette of a large torus

For a finite group `G` and `K = a Σ_e P_e + b Σ_p Q_p` on the `L × L` torus, `a > 0`, `b ≥ 0`, let
`l_L` be the eigenvalue of `K` with a positive eigenvector (`LGT.LinkPotential.exists_isTop`).

* `LGT.TorusDensity.exists_tendsto`: **`l_L / L²` has a limit as `L → ∞`, over all `L`.**

*Proof.* Blocks of `(n + 1) × (n + 1)` vertices, each with the links that begin in it, cover the
torus up to a part that vanishes for `L → ∞`. The plaquettes inside a block are functions of its
links, and there are `n²` of them. By `LGT.LinkPotential.IsTop.tile` the limits superior and
inferior differ by at most `b (1 - n² / (n + 1)²)`.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.TorusDensity

open HistoryCells LinkPotential

variable {G : Type*} [Group G]

open scoped Classical in
/-- The number of the flat plaquettes of the `L × L` torus. -/
def flatNumber (L : ℕ) [NeZero L] (h : (ZMod L × ZMod L) × Bool → G) : ℝ :=
  ∑ p : ZMod L × ZMod L, if Flat p h then 1 else 0

open scoped Classical in
/-- The number of the flat plaquettes inside a block. -/
def blockNumber (n : ℕ) (h : (Fin (n + 1) × Fin (n + 1)) × Bool → G) : ℝ :=
  ∑ p : Fin n × Fin n, if h ((p.1.castSucc, p.2.castSucc), false) *
    h ((p.1.succ, p.2.castSucc), true) = h ((p.1.castSucc, p.2.castSucc), true) *
      h ((p.1.castSucc, p.2.succ), false) then 1 else 0

theorem blockNumber_mem (n : ℕ) (h : (Fin (n + 1) × Fin (n + 1)) × Bool → G) :
    0 ≤ blockNumber n h := sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- The place of a coordinate of a block. -/
def coord (L k : ℕ) (i s : ℕ) : ZMod L := ((i * k + s : ℕ) : ZMod L)

theorem coord_inj {L k m : ℕ} (hmk : m * k ≤ L) {i i' s s' : ℕ} (hi : i < m) (hi' : i' < m)
    (hs : s < k) (hs' : s' < k) (h : coord L k i s = coord L k i' s') : i = i' ∧ s = s' := by
  have hlt : ∀ {i s}, i < m → s < k → i * k + s < L := fun {i s} hi hs ↦ by
    calc i * k + s < i * k + k := by omega
      _ = (i + 1) * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right _ hi
      _ ≤ L := hmk
  have h1 : i * k + s = i' * k + s' := by
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ L).1 h
    rwa [Nat.mod_eq_of_lt (hlt hi hs), Nat.mod_eq_of_lt (hlt hi' hs')] at h2
  have hk : 0 < k := by omega
  have h3 : i = i' := by
    have h4 := congrArg (· / k) h1
    simp only [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs',
      add_zero] at h4
    exact h4
  subst h3
  exact ⟨rfl, by omega⟩

variable {L : ℕ} [NeZero L] {m n : ℕ}

/-- The links of the blocks. -/
def blockLink (L m n : ℕ) (x : (Fin m × Fin m) × ((Fin (n + 1) × Fin (n + 1)) × Bool)) :
    (ZMod L × ZMod L) × Bool :=
  ((coord L (n + 1) x.1.1 x.2.1.1, coord L (n + 1) x.1.2 x.2.1.2), x.2.2)

theorem blockLink_injective (hm : m * (n + 1) ≤ L) : Injective (blockLink L m n) := by
  rintro ⟨⟨i, i'⟩, ⟨s, s'⟩, d⟩ ⟨⟨j, j'⟩, ⟨t, t'⟩, d'⟩ h
  simp only [blockLink, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  obtain ⟨h3, h4⟩ := coord_inj hm i.isLt j.isLt s.isLt t.isLt h1
  obtain ⟨h5, h6⟩ := coord_inj hm i'.isLt j'.isLt s'.isLt t'.isLt h2
  rw [Fin.ext h3, Fin.ext h4, Fin.ext h5, Fin.ext h6]

/-- The plaquettes of the blocks. -/
def blockPlaq (L m n : ℕ) (x : (Fin m × Fin m) × (Fin n × Fin n)) : ZMod L × ZMod L :=
  (coord L (n + 1) x.1.1 x.2.1, coord L (n + 1) x.1.2 x.2.2)

theorem blockPlaq_injective (hm : m * (n + 1) ≤ L) : Injective (blockPlaq L m n) := by
  rintro ⟨⟨i, i'⟩, s, s'⟩ ⟨⟨j, j'⟩, t, t'⟩ h
  simp only [blockPlaq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := coord_inj hm i.isLt j.isLt (by omega) (by omega) h1
  obtain ⟨h5, h6⟩ := coord_inj hm i'.isLt j'.isLt (by omega) (by omega) h2
  rw [Fin.ext h3, Fin.ext h4, Fin.ext h5, Fin.ext h6]

open scoped Classical in
theorem sum_blockNumber (h : (ZMod L × ZMod L) × Bool → G) :
    ∑ t, blockNumber n (fun e ↦ h (blockLink L m n (t, e))) =
      ∑ x : (Fin m × Fin m) × (Fin n × Fin n),
        if Flat (blockPlaq L m n x) h then (1 : ℝ) else 0 := by
  rw [Fintype.sum_prod_type (α₁ := Fin m × Fin m) (α₂ := Fin n × Fin n)]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ i s : ℕ, coord L (n + 1) i (s + 1) = coord L (n + 1) i s + 1 := fun i s ↦ by
    simp only [coord]
    push_cast
    ring
  simp only [flat_iff, blockPlaq, blockLink, Fin.val_castSucc, Fin.val_succ, h1]

/-- The number of the flat plaquettes, by the blocks. -/
theorem flatNumber_mem (hm : m * (n + 1) ≤ L) (h : (ZMod L × ZMod L) × Bool → G) :
    ∑ t, blockNumber n (fun e ↦ h (blockLink L m n (t, e))) ≤ flatNumber L h ∧
      flatNumber L h ≤ ∑ t, blockNumber n (fun e ↦ h (blockLink L m n (t, e))) +
        ((L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  classical
  set A := (univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).map
    ⟨blockPlaq L m n, blockPlaq_injective hm⟩ with hA
  have h1 : flatNumber L h = ∑ t, blockNumber n (fun e ↦ h (blockLink L m n (t, e))) +
      ∑ p ∈ Aᶜ, if Flat p h then 1 else 0 := by
    rw [sum_blockNumber, flatNumber, ← sum_add_sum_compl A, hA, sum_map]
    rfl
  have h2 : (0 : ℝ) ≤ ∑ p ∈ Aᶜ, if Flat p h then 1 else 0 :=
    sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have h3 : (∑ p ∈ Aᶜ, if Flat p h then (1 : ℝ) else 0) ≤
      (L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    calc _ ≤ ∑ _p ∈ Aᶜ, (1 : ℝ) := sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      _ = _ := by
        have h4 : #A ≤ Fintype.card (ZMod L × ZMod L) := card_le_univ A
        have h5 : #A = m * m * (n * n) := by
          rw [hA, card_map, card_univ]
          simp
        rw [sum_const, nsmul_eq_mul, mul_one, card_compl, Nat.cast_sub h4, h5, Fintype.card_prod,
          ZMod.card]
        push_cast
        ring
  constructor <;> linarith

/-- A sequence that is eventually near a number, at every scale, converges. -/
theorem exists_tendsto_of_near {u : ℕ → ℝ} (h : ∀ ε > 0, ∃ c, ∀ᶠ n in atTop, |u n - c| ≤ ε) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨c, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_le.1 (hN n hn)
  have h2 := abs_le.1 (hN N le_rfl)
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem tendsto_div_sq (k : ℕ) :
    Tendsto (fun L : ℕ ↦ ((L / (k + 1) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2) atTop
      (𝓝 (1 / ((k : ℝ) + 1) ^ 2)) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / ((k : ℝ) + 1))
    (by positivity)).comp tendsto_natCast_atTop_atTop
  have h2 := h1.pow 2
  rw [one_div_pow] at h2
  refine h2.congr fun L ↦ ?_
  have h3 : ⌊1 / ((k : ℝ) + 1) * (L : ℝ)⌋₊ = L / (k + 1) := by
    rw [one_div_mul_eq_div]
    have := Nat.floor_div_natCast (K := ℝ) (L : ℝ) (k + 1)
    rwa [Nat.cast_add, Nat.cast_one, Nat.floor_natCast] at this
  simp only [comp_apply, h3, div_pow]

/-- **Block bounds at fixed size.** Each of the `m²` blocks has side `n+1` and
`n²` interior plaquettes. Only the remaining plaquettes enter the error. -/
theorem tile [Fintype G] {a b l l' : ℝ} (hb : 0 ≤ b) (hm : m * (n + 1) ≤ L)
    {φ : ((ZMod L × ZMod L) × Bool → G) → ℝ}
    {φ' : ((Fin (n + 1) × Fin (n + 1)) × Bool → G) → ℝ}
    (hφ : IsTop a (fun h ↦ b * flatNumber L h) l φ)
    (hφ' : IsTop a (fun h ↦ b * blockNumber n h) l' φ') :
    let r := (m : ℝ) ^ 2 * l' + a * (2 * (L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (2 * ((n : ℝ) + 1) ^ 2))
    r ≤ l ∧ l ≤ r + b * ((L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have h3 := hφ.tile hφ' (blockLink_injective (L := L) hm)
    (C := b * ((L : ℝ) ^ 2 - (m : ℝ) ^ 2 * (n : ℝ) ^ 2))
    (fun h ↦ by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (flatNumber_mem hm h).1 hb)
    (fun h ↦ by
      rw [← mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (flatNumber_mem hm h).2 hb)
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_bool] at h3
  push_cast at h3
  dsimp only
  constructor <;> linarith only [h3.1, h3.2]

/-- **The energy per plaquette has a limit.** -/
theorem exists_tendsto [Fintype G] {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ g : ℝ, ∀ l : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ b * flatNumber L h) (l L) φ) →
        Tendsto (fun L : ℕ ↦ l L / (L : ℝ) ^ 2) atTop (𝓝 g) := by
  classical
  have h0 : ∀ L : ℕ, ∃ l, ∀ [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ b * flatNumber L h) l φ := fun L ↦ by
    by_cases hL : L = 0
    · exact ⟨0, fun {h} ↦ absurd hL h.out⟩
    · have : NeZero L := ⟨hL⟩
      obtain ⟨l, φ, h⟩ := exists_isTop (G := G) ha fun h ↦ b * flatNumber L h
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
  -- a large block
  have hlim : Tendsto (fun n : ℕ ↦ b * (1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 0) := by
    have h1 := ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).pow 2).const_sub 1 |>.const_mul b
    simpa using h1
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨l', φ', hφ'⟩ := exists_isTop (G := G) ha
    fun h : (Fin (n + 1) × Fin (n + 1)) × Bool → G ↦ b * blockNumber n h
  have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨l' / ((n : ℝ) + 1) ^ 2, ?_⟩
  set s : ℕ → ℝ := fun L ↦ ((L / (n + 1) : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 with hs
  have hsl : Tendsto s atTop (𝓝 (1 / ((n : ℝ) + 1) ^ 2)) := tendsto_div_sq n
  have hlow : Tendsto (fun L ↦ s L * l' + a * (2 - s L * (2 * ((n : ℝ) + 1) ^ 2))) atTop
      (𝓝 (l' / ((n : ℝ) + 1) ^ 2)) := by
    have h1 := (hsl.mul_const l').add 
      (((hsl.mul_const (2 * ((n : ℝ) + 1) ^ 2)).const_sub 2).const_mul a)
    convert h1 using 2
    field_simp
    ring
  have hup : Tendsto (fun L ↦ b * (1 - s L * (n : ℝ) ^ 2)) atTop
      (𝓝 (b * (1 - ((n : ℝ) / ((n : ℝ) + 1)) ^ 2))) := by
    have h1 := ((hsl.mul_const ((n : ℝ) ^ 2)).const_sub 1).const_mul b
    convert h1 using 3
    rw [div_pow]
    ring
  filter_upwards [eventually_ge_atTop 1, hlow.eventually (Metric.ball_mem_nhds _ (half_pos hε)),
    hup.eventually (gt_mem_nhds hn)] with L hL h1 h2
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨φ, hφ⟩ := hl₀ L
  have hm : L / (n + 1) * (n + 1) ≤ L := Nat.div_mul_le_self _ _
  have h3 := tile hb hm hφ hφ'
  have h4 : s L * l' + a * (2 - s L * (2 * ((n : ℝ) + 1) ^ 2)) =
      (((L / (n + 1) : ℕ) : ℝ) ^ 2 * l' + a * (2 * (L : ℝ) ^ 2 - ((L / (n + 1) : ℕ) : ℝ) ^ 2 *
        (2 * ((n : ℝ) + 1) ^ 2))) / (L : ℝ) ^ 2 := by
    rw [hs]
    field_simp
  have h5 : b * (1 - s L * (n : ℝ) ^ 2) =
      b * ((L : ℝ) ^ 2 - ((L / (n + 1) : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2) / (L : ℝ) ^ 2 := by
    rw [hs]
    field_simp
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have h7 := div_le_div_of_nonneg_right h3.1 hL2.le
  have h8 := div_le_div_of_nonneg_right h3.2 hL2.le
  rw [← h4] at h7
  rw [add_div, ← h4, ← h5] at h8
  rw [Real.dist_eq, abs_lt] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- **Surface error for every size.** Tile the tori of sides `L, 2L, 3L, …` by copies of
the same open block. Their densities are in one interval of width `b (2L-1) / L²`. -/
theorem abs_sub_le_of_tendsto [Fintype G] {a b p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {l : ℕ → ℝ} (hl : ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      ∃ φ : ((ZMod M × ZMod M) × Bool → G) → ℝ, IsTop a (fun h ↦ b * flatNumber M h) (l M) φ)
    (hp : Tendsto (fun M ↦ l M / (M : ℝ) ^ 2) atTop (𝓝 p)) (hL : 2 ≤ L) :
    |l L / (L : ℝ) ^ 2 - p| ≤ b * (2 * L - 1) / (L : ℝ) ^ 2 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  obtain ⟨r, φ', hφ'⟩ := exists_isTop (G := G) ha
    fun h : (Fin (n + 1) × Fin (n + 1)) × Bool → G ↦ b * blockNumber n h
  have bounds : ∀ k : ℕ, 1 ≤ k →
      let f := l (k * (n + 1)) / ((k * (n + 1) : ℕ) : ℝ) ^ 2
      r / ((n : ℝ) + 1) ^ 2 ≤ f ∧ f ≤ r / ((n : ℝ) + 1) ^ 2 +
        b * (2 * ((n : ℝ) + 1) - 1) / ((n : ℝ) + 1) ^ 2 := fun k hk ↦ by
    have hM : 2 ≤ k * (n + 1) := hL.trans (Nat.le_mul_of_pos_left _ hk)
    have : NeZero (k * (n + 1)) := ⟨by omega⟩
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    obtain ⟨φ, hφ⟩ := hl _ hM
    have ht := tile hb (le_refl (k * (n + 1))) hφ hφ'
    dsimp only at ht ⊢
    push_cast at ht ⊢
    constructor <;> field_simp <;> linarith only [ht.1, ht.2]
  have hseq : Tendsto (fun k : ℕ ↦ k * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_right k (Nat.succ_pos n)) tendsto_id
  have h1 := bounds 1 le_rfl
  simp only [one_mul, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h1 ⊢
  refine le_of_tendsto ((tendsto_const_nhds.sub (hp.comp hseq)).abs) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h2 := bounds k hk
  rw [abs_le]
  simp only [comp_apply]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

end LGT.TorusDensity

end
