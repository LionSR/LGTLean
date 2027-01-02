/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryLocalTails
import LGTLean.Examples.CriticalBoundaries

/-!
# Stable boxes in the open phases

Compare first at one off-critical coupling, then extend by monotonicity
towards the corresponding axis. Only the threshold on the ambient side
depends on the distance to coexistence.
-/

open Filter Topology Set

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {ℓ M : ℕ} [NeZero ℓ]
  {a b c p lam l r : ℝ} {e : ℝ → ℝ}

def FreeSide (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (ℓ : ℕ) [NeZero ℓ] (a b : ℝ) : Prop :=
  (∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ M ≤ 2 * ℓ, TorusOpenBound (Dual G)
    (2 * ℓ) m (Fintype.card G) a b (longPath M) (3 * localError (Fintype.card G) M)) ∧
    ∀ (γ : Fin 2 → Dual G) (k : Dual G),
      1 - twistedTrace (2 * ℓ) γ k a b / spinTrace G (2 * ℓ) a b ≤
        Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64)

def WiredSide (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (ℓ : ℕ) [NeZero ℓ] (a b : ℝ) : Prop :=
  (∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ M ≤ 2 * ℓ,
    TorusBadBound (Dual G) (odds (Fintype.card G) a b m : TBond ℓ m → ℝ)
      (longChain M) (localError (Fintype.card G) M)) ∧
    ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
      twistedTrace (2 * ℓ) γ k a b / spinTrace G (2 * ℓ) a b ≤
        Real.exp (-((2 * ℓ : ℕ) : ℝ) / 64)

private theorem eventually_pay {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, B ≤ d * (2 * (ℓ : ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (B / d))] with ℓ h
  rw [mul_comm, ← div_le_iff₀ hd]
  exact h.trans (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)])

omit [NeZero ℓ] in
private theorem cutoff_sq (h : 32 ≤ ℓ) :
    (2 * ℓ : ℝ) ≤ 4000 * ((2 * ℓ / 32 : ℕ) : ℝ) ^ 2 := by
  have hu : 2 * ℓ ≤ 64 * (2 * ℓ / 32) := by omega
  exact_mod_cast hu.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (2 * ℓ / 32)] :
    64 * (2 * ℓ / 32) ≤ 4000 * (2 * ℓ / 32) ^ 2)

theorem IsBulkEnergy.eventually_freeSide (he : IsBulkEnergy G a e)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcb : c < b)
    (hs : ∀ x y, c < x → x < y → e y - e x ≤ 1 / 4 * (y - x))
    (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h₁ : a ∈ Icc (4 * Real.log (Fintype.card G)) (p * (4 * Real.log (Fintype.card G)))) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], FreeSide G ℓ a b := by
  let d := (b - c) / 2
  let y := b - d / 2
  let z := b - 3 * d / 2
  have hb := ha.trans hab
  have hz : c < z := by unfold z d; linarith
  have hy : z < y := by unfold y z d; linarith
  have hy' : y < b := by unfold y d; linarith
  have hu : b ∈ Ioo y (y + (y - z)) := ⟨hy', by unfold y z d; linarith⟩
  have h1 : y ∈ Icc 0 b := ⟨by linarith, hy'.le⟩
  have h2 : z ∈ Icc 0 b := ⟨by linarith, by linarith⟩
  filter_upwards [eventually_control_on hp hG hb, eventually_pay (sub_pos.mpr hy)
    (32 * (b + Real.log (Fintype.card G) + 1)), eventually_ge_atTop 32,
    tendsto_two_mul.eventually (eventually_mixedBound_le (Fintype.card G))]
    with ℓ hm hd hsize hε inst
  have hm := hm a h₁ b hab le_rfl
  constructor
  · filter_upwards [hm, he.low_le ha h1 h2 hy (hs z y hz hy) hd,
      (tendsto_meshCoupling b).eventually (isOpen_Ioo.mem_nhds hu)] with m hm ht ht' inst' M hM
    exact hm.open_bound ha hb hsize hM hε (ht _ ht'.1.le ht'.2.le)
  intro γ k
  exact (he.one_sub_twist_le ha h1 h2 hy (hs z y hz hy) hd hb hu hm (by omega)
    (by omega) (cutoff_sq hsize) γ k).trans hε

theorem IsBulkEnergy.eventually_wiredSide (he : IsBulkEnergy G a e)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hs : ∀ x y, 0 ≤ x → x < y → y < c → 3 / 4 * (y - x) ≤ e y - e x)
    (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h₁ : a ∈ Icc (4 * Real.log (Fintype.card G)) (p * (4 * Real.log (Fintype.card G)))) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], WiredSide G ℓ a b := by
  let d := (c - b) / 2
  let y := b + d / 4
  let z := b + 5 * d / 4
  have hb := ha.trans hab
  have hz : z < c := by unfold z d; linarith
  have hy : y < z := by unfold y z d; linarith
  have hy' : b < y := by unfold y d; linarith
  have hu : b ∈ Ioo (y - (z - y) / 2) y := ⟨by unfold y z d; linarith, hy'⟩
  have h1 : y ∈ Icc 0 z := ⟨by linarith, hy.le⟩
  have h2 : z ∈ Icc 0 z := ⟨by linarith, le_rfl⟩
  filter_upwards [eventually_control_on hp hG hb, eventually_pay (sub_pos.mpr hy)
    (32 * (z + Real.log (Fintype.card G) + 1)), eventually_ge_atTop 32,
    tendsto_two_mul.eventually (eventually_mixedBound_le (Fintype.card G))]
    with ℓ hm hd hsize hε inst
  have hm := hm a h₁ b hab le_rfl
  constructor
  · filter_upwards [hm, he.high_le ha h1 h2 hy (hs y z h1.1 hy hz) hd,
      (tendsto_meshCoupling b).eventually (isOpen_Ioo.mem_nhds hu)] with m hm ht ht' inst' M hM
    exact hm.bad_bound ha hb hsize hM hε (ht _ ht'.2.le ht'.1.le)
  intro γ k h
  exact (he.twist_le ha h1 h2 hy (hs y z h1.1 hy hz) hd hb hu hm (by omega)
    (by omega) (cutoff_sq hsize) h).trans hε

theorem FreeSide.near (H : FreeSide G ℓ a b) (hb : 0 < b) (hM : 256 ≤ M)
    (hle : M ≤ 2 * ℓ) {s η : ℝ} (hs : 0 < s) (hsa : s ≤ a)
    (hη : 36 * s * localError (Fintype.card G) M ≤ η) :
    NearBoxRate (Dual G) (2 * ℓ) s b (comparisonRadius M) true η := by
  have hR : longPath M + 3 < comparisonRadius M := by unfold longPath comparisonRadius; omega
  filter_upwards [H.1] with m hm inst
  have h := (hm M hle).mono (by positivity) hs hb hsa
  have hl := (torusRate_between (Dual G) (2 * ℓ) m hs hb
    (show 3 < comparisonRadius M by omega)).1
  simp only [ite_true]
  rw [card_dual] at hl ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add']
  refine (h.rate (by positivity) hs hb (by have := localError_pos (Fintype.card G) M; positivity)
    hR).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith only [hη]

theorem WiredSide.near (H : WiredSide G ℓ a b) (ha : 0 < a) (hb : 0 < b)
    (hM : 256 ≤ M) (hle : M ≤ 2 * ℓ) {s η : ℝ} (has : a ≤ s)
    (hη : 162 * s * localError (Fintype.card G) M ≤ η) :
    NearBoxRate (Dual G) (2 * ℓ) s b (comparisonRadius M) false η := by
  have hR : longChain M + 3 < comparisonRadius M := by unfold longChain comparisonRadius; omega
  have hR' : 2 * comparisonRadius M ≤ 2 * ℓ := by unfold comparisonRadius; omega
  have hs := ha.trans_le has
  filter_upwards [H.1] with m hm inst
  have h := (hm M hle).mono_odds (by positivity) ha hb has le_rfl
  have hl := (torusRate_between (Dual G) (2 * ℓ) m hs hb
    (show 3 < comparisonRadius M by omega)).2
  simp only [Bool.false_eq_true, ite_false]
  rw [card_dual] at hl ⊢
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl), sub_le_iff_le_add']
  exact (h.rate (by positivity) hs hb (localError_pos _ _).le hR hR').trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hη (by positivity)) _)

/-- The two slope bounds from the large group transition, at every electric scale. -/
def HasCornerSlopes (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (lam : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ, IsBulkEnergy G a e ∧
    (∀ x y, 0 ≤ x → x < y → y < a / lam → 3 / 4 * (y - x) ≤ e y - e x) ∧
    (∀ x y, a / lam < x → x < y → e y - e x ≤ 1 / 4 * (y - x))

/-- An electric path passing through coexistence at zero. -/
structure CriticalPath (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (a b l r : ℝ) : Prop where
  pos : 0 < a
  left : l < 0
  right : 0 < r
  upper : a * Real.exp r < b
  free : ∀ x ∈ Ico l 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], FreeSide G n (a * Real.exp x) b
  wired : ∀ x ∈ Ioc 0 r, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], WiredSide G n (a * Real.exp x) b

theorem HasCornerSlopes.path (h : HasCornerSlopes G lam) (hlam : 0 < lam)
    (ha : 0 < a) (hcrit : a = lam * b) (hl : l < 0) (hr : 0 < r)
    (hp : 1 ≤ p) (hG : IsLargeOrderFor (Fintype.card G) p)
    (h₁ : 4 * Real.log (Fintype.card G) ≤ a * Real.exp l)
    (h₂ : a * Real.exp r ≤ p * (4 * Real.log (Fintype.card G)))
    (h₃ : a * Real.exp r < b) : CriticalPath G a b l r := by
  have hmem (x) (hx : x ∈ Icc l r) : a * Real.exp x ∈
      Icc (4 * Real.log (Fintype.card G)) (p * (4 * Real.log (Fintype.card G))) :=
    ⟨h₁.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.1) ha.le),
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.2) ha.le).trans h₂⟩
  have hlt (x) (hx : x ≤ r) : a * Real.exp x < b :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) ha.le).trans_lt h₃
  refine ⟨ha, hl, hr, h₃, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨e, he, -, hs⟩ := h (a * Real.exp x) (by positivity)
    have hx' := (hx.2.trans hr).le
    refine he.eventually_freeSide (by positivity) (hlt x hx') (by positivity) ?_
      hs hp hG (hmem x ⟨hx.1, hx'⟩)
    rw [div_lt_iff₀ hlam, mul_comm b, ← hcrit]
    exact mul_lt_of_lt_one_right ha (Real.exp_lt_one_iff.mpr hx.2)
  · obtain ⟨e, he, hs, -⟩ := h (a * Real.exp x) (by positivity)
    refine he.eventually_wiredSide (by positivity) (hlt x hx.2) ?_ hs hp hG
      (hmem x ⟨(hl.trans hx.1).le, hx.2⟩)
    rw [lt_div_iff₀ hlam, mul_comm b, ← hcrit]
    exact lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr hx.1)

/-- The spatial threshold may depend on `x`, but the radius and error
are independent of `x`. Fix both sides and the coupling before choosing
the mesh threshold. Take the mesh limit before the reference-side limit. -/
theorem CriticalPath.stableBoxes (H : CriticalPath G a b l r) (hM : 256 ≤ M)
    {η : ℝ} (hη : 162 * b * localError (Fintype.card G) M ≤ η) :
    StableBoxes (Dual G) a b l r (comparisonRadius M) η := by
  have ha := H.pos
  have hb : 0 < b := lt_trans (by positivity) H.upper
  have ht (t) (h : t ≤ r) : a * Real.exp t ≤ b :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) ha.le).trans H.upper.le
  have he := (localError_pos (Fintype.card G) M).le
  constructor
  · intro x hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (H.free x hx),
      eventually_ge_atTop M] with n hn hn' t h
    refine FreeSide.near hn hb hM (by omega) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.2) ha.le) (le_trans ?_ hη)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (ht t
      (h.2.trans (hx.2.trans H.right).le)) (by positivity) (by norm_num)) he
  · intro x hx
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (H.wired x hx),
      eventually_ge_atTop M] with n hn hn' t h
    refine WiredSide.near hn (by positivity) hb hM (by omega)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h.1) ha.le) (le_trans ?_ hη)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht t h.2) (by norm_num)) he

end LGT.HistoryCells

end
