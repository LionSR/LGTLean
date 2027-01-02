/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianConfinedLevels
import LGTLean.Examples.AbelianGapClosing
import LGTLean.Examples.LargeAbelianBadChains
import LGTLean.Net.RejoinedDecay

/-!
# Both sides of the critical points on the two axes, for large finite abelian gauge groups

`H(a, h) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all functions
of the configurations of the links of the `L × L` torus, `b, J > 0` fixed
(`LGT.AbelianFields.twoFieldOperator`). `λ` is the critical ratio of the group: at `h = 0` the
gauge-invariant states have topological order for `a < λ b` and none for `a > λ b`.

* `LGT.AbelianFields.exists_oneLevel_above`, `LGT.AbelianFields.exists_oneLevel_above_dual`: one
  ground state and a gap, uniformly near a compact part of the axis `h = 0` above a coupling where
  chains of bad cells of the dual model decay, and the same near the axis `a = 0`.
* `LGT.AbelianFields.IsRegular`: near the point `(a, h)`, among the points with `a, h ≥ 0`, there
  are for all large `L` either `q²` levels within `C e^{-c L}` and a gap `g` above them, or one
  ground state and a gap `g`, with the same constants for all these points.
* `LGT.AbelianFields.exists_axes_diagram`: **for every finite abelian group of large enough order,
  near the axis `h = 0` there is topological order below `λ b` and one ground state with a uniform
  gap above `λ b`, and near the axis `a = 0` the same with `λ J`. On the two axes exactly the points
  `(λ b, 0)` and `(0, λ J)` are not regular** (the origin is not considered).

*Proof.* Below the critical points this is `LGT.AbelianFields.exists_twoFieldOrder_axes`. Above them
chains of bad cells decay for groups of large order (`LGT.AbelianPotts.exists_badDecays`), so there
is one ground state (`LGT.AbelianFields.exists_oneLevel`), and the Fourier transform on the links
exchanges the axes. On a segment of the axis with points on both sides one point is not regular
(`LGT.AbelianFields.exists_not_uniform`), and the points other than the critical one are.

**What is not proved here.** How large the order of the group has to be. That the two regular
regions are connected to each other or separated away from the axes, and what happens at the
critical points themselves: a point that is not regular need not have a vanishing gap in the limit
`L → ∞`.
-/

open Set Filter Topology

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### Multiples and duality -/

/-- One level for a multiple of the Hamiltonian. -/
theorem HasOneLevel.of_mul {L : ℕ} [NeZero L] {a b J h g r : ℝ} (hr : 0 < r)
    (H : HasOneLevel G L (r * a) (r * b) (r * J) (r * h) g) : HasOneLevel G L a b J h (g / r) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hop : ∀ f, twoFieldEnd G L (r * a) (r * b) (r * J) (r * h) f =
      (r : ℂ) • twoFieldEnd G L a b J h f := fun f ↦ by
    rw [twoFieldEnd_apply, twoFieldEnd_apply]
    funext g
    simp only [twoFieldOperator, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨E₀, Ω, h1, h2, h3⟩ := H
  refine ⟨E₀ / r, Ω, h1, ?_, fun φ hφ μ hμ ↦ ?_⟩
  · rw [hop] at h2
    push_cast
    rw [div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hr']
  · obtain ⟨x, h4, h5⟩ := h3 φ hφ (r * μ) (by rw [hop, hμ, mul_smul])
    refine ⟨x / r, ?_, h5.imp_right fun h6 ↦ ?_⟩
    · push_cast
      rw [← h4, mul_div_cancel_left₀ _ hr']
    · rw [← add_div]
      exact div_le_div_of_nonneg_right h6 hr.le

/-- **One level for the exchanged fields.** -/
theorem HasOneLevel.of_dual {L : ℕ} [NeZero L] {a b J h g : ℝ}
    (H : HasOneLevel (Dual G) L h J b a g) : HasOneLevel G L a b J h g := by
  refine HasOneLevelGap.map H (fourierEquiv G L).symm fun f ↦ (fourierEquiv G L).injective ?_
  rw [twoFieldEnd_apply, twoFieldEnd_apply, fourierEquiv_apply, fourier_twoFieldOperator,
    ← fourierEquiv_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-! ### Above the critical coupling -/

/-- **One ground state and a gap near a part of the axis `h = 0`.** -/
theorem exists_oneLevel_above [Nontrivial G] {a' a'' b J s : ℝ} (ha' : 0 < a') (haa : a' ≤ a'')
    (hb : 0 < b) (hJ : 0 < J) (hs : 0 < s) (H : SpaceTime.BadDecays (Dual G) 2
      (Fintype.card (Dual G)) (s * b) (s * b) (Real.log (a' / b) / 2)) :
    ∃ h₀ g : ℝ, 0 < h₀ ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ a ∈ Icc a' a'', ∀ h ∈ Icc 0 h₀, HasOneLevel G L a b J h g := by
  have : Nontrivial (Dual G) := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [card_dual]
    exact Fintype.one_lt_card)
  set t := Real.log (a' / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a' / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha' hb)]
  have hsb : 0 < s * b := by positivity
  set r := s * Real.exp (-t) with hr
  have hr0 : 0 < r := by positivity
  have e1 : s * b * Real.exp t = r * a' := by
    have h1 : a' = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hr]
    conv_rhs => rw [h1]
    linear_combination -(s * b * Real.exp t) * h2
  have e2 : s * b * Real.exp (-t) = r * b := by rw [hr]; ring
  have HR := H.rejoinedAgree (by norm_num) hsb hsb
  obtain ⟨C, c, hc, R, h1⟩ := H.exists_with
  rw [e1, e2] at h1 HR
  obtain ⟨h₀, g, hh₀, hg, L₀, h2⟩ := exists_oneLevel (J := r * J) (ρ := a'' / a') hc
    (mul_pos hr0 ha') (mul_pos hr0 hb) (mul_pos hr0 hJ) ((one_le_div ha').2 haa) h1 HR
  refine ⟨h₀ / r, g / r, by positivity, by positivity, L₀, fun L _ hL a ha h hh ↦
    .of_mul hr0 (h2 L hL (r * a) ⟨mul_le_mul_of_nonneg_left ha.1 hr0.le, ?_⟩ (r * h)
      ⟨mul_nonneg hr0.le hh.1, ?_⟩)⟩
  · have h3 : a'' / a' * (r * a') = r * a'' := by field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left ha.2 hr0.le
  · have := hh.2
    rwa [le_div_iff₀ hr0, mul_comm] at this

/-- **One ground state and a gap near a part of the axis `a = 0`.** -/
theorem exists_oneLevel_above_dual [Nontrivial G] {h' h'' b J s : ℝ} (hh' : 0 < h')
    (hhh : h' ≤ h'') (hb : 0 < b) (hJ : 0 < J) (hs : 0 < s) (H : SpaceTime.BadDecays (Dual G) 2
      (Fintype.card (Dual G)) (s * J) (s * J) (Real.log (h' / J) / 2)) :
    ∃ a₀ g : ℝ, 0 < a₀ ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ h ∈ Icc h' h'', ∀ a ∈ Icc 0 a₀, HasOneLevel G L a b J h g := by
  have : Nontrivial (Dual G) := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [card_dual]
    exact Fintype.one_lt_card)
  have h1 : Fintype.card (Dual (Dual G)) = Fintype.card (Dual G) := card_dual (G := Dual G)
  have H' : SpaceTime.BadDecays (Dual (Dual G)) 2 (Fintype.card (Dual (Dual G))) (s * J) (s * J)
      (Real.log (h' / J) / 2) := by
    rw [h1]
    exact H.congr_card (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1])
  obtain ⟨a₀, g, ha₀, hg, L₀, h2⟩ := exists_oneLevel_above (G := Dual G) hh' hhh hJ hb hs H'
  exact ⟨a₀, g, ha₀, hg, L₀, fun L _ hL h hh a ha ↦ (h2 L hL h hh a ha).of_dual⟩

/-! ### Regular points -/

/-- The fields that are not negative. -/
def quadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

variable (G) in
/-- **A regular point**: near it, for all large `L`, there are `q²` low levels and a gap, or one
ground state and a gap, with uniform constants. See the module docstring. -/
def IsRegular (b J : ℝ) (p : ℝ × ℝ) : Prop := ∃ (C c g : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < g ∧
  ∀ᶠ r in 𝓝[quadrant] p, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    HasLowLevels G L r.1 b J r.2 C c g ∨ HasOneLevel G L r.1 b J r.2 g

/-- Between an ordered point and strong fields there is a point that is not regular. -/
theorem exists_not_isRegular [Nontrivial G] {b J : ℝ} {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hScomp : IsCompact S) (hSq : S ⊆ quadrant) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hord : HasLevelOrder G p.1 b J p.2) (hstrong : IsStrong G b J q) :
    ∃ r ∈ S, ¬IsRegular G b J r := by
  obtain ⟨r, hr, h⟩ := exists_not_uniform hS hScomp hp hq hord hstrong
  refine ⟨r, hr, fun ⟨C, c, g, L₀, hc, hg, h1⟩ ↦ ?_⟩
  obtain ⟨r', ⟨L, _, hL, h2, h3⟩, h4⟩ :=
    ((h C c g L₀ hc hg).and_eventually (h1.filter_mono (nhdsWithin_mono r hSq))).exists
  exact (h4 L hL).elim h2 h3

omit [DecidableEq G] in
/-- Strong fields on the axes. -/
theorem exists_strong (b J x : ℝ) : ∃ y, x ≤ y ∧ 0 < y ∧ IsStrong G b J (y, 0) ∧
    IsStrong G b J (0, y) := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, max (max x 1) (160 * Real.exp 1 * max |b| |J|) ≤ y := ⟨_, le_rfl⟩
  have hx : x ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have hy0 : 0 < y := one_pos.trans_le (((le_max_right _ _).trans (le_max_left _ _)).trans hy)
  have h1 : 160 * Real.exp 1 * max |b| |J| ≤ y := (le_max_right _ _).trans hy
  refine ⟨y, hx, hy0, isStrong_of_abs_sub hy0.le le_rfl hy0.ne' ?_,
    isStrong_of_abs_sub le_rfl hy0.le hy0.ne ?_⟩
  · simpa only [sub_zero, abs_of_pos hy0] using h1
  · simpa only [zero_sub, abs_neg, abs_of_pos hy0] using h1

/-- Near a point of the axis `h = 0` the second field is small. -/
theorem eventually_near_fst {a a₁ a₂ h₀ : ℝ} (h1 : a₁ < a) (h2 : a < a₂) (h3 : 0 < h₀) :
    ∀ᶠ r : ℝ × ℝ in 𝓝[quadrant] (a, 0), r.1 ∈ Icc a₁ a₂ ∧ r.2 ∈ Icc 0 h₀ := by
  have h4 : ∀ᶠ r : ℝ × ℝ in 𝓝 (a, (0 : ℝ)), r.1 ∈ Ioo a₁ a₂ ∧ r.2 < h₀ :=
    ((continuous_fst.tendsto _).eventually (Ioo_mem_nhds h1 h2)).and
      ((continuous_snd.tendsto _).eventually (gt_mem_nhds h3))
  filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h5 h6
  exact ⟨⟨h5.1.1.le, h5.1.2.le⟩, h6.2, h5.2.le⟩

/-- Near a point of the axis `a = 0` the first field is small. -/
theorem eventually_near_snd {h a₁ a₂ a₀ : ℝ} (h1 : a₁ < h) (h2 : h < a₂) (h3 : 0 < a₀) :
    ∀ᶠ r : ℝ × ℝ in 𝓝[quadrant] (0, h), r.2 ∈ Icc a₁ a₂ ∧ r.1 ∈ Icc 0 a₀ := by
  have h4 : ∀ᶠ r : ℝ × ℝ in 𝓝 ((0 : ℝ), h), r.2 ∈ Ioo a₁ a₂ ∧ r.1 < a₀ :=
    ((continuous_snd.tendsto _).eventually (Ioo_mem_nhds h1 h2)).and
      ((continuous_fst.tendsto _).eventually (gt_mem_nhds h3))
  filter_upwards [h4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h5 h6
  exact ⟨⟨h5.1.1.le, h5.1.2.le⟩, h6.1, h5.2.le⟩

/-- If there is topological order at `(x / 2, 0)` and all points of the axis `h = 0` other than
`(x, 0)` are regular, then `(x, 0)` is not. -/
theorem not_isRegular_fst [Nontrivial G] {b J x : ℝ} (hx : 0 < x)
    (hord : HasLevelOrder G (x / 2) b J 0)
    (hreg : ∀ a : ℝ, 0 < a → a ≠ x → IsRegular G b J (a, 0)) : ¬IsRegular G b J (x, 0) := by
  intro h5
  obtain ⟨y, hxy, hy0, hy, -⟩ := exists_strong (G := G) b J (x / 2)
  obtain ⟨r, ⟨h9, h10⟩, h11⟩ := exists_not_isRegular (G := G) (b := b) (J := J)
    (S := Icc (x / 2) y ×ˢ {0}) (isPreconnected_Icc.prod isPreconnected_singleton)
    (isCompact_Icc.prod isCompact_singleton)
    (fun p hp ↦ ⟨(half_pos hx).le.trans hp.1.1, (mem_singleton_iff.1 hp.2).ge⟩)
    (p := (x / 2, 0)) (q := (y, 0)) ⟨⟨le_rfl, hxy⟩, rfl⟩ ⟨⟨hxy, le_rfl⟩, rfl⟩ hord hy
  obtain ⟨r₁, r₂⟩ := r
  obtain rfl : r₂ = 0 := h10
  by_cases h12 : r₁ = x
  · exact h11 (h12 ▸ h5)
  · exact h11 (hreg r₁ ((half_pos hx).trans_le h9.1) h12)

/-- If there is topological order at `(0, x / 2)` and all points of the axis `a = 0` other than
`(0, x)` are regular, then `(0, x)` is not. -/
theorem not_isRegular_snd [Nontrivial G] {b J x : ℝ} (hx : 0 < x)
    (hord : HasLevelOrder G 0 b J (x / 2))
    (hreg : ∀ h : ℝ, 0 < h → h ≠ x → IsRegular G b J (0, h)) : ¬IsRegular G b J (0, x) := by
  intro h5
  obtain ⟨y, hxy, hy0, -, hy⟩ := exists_strong (G := G) b J (x / 2)
  obtain ⟨r, ⟨h9, h10⟩, h11⟩ := exists_not_isRegular (G := G) (b := b) (J := J)
    (S := {0} ×ˢ Icc (x / 2) y) (isPreconnected_singleton.prod isPreconnected_Icc)
    (isCompact_singleton.prod isCompact_Icc)
    (fun p hp ↦ ⟨(mem_singleton_iff.1 hp.1).ge, (half_pos hx).le.trans hp.2.1⟩)
    (p := (0, x / 2)) (q := (0, y)) ⟨rfl, ⟨le_rfl, hxy⟩⟩ ⟨rfl, ⟨hxy, le_rfl⟩⟩ hord hy
  obtain ⟨r₁, r₂⟩ := r
  obtain rfl : r₁ = 0 := h9
  by_cases h12 : r₂ = x
  · exact h11 (h12 ▸ h5)
  · exact h11 (hreg r₂ ((half_pos hx).trans_le h10.1) h12)

/-! ### The diagram near the axes -/

/-- **The phases near the two axes, for groups of large order.** See the module docstring. -/
theorem exists_axes_diagram : ∃ q₀ : ℕ, ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬HasTopologicalOrder G a b)) ∧
    ∀ b J : ℝ, 0 < b → 0 < J →
      (∀ a' : ℝ, 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ a ∈ Ioc 0 a', ∀ h ∈ Icc 0 h₀, HasOrderedLevels G L a b J h C c g) ∧
      (∀ a' a'' : ℝ, lam * b < a' → a' ≤ a'' → ∃ h₀ g : ℝ, 0 < h₀ ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          ∀ a ∈ Icc a' a'', ∀ h ∈ Icc 0 h₀, HasOneLevel G L a b J h g) ∧
      (∀ h' : ℝ, 0 < h' → h' < lam * J → ∃ a₀ C c g : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ h ∈ Ioc 0 h', ∀ a ∈ Icc 0 a₀, HasOrderedLevels G L a b J h C c g) ∧
      (∀ h' h'' : ℝ, lam * J < h' → h' ≤ h'' → ∃ a₀ g : ℝ, 0 < a₀ ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
          ∀ h ∈ Icc h' h'', ∀ a ∈ Icc 0 a₀, HasOneLevel G L a b J h g) ∧
      (∀ a : ℝ, 0 < a → (IsRegular G b J (a, 0) ↔ a ≠ lam * b)) ∧
      ∀ h : ℝ, 0 < h → (IsRegular G b J (0, h) ↔ h ≠ lam * J) := by
  obtain ⟨q₀, H⟩ := exists_badDecays
  refine ⟨max q₀ 2, fun G _ _ _ hG ↦ ?_⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 ((le_max_right _ _).trans hG)
  obtain ⟨lam, h1, h2, h3⟩ := H G ((le_max_left _ _).trans hG)
  obtain ⟨lam', h1', h3', h4'⟩ := exists_twoFieldOrder_axes (G := G)
  -- both ratios are where the topological order ends
  have hlam : lam' = lam := by
    rcases lt_trichotomy lam' lam with h | h | h
    · have h5 := (h3 ((lam' + lam) / 2) 1 (by linarith) one_pos).1 (by linarith)
      exact absurd h5 ((h3' ((lam' + lam) / 2) 1 (by linarith) one_pos).2 (by linarith))
    · exact h
    · have h5 := (h3' ((lam' + lam) / 2) 1 (by linarith) one_pos).1 (by linarith)
      exact absurd h5 ((h3 ((lam' + lam) / 2) 1 (by linarith) one_pos).2 (by linarith)).1
  subst hlam
  refine ⟨lam', h1, h2, h3', fun b J hb hJ ↦ ?_⟩
  obtain ⟨hbelow, hbelow'⟩ := h4' b J hb hJ
  have habove : ∀ a' a'' : ℝ, lam' * b < a' → a' ≤ a'' → ∃ h₀ g : ℝ, 0 < h₀ ∧ 0 < g ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ a ∈ Icc a' a'', ∀ h ∈ Icc 0 h₀, HasOneLevel G L a b J h g := fun a' a'' h4 h5 ↦ by
    have ha' : 0 < a' := (mul_pos h1 hb).trans h4
    obtain ⟨s, hs, h6⟩ := ((h3 a' b ha' hb).2 h4).2
    exact exists_oneLevel_above ha' h5 hb hJ hs h6
  have habove' : ∀ h' h'' : ℝ, lam' * J < h' → h' ≤ h'' → ∃ a₀ g : ℝ, 0 < a₀ ∧ 0 < g ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        ∀ h ∈ Icc h' h'', ∀ a ∈ Icc 0 a₀, HasOneLevel G L a b J h g := fun h' h'' h4 h5 ↦ by
    have hh' : 0 < h' := (mul_pos h1 hJ).trans h4
    obtain ⟨s, hs, h6⟩ := ((h3 h' J hh' hJ).2 h4).2
    exact exists_oneLevel_above_dual hh' h5 hb hJ hs h6
  have hreg : ∀ a : ℝ, 0 < a → a ≠ lam' * b → IsRegular G b J (a, 0) := fun a ha hne ↦ by
    rcases lt_or_gt_of_ne hne with h5 | h5
    · obtain ⟨a', h6, h7⟩ := exists_between h5
      obtain ⟨h₀, C, c, g, hh₀, -, hc, hg, L₀, h8⟩ := hbelow a' (ha.trans h6) h7
      refine ⟨C, c, g, L₀, hc, hg, ?_⟩
      filter_upwards [eventually_near_fst (half_lt_self ha) h6 hh₀] with r h9 L _ hL
      exact .inl ((h8 L hL).2 r.1 ⟨(half_pos ha).trans_le h9.1.1, h9.1.2⟩ r.2 h9.2).hasLowLevels
    · obtain ⟨a', h6, h7⟩ := exists_between h5
      obtain ⟨h₀, g, hh₀, hg, L₀, h8⟩ := habove a' (a + 1) h6 (by linarith)
      refine ⟨0, 1, g, L₀, one_pos, hg, ?_⟩
      filter_upwards [eventually_near_fst h7 (lt_add_one a) hh₀] with r h9 L _ hL
      exact .inr (h8 L hL r.1 h9.1 r.2 h9.2)
  have hreg' : ∀ h : ℝ, 0 < h → h ≠ lam' * J → IsRegular G b J (0, h) := fun h hh hne ↦ by
    rcases lt_or_gt_of_ne hne with h5 | h5
    · obtain ⟨h', h6, h7⟩ := exists_between h5
      obtain ⟨a₀, C, c, g, ha₀, -, hc, hg, L₀, h8⟩ := hbelow' h' (hh.trans h6) h7
      refine ⟨C, c, g, L₀, hc, hg, ?_⟩
      filter_upwards [eventually_near_snd (half_lt_self hh) h6 ha₀] with r h9 L _ hL
      exact .inl ((h8 L hL).2 r.2 ⟨(half_pos hh).trans_le h9.1.1, h9.1.2⟩ r.1 h9.2).hasLowLevels
    · obtain ⟨h', h6, h7⟩ := exists_between h5
      obtain ⟨a₀, g, ha₀, hg, L₀, h8⟩ := habove' h' (h + 1) h6 (by linarith)
      refine ⟨0, 1, g, L₀, one_pos, hg, ?_⟩
      filter_upwards [eventually_near_snd h7 (lt_add_one h) ha₀] with r h9 L _ hL
      exact .inr (h8 L hL r.2 h9.1 r.1 h9.2)
  refine ⟨hbelow, habove, hbelow', habove', fun a ha ↦ ⟨?_, hreg a ha⟩, fun h hh ↦
    ⟨?_, hreg' h hh⟩⟩
  · rintro h5 rfl
    obtain ⟨h₀, C, c, g, hh₀, -, hc, hg, L₀, h8⟩ := hbelow _ (half_pos ha) (half_lt_self ha)
    exact not_isRegular_fst ha ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦
      ((h8 L hL).2 _ ⟨half_pos ha, le_rfl⟩ 0 ⟨le_rfl, hh₀.le⟩).hasLowLevels⟩ hreg h5
  · rintro h5 rfl
    obtain ⟨a₀, C, c, g, ha₀, -, hc, hg, L₀, h8⟩ := hbelow' _ (half_pos hh) (half_lt_self hh)
    exact not_isRegular_snd hh ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦
      ((h8 L hL).2 _ ⟨half_pos hh, le_rfl⟩ 0 ⟨le_rfl, ha₀.le⟩).hasLowLevels⟩ hreg' h5

end LGT.AbelianFields

end
