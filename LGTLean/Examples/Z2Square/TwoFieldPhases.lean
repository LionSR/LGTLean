/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TwoFieldDuality
import LGTLean.Examples.Z2Square.TwoFieldOrder

/-!
# The phases of the toric code in two fields

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, `b, J > 0`, on the space of all states of
the links of the `L × L` torus (`LGT.Z2.twoFieldHamiltonian`). For fixed `b` and `J` let
`LGT.Z2.orderRegion b J` be the set of the points `(κ, h)` of the plane with topological order
(`LGT.Z2.HasTwoFieldOrder`: four levels with energies within `C e^{-cL}` of each other, and a gap
above them that is uniform in `L`).

* `LGT.Z2.exists_twoFieldOrder_rectangle` — **for every `κ₀ < l b / 2` there is `h₀ > 0` with
  topological order in the whole rectangle `|κ| ≤ κ₀`, `|h| ≤ h₀`**, `l` the critical value of the
  `ℤ₂` gauge theory. This is `LGT.Z2.exists_uniformTwoFieldOrder` with `h₀` independent of `κ`.
* `LGT.Z2.exists_twoFieldPhases` — with the same `l`
  - the interior of the region contains the segments `h = 0`, `|κ| < l b / 2` and `κ = 0`,
    `|h| < l J / 2`;
  - for `√(κ² + h²) > 96 e (b + J)` there is one ground state with a gap of at least `√(κ² + h²)` on
    every torus (`LGT.Z2.HasUniqueGap`), and the point is not in the region;
  - the region does not change if the sign of `κ` or of `h` changes, and the exchange
    `(κ, h) ↦ (h, κ)` maps the region for `(b, J)` to that for `(J, b)`;
  - every connected set of parameters with a point in the region and a point in strong fields
    contains a point of the boundary of the region.

*Proof.* The constants of the estimate in one box depend on `κ` only through the box of the finite
criterion for the dual Ising model, and the criterion for `κ₀` implies that for all `κ ≤ κ₀` in the
same box. The product of all `X_e` changes the sign of `h`; with the exchange of the two fields the
sign of `κ` changes too.

**What is not proved here.** The region is that of a property of the four lowest levels. It is not
proved that the gap closes at a point of its boundary, nor that a ground-state energy is singular
there. The numbers `h₀` are not explicit and may tend to zero as `κ₀` tends to `l b / 2`. Nothing is
said about the points between the neighbourhood of the axes and the strong fields.
-/

open Set Filter

noncomputable section

namespace LGT.Z2

open GroupElement

/-! ### A rectangle -/

/-- **The estimate in one box for all `κ ≤ κ₀`**, with the same interval of the second field. -/
theorem exists_hasBoxDecay_of_criterion_uniform {κ₀ β J : ℝ} (hκ₀ : 0 ≤ κ₀) (hβ : β < 0)
    (hJ : 0 < J) (h : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∀ κ ∈ Icc 0 κ₀, HasBoxDecay κ (-(2 * β)) J h₀ := by
  obtain ⟨M, R, hM⟩ := hasFiniteCriterion_iff.1 h
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C₁, κ₁, hC₁, hκ₁, hdual⟩ := exists_dualDecayWith M R
  obtain ⟨h₁, hh₁, C₀, c₀, hC₀, hc₀, hbad⟩ := exists_rareBadShellsWith hb hJ hC₁ hκ₁
  obtain ⟨C, c, hC, hc, hosc⟩ := exists_smallOscillationWith hβ hJ h₁ M R
  obtain ⟨h₀, hh₀, -, H⟩ :=
    exists_hasBoxDecay_uniform hκ₀ hb.le hJ.le hh₁ hC₀ hc₀ hC hc 1 1
  exact ⟨h₀, hh₀, fun κ hκ ↦ H κ hκ _ (hM.mono fun m ↦ isGoodStep_mono hκ.1 hκ.2 hβ)
    (hbad κ _ hκ.1 (hdual hκ.1 hβ)) (hosc κ hκ.1)⟩

/-- **The influence of the boundary on every cell of every box**, for all `κ ≤ κ₀` with the same
constants, the same interval of the second field and the same time steps, which are infinitely
many. -/
theorem exists_cellDecayWith_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 ≤ κ₀) (hβ : β < 0)
    (hJ : 0 < J) (h : HasFiniteCriterion κ₀ β) :
    ∃ M : Set ℕ, (∃ᶠ m in atTop, m ∈ M) ∧ ∃ h₀ > 0, ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧
      ∀ κ ∈ Icc 0 κ₀, CellDecayWith C θ M κ (-(2 * β)) J h₀ := by
  obtain ⟨M, R, hM⟩ := hasFiniteCriterion_iff.1 h
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C₁, κ₁, hC₁, hκ₁, hdual⟩ := exists_dualDecayWith M R
  obtain ⟨h₁, hh₁, C₀, c₀, hC₀, hc₀, hbad⟩ := exists_rareBadShellsWith hb hJ hC₁ hκ₁
  obtain ⟨C, c, hC, hc, hosc⟩ := exists_smallOscillationWith hβ hJ h₁ M R
  obtain ⟨h₀, hh₀, -, C', θ, hC', hθ, H⟩ :=
    exists_hasCellDecay_uniform hκ₀ hb.le hJ.le hh₁ hC₀ hc₀ hC hc 1 1
  exact ⟨{m | IsGoodStep κ₀ β M R m}, hM, h₀, hh₀, C', θ, hC', hθ, fun κ hκ m hm ↦
    H κ hκ _ (hbad κ _ hκ.1 (hdual hκ.1 hβ)) (hosc κ hκ.1) m (isGoodStep_mono hκ.1 hκ.2 hβ hm)⟩

/-- Topological order is invariant under the change of sign of the second field `h`. -/
theorem HasTwoFieldOrder.neg_right {κ b J h : ℝ} (H : HasTwoFieldOrder κ b J h) :
    HasTwoFieldOrder κ b J (-h) := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := H
  exact ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ hasFourLevels_neg (H L hL)⟩

/-- Topological order is invariant under the change of sign of the first field `κ`. -/
theorem HasTwoFieldOrder.neg_left {κ b J h : ℝ} (H : HasTwoFieldOrder κ b J h) :
    HasTwoFieldOrder (-κ) b J h := H.dual.neg_right.dual

/-- **Topological order in a rectangle around the axis.** `l` is the critical value of the `ℤ₂`
gauge theory. For every `κ₀ < l b / 2` there is `h₀ > 0` such that the toric code has topological
order for all fields with `|κ| ≤ κ₀` and `|h| ≤ h₀`. -/
theorem exists_twoFieldOrder_rectangle : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ > 0, ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ → HasTwoFieldOrder κ b J h := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {κ b} hκ hb ↦ ?_, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  · have h2 := (H hκ (β := -(b / 2)) (by linarith)).1
    rw [abs_neg, abs_of_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc] at h2
    exact h2
  · have hβ : -(b / 2) < 0 := by linarith
    have hlb : 0 < l * b / 2 := by positivity
    set κ₁ := (max κ₀ 0 + l * b / 2) / 2 with hκ₁
    have h1 : max κ₀ 0 < l * b / 2 := max_lt hκ₀ hlb
    have h1' : 0 ≤ max κ₀ 0 := le_max_right _ _
    have h2 : κ₀ ≤ κ₁ := by have := le_max_left κ₀ 0; linarith
    have h3 : HasFiniteCriterion κ₁ (-(b / 2)) :=
      hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) (by linarith) hβ (by
        rw [abs_neg, abs_of_pos (by linarith)]
        linarith)
    obtain ⟨h₀, hh₀, hbox⟩ := exists_hasBoxDecay_of_criterion_uniform (by linarith) hβ hJ h3
    have hb2 : -(2 * -(b / 2)) = b := by ring
    refine ⟨h₀, hh₀, fun κ h hκ hh ↦ ?_⟩
    have key : HasTwoFieldOrder |κ| b J h := by
      have h4 := hasUniformTwoFieldOrder_of_boxDecay (abs_nonneg κ) hβ hJ hh₀.le
        (hasFiniteCriterion_mono (abs_nonneg κ) (hκ.trans h2) hβ h3)
        (hbox |κ| ⟨abs_nonneg κ, hκ.trans h2⟩)
      rw [hb2] at h4
      exact h4.hasTwoFieldOrder hh
    rcases abs_choice κ with h5 | h5
    · rwa [h5] at key
    · rw [h5] at key
      simpa using key.neg_left

/-! ### The region -/

/-- The points `(κ, h)` with topological order. -/
def orderRegion (b J : ℝ) : Set (ℝ × ℝ) := {p | HasTwoFieldOrder p.1 b J p.2}

theorem mem_orderRegion {b J : ℝ} {p : ℝ × ℝ} :
    p ∈ orderRegion b J ↔ HasTwoFieldOrder p.1 b J p.2 := Iff.rfl

/-- The exchange of the two fields. -/
theorem swap_mem_orderRegion {b J : ℝ} {p : ℝ × ℝ} :
    p.swap ∈ orderRegion J b ↔ p ∈ orderRegion b J := hasTwoFieldOrder_dual_iff

/-- Let `b, J ≥ 0`. A connected set of parameters `(κ, h)` that contains a point with topological
order and a point with `√(κ² + h²) > 96 e (b + J)` contains a boundary point of the region with
topological order. -/
theorem inter_frontier_orderRegion_nonempty {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (h1 : p ∈ orderRegion b J) (h2 : 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) :
    (S ∩ frontier (orderRegion b J)).Nonempty := by
  have hq' : q ∉ orderRegion b J := fun h3 ↦
    not_hasTwoFieldOrder_of_lt (by rwa [abs_of_nonneg hb, abs_of_nonneg hJ]) h3
  by_contra hcon
  have hmem : ∀ x ∈ S, x ∈ interior (orderRegion b J) ∨ x ∈ (closure (orderRegion b J))ᶜ :=
    fun x hx ↦ by
      by_contra h3
      rw [not_or, mem_compl_iff, not_not] at h3
      exact hcon ⟨x, hx, h3.2, h3.1⟩
  obtain ⟨x, -, hx, hx'⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hmem
    ⟨p, hp, (hmem p hp).resolve_right fun h3 ↦ h3 (subset_closure h1)⟩
    ⟨q, hq, (hmem q hq).resolve_left fun h3 ↦ hq' (interior_subset h3)⟩
  exact hx' (subset_closure (interior_subset hx))

/-- **The phases of the toric code in two fields.** There is a number `l > 0`, for which the `ℤ₂`
gauge theory has topological order if and only if `κ < l b / 2`, such that for all `b, J > 0`: the
interior of the region with topological order contains the segments `h = 0`, `|κ| < l b / 2` and
`κ = 0`, `|h| < l J / 2`; for `√(κ² + h²) > 96 e (b + J)` there is one ground state with a gap at
least `√(κ² + h²)` on every torus, and no topological order; the region is invariant under
`κ ↦ -κ` and `h ↦ -h`, and `(κ, h) ↦ (h, κ)` maps it to the region for `(J, b)`; and every
connected set with points in the region and in strong fields meets the boundary of the region. -/
theorem exists_twoFieldPhases : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J : ℝ}, 0 < b → 0 < J →
      Ioo (-(l * b / 2)) (l * b / 2) ×ˢ {0} ⊆ interior (orderRegion b J) ∧
      {0} ×ˢ Ioo (-(l * J / 2)) (l * J / 2) ⊆ interior (orderRegion b J) ∧
      (∀ p : ℝ × ℝ, 96 * Real.exp 1 * (b + J) < √(p.1 ^ 2 + p.2 ^ 2) →
        HasUniqueGap p.1 b J p.2 (√(p.1 ^ 2 + p.2 ^ 2)) ∧ p ∉ orderRegion b J) ∧
      (∀ κ h : ℝ, ((-κ, h) ∈ orderRegion b J ↔ (κ, h) ∈ orderRegion b J) ∧
        ((κ, -h) ∈ orderRegion b J ↔ (κ, h) ∈ orderRegion b J) ∧
        ((h, κ) ∈ orderRegion J b ↔ (κ, h) ∈ orderRegion b J)) ∧
      ∀ S : Set (ℝ × ℝ), IsPreconnected S → (S ∩ orderRegion b J).Nonempty →
        (∃ q ∈ S, 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) →
          (S ∩ frontier (orderRegion b J)).Nonempty := by
  obtain ⟨l, hl, h1, h2⟩ := exists_twoFieldOrder_rectangle
  -- a point of an axis has a rectangle around it
  have key : ∀ {b J κ : ℝ}, 0 < b → 0 < J → |κ| < l * b / 2 → ∃ r > 0, ∃ h₀ > 0, |κ| < r ∧
      ∀ x y : ℝ, |x| < r → |y| < h₀ → HasTwoFieldOrder x b J y := fun {b J κ} hb hJ hκ ↦ by
    have := abs_nonneg κ
    obtain ⟨h₀, hh₀, h3⟩ := h2 (κ₀ := (|κ| + l * b / 2) / 2) hb hJ (by linarith)
    exact ⟨(|κ| + l * b / 2) / 2, by linarith, h₀, hh₀, by linarith,
      fun x y hx hy ↦ h3 x y hx.le hy.le⟩
  have hopen : ∀ r s : ℝ, IsOpen {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < s} := fun r s ↦
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨l, hl, h1, fun {b J} hb hJ ↦ ⟨?_, ?_, fun p hp ↦ ?_, fun κ h ↦
    ⟨⟨fun h3 ↦ ?_, fun h3 ↦ HasTwoFieldOrder.neg_left h3⟩,
      ⟨fun h3 ↦ ?_, fun h3 ↦ HasTwoFieldOrder.neg_right h3⟩, hasTwoFieldOrder_dual_iff⟩,
    fun S hS ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ ↦
      inter_frontier_orderRegion_nonempty hb.le hJ.le hS hp hq hp' hq'⟩⟩
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : h = 0 := h5
    obtain ⟨r, -, h₀, hh₀, hr, h6⟩ := key hb hJ (abs_lt.2 h4)
    exact mem_interior.2 ⟨{p | |p.1| < r ∧ |p.2| < h₀},
      fun p hp ↦ h6 p.1 p.2 hp.1 hp.2, hopen r h₀, hr, by simpa using hh₀⟩
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : κ = 0 := h4
    obtain ⟨r, -, h₀, hh₀, hr, h6⟩ := key hJ hb (abs_lt.2 h5)
    exact mem_interior.2 ⟨{p | |p.1| < h₀ ∧ |p.2| < r},
      fun p hp ↦ (h6 p.2 p.1 hp.2 hp.1).dual, hopen h₀ r,
      by simpa using hh₀, hr⟩
  · have h4 : 96 * Real.exp 1 * (|b| + |J|) < √(p.1 ^ 2 + p.2 ^ 2) := by
      rwa [abs_of_pos hb, abs_of_pos hJ]
    exact ⟨hasUniqueGap_of_lt h4, not_hasTwoFieldOrder_of_lt h4⟩
  · simpa [mem_orderRegion] using HasTwoFieldOrder.neg_left h3
  · simpa [mem_orderRegion] using HasTwoFieldOrder.neg_right h3

end LGT.Z2

end
