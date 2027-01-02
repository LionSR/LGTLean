/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupLineEnds

/-!
# How long the line between confinement and the Higgs regime is

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus, for a finite group with `q` elements, abelian or not. Let `e a h` be the limit
of the lowest energy per vertex, at fixed `b, J > 0`.

* `LGT.GroupElement.mem_strongRegion_of_lt`: for `a > C √q max(b, J)` every point `(a, h)`, `h > 0`,
  is in the region of strong fields (`LGT.GroupElement.strongRegion`), which begins at
  `C max(b, J)`.
* `LGT.GroupElement.exists_line_length_of_gap`: **for `2 max(b, J) ≤ a ≤ q^(1/200) min(b, J)` the
  energy `e a` has a corner as a function of `h`**, near `h = a + (J - b)/2`; **and for
  `a > C √q max(b, J)` it has none**, if there is a uniform gap in the region of strong fields. So
  for `b = J` the line of first-order transitions reaches at least to `a = q^(1/200) b` and at most
  to `a = C √q b`.

**What is a hypothesis, and what is not proved.** The gap is a hypothesis; only the second part uses
it. Between the two bounds nothing is said: neither where the line ends, nor that the couplings
`a` with a corner form an interval. The exponent `1/200` comes from the constants of the proof and
is not the best one.
-/

open Finset Filter Topology Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open AbelianFields (linkGap)

/-- One link has a gap of at least `a / √q`, for every `h`. -/
theorem div_sqrt_le_linkGap {q a h : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    a / √q ≤ linkGap q a h := by
  have hq0 : 0 < q := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt hq0.le, div_le_iff₀ hq0, add_mul, div_mul_cancel₀ _ hq0.ne']
  have hah := mul_nonneg ha hh
  rcases le_total q 2 with h2 | h2
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) hah, mul_nonneg (sub_nonneg.2 hq) (sq_nonneg a),
      mul_nonneg hq0.le (sq_nonneg h)]
  · refine le_of_mul_le_mul_left ?_ hq0
    nlinarith [sq_nonneg (q * h - (q - 2) * a), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg a),
      sq_nonneg a]

/-- For `a > M √q` every `h > 0` is a strong field. -/
theorem mem_strongRegion_of_lt {q M a h : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M) (ha : M * √q < a)
    (hh : 0 < h) : (a, h) ∈ strongRegion q M := by
  have hsq : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have ha0 : 0 < a := (mul_nonneg hM hsq.le).trans_lt ha
  refine ⟨ha0, hh, ?_⟩
  exact ((lt_div_iff₀ hsq).2 ha).trans_le (div_sqrt_le_linkGap hq ha0.le hh.le)

/-- **The line of first-order transitions is long, and it ends**, for every finite group of large
order, abelian or not. Let `C > 0` and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite group
`G` with `q ≥ q₀` elements and all `b, J > 0` the limit `e a h` of the lowest energy per vertex has
these properties:

* for every `a` with `2 max(b, J) ≤ a ≤ q^(1/200) min(b, J)` there is one `h_c > 0` with
  `|h_c - (2a + J - b)/2| ≤ (2a + J)/√q` such that `e a` is not differentiable at `h_c`; all its
  slopes before `h_c` are at least `2 (1 - ε)` and all after it at most `2 ε`;
* if there is a gap of at least `g > 0` in the region of strong fields,
  `C max(b, J) < √((a - h)² + 4 a h / q)`, on all tori with `L ≥ 2`, then `e a` is differentiable at
  every `h > 0`, for every `a > C √q max(b, J)`. -/
theorem exists_line_length_of_gap {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → ∃ e : ℝ → ℝ → ℝ,
      (∀ a h, 0 < a → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e a h))) ∧
      (∀ a, 2 * max b J ≤ a → a ≤ (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) * min b J →
        ∃ h_c, 0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
          ¬ DifferentiableAt ℝ (e a) h_c ∧
          (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e a y - e a x) ∧
          ∀ x y, h_c < x → x < y → e a y - e a x ≤ 2 * ε * (y - x)) ∧
      ∀ g, 0 < g → (∀ p ∈ strongRegion (Fintype.card G) (C * max b J), ∀ (L : ℕ) [NeZero L],
          2 ≤ L → HasGap G L p.1 b J p.2 g) →
        ∀ a h, C * √(Fintype.card G) * max b J < a → 0 < h → DifferentiableAt ℝ (e a) h := by
  obtain ⟨q₀, hq₀⟩ := exists_confinement_higgs_rpow hε hε4
  refine ⟨q₀, fun G _ _ _ hG b J hb hJ ↦ ?_⟩
  have hbm : b ≤ max b J := le_max_left _ _
  have hJm : J ≤ max b J := le_max_right _ _
  obtain ⟨e, he⟩ := exists_energy_family G hb.le hJ
  refine ⟨e, he, fun a ha haQ ↦ ?_, fun g hg H a h ha hh ↦ ?_⟩
  · have ha0 : 0 < a := by linarith
    have hmin : min (min a b) J = min b J := by rw [min_eq_right (by linarith : b ≤ a)]
    obtain ⟨e₁, c, h1, h2, h3, h4, h5, -⟩ := hq₀ G hG a b J ha0 hb hJ (by linarith)
      (by rw [hmin]; exact max_le haQ (by linarith))
    -- the two limits agree
    have hee : ∀ h, 0 ≤ h → e₁ h = e a h := fun h hh ↦ by
      obtain ⟨E, hE⟩ := exists_states (G := G) ha0 hJ hb.le hh
      exact tendsto_nhds_unique (h1 h hh E hE) (he a h ha0 hh E hE)
    have h6 : ∀ x y, 0 ≤ x → x < y → y < c → 2 * (1 - ε) * (y - x) ≤ e a y - e a x :=
      fun x y hx hxy hy ↦ by
        rw [← hee x hx, ← hee y (hx.trans hxy.le)]
        exact h4 x y hx hxy hy
    have h7 : ∀ x y, c < x → x < y → e a y - e a x ≤ 2 * ε * (y - x) := fun x y hx hxy ↦ by
      rw [← hee x (h3.trans hx).le, ← hee y ((h3.trans hx).trans hxy).le]
      exact h5 x y hx hxy
    refine ⟨c, h3, h2, fun hd ↦ ?_, h6, h7⟩
    refine corner_not_differentiableAt (e := fun x ↦ e a x / 2) h3 hε4 (fun x y hx hxy hy ↦ ?_)
      (fun x y hx hxy ↦ ?_) (hd.div_const 2)
    · linarith [h6 x y hx hxy hy]
    · linarith [h7 x y hx hxy]
  · -- strong fields
    have hq1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    have hM : 0 ≤ C * max b J := by positivity
    have ha' : C * max b J * √(Fintype.card G) < a := by linarith
    have ha0 : 0 < a := (mul_nonneg hM (Real.sqrt_nonneg _)).trans_lt ha'
    have hpos : ∀ t, |t| < h → 0 < h + t := fun t ht ↦ by linarith [(abs_lt.1 ht).1]
    obtain ⟨e', h1⟩ := exists_hasDerivAt_energy (G := G) (a := a) (b := b) (J := J) (h := h)
      (x := 0) (y := 1) (e := fun t ↦ e a (h + t)) hg hh (L₀ := 2) (fun t ht L _ hL ↦ by
        rw [mul_zero, add_zero, mul_one]
        exact H _ (mem_strongRegion_of_lt hq1 hM ha' (hpos t ht)) L hL) fun t ht ↦ by
        rw [mul_zero, add_zero, mul_one]
        exact he a (h + t) ha0 (hpos t ht).le
    have h2 : HasDerivAt (fun x ↦ e a (h + (x - h))) e' h := by
      have h4 : HasDerivAt (fun t ↦ e a (h + t)) e' (h - h) := by rwa [sub_self]
      exact h4.comp_sub_const h h
    simp only [add_sub_cancel] at h2
    exact h2.differentiableAt

end LGT.GroupElement

end
