/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldExponential

/-!
# The transition on a finite torus: one crossing, rounded on the scale `1 / L²`

The theory in two fields of a finite group of large order on the `L × L` torus, `L = 2 ℓ`, with
`V = L²`. Let `h_L` be a field at which the two parts of the configurations of the links, with at
most half of the links equal to one and with more than half, have the same lowest energy.

* `LGT.GroupElement.low_part_trial`, `LGT.GroupElement.high_part_trial`: a part that has half of the
  weight in the ground state at the field `h` gives a trial state at another field, whose energy
  changes with the slope of this regime.
* `LGT.GroupElement.hasGap_of_far`: **one ground state with a gap `g`, if `|h - h_L| ≥ 64 g / L²`.**
* `LGT.GroupElement.exists_rounded_transition`: **for a group of large order and every large even
  `L` there is a field `h_L`, which tends to `h_c`, such that there is one ground state with the gap
  `s / (2 ^ 22 K)` for all `h ≥ 0` with `|h - h_L| ≥ s / (2 ^ 16 K L²)`, and two levels at `h_L`
  that are exponentially close.** The size from which this holds does not depend on `h`.

The couplings satisfy `s ≤ a, b, J`, `a, J ≤ K s` and `s ≤ K (2 a - b)`, and the order of the group
is at least a number that depends on `K` only. For `b > 2 a` the regime at small `h` is another one.
The field `h_c` is the corner of the energy per vertex, which is a part of the statement.

*Proof of the gap.* Take the field `h'` in the middle between `h_L` and `h`. If the ground state at
`h'` had half of its weight in the wrong part, then the energies of the two parts at `h_L` could not
be equal, since they change with slopes that differ by nearly `L²`. So the trial state from `h'`
shows that the energy between `h'` and `h` has the slope of one regime, and
`LGT.GroupElement.hasGap_of_slope` applies.
-/

open Finset Filter Topology Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells CutLevels

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L] {a b J : ℝ}

/-! ### Trial states -/

open scoped Classical in
/-- **A trial state at another field** from a part with half of the weight. -/
theorem trial_ge {h h' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hL : 4 ≤ L)
    {l w : ℝ} {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2 ≤
      w * ∑ g, Ω g ^ 2) {A : Set (LinkConf G L)}
    (hA : A = {g | oneCard g ≤ L ^ 2} ∨ A = {g | ¬ oneCard g ≤ L ^ 2})
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ A, Ω g ^ 2) :
    (l - linkConstant L a b J h * w) * ∑ g with g ∈ A, Ω g ^ 2 +
      (h' - h) * ∑ g with g ∈ A, (oneCard g : ℝ) * Ω g ^ 2 ≤
        cutTop (linkMatrix G L a b J h') A * ∑ g with g ∈ A, Ω g ^ 2 := by
  have hV : 16 ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
  have hR : 0 ≤ linkConstant L a b J h := by rw [linkConstant_eq]; positivity
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp only [h, Set.mem_empty_iff_false, filter_false, sum_empty, mul_zero] at hhalf
    linarith
  have h1 := form_cut_ge linkMatrix_symm (fun x y ↦ eventMatrix_nonneg ha hb hJ hh x y) hl
    (sum_linkMatrix_le hb hh) A
      {g | L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2}
      (fun x hx y hy hne ↦ by
        have h1 := oneCard_le_of_ne_zero hne
        have h2 := oneCard_le_of_ne_zero (linkMatrix_symm x y ▸ hne)
        rcases hA with rfl | rfl <;> simp only [Set.mem_ofPred_eq, not_not] at hx hy ⊢ <;>
          constructor <;> constructor <;> omega)
  have h2 := form_le (linkMatrix G L a b J h') hne (u := fun x ↦ if x ∈ A then Ω x else 0)
    fun x hx ↦ ite_eq_right hx
  have h3 := form_diagonal (fun h ↦ linkMatrix G L a b J h) (d := fun g ↦ (oneCard g : ℝ))
    (fun s t x y ↦ linkMatrix_field s t x y) h' h fun x ↦ if x ∈ A then Ω x else 0
  have h4 : ∀ c : LinkConf G L → ℝ, ∑ x, c x * (if x ∈ A then Ω x else 0) ^ 2 =
      ∑ g with g ∈ A, c g * Ω g ^ 2 := fun c ↦ by
    rw [sum_filter]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have h5 := h4 fun _ ↦ 1
  simp only [one_mul] at h5
  rw [h4] at h3
  rw [h5] at h2
  have hw0 : 0 ≤ w := by
    by_contra h
    have h4 := mul_neg_of_neg_of_pos (not_le.1 h) hN
    have h5 : 0 ≤ ∑ g with L ^ 2 ≤ 64 * oneCard g ∧
      64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2 := sum_nonneg fun x _ ↦ sq_nonneg _
    linarith
  have h6 := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hhalf hw0))
    (by linarith : 0 ≤ linkConstant L a b J h / 2)
  simp only [Set.mem_ofPred_eq] at h1
  have h7 : form (linkMatrix G L a b J h') (fun x ↦ if x ∈ A then Ω x else 0) =
      form (linkMatrix G L a b J h) (fun x ↦ if x ∈ A then Ω x else 0) +
        (h' - h) * ∑ g with g ∈ A, (oneCard g : ℝ) * Ω g ^ 2 := h3
  rw [h7] at h2
  linarith

open scoped Classical in
/-- **A trial state with few links equal to one**, at a smaller field. -/
theorem low_part_trial {h h' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hL : 4 ≤ L) (hle : h' ≤ h) {l w : ℝ} {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2 ≤
      w * ∑ g, Ω g ^ 2) (hw1 : w ≤ 1 / 500)
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2) :
    l - linkConstant L a b J h * w - (h - h') * (L ^ 2 / 40) ≤
      cutTop (linkMatrix G L a b J h') {g | oneCard g ≤ L ^ 2} := by
  have h1 : (l - linkConstant L a b J h * w) *
        ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 +
      (h' - h) * ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 ≤
        cutTop (linkMatrix G L a b J h') {g : LinkConf G L | oneCard g ≤ L ^ 2} *
          ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 := by
    convert trial_ge (h' := h') ha hb hJ hh hL hΩ hl hw (.inl rfl) (by convert hhalf)
  set μ := ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, Ω g ^ 2 with hμ
  set W := ∑ g with L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2
    with hWd
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hμ0 : 0 < μ := by linarith
  have hV := sq_L_pos (L := L)
  have h2 : ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 ≤
      L ^ 2 / 64 * μ + L ^ 2 * W := by
    rw [hμ, hWd, mul_sum, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have hs := sq_nonneg (Ω g)
    by_cases h3 : oneCard g ≤ L ^ 2
    · rw [ite_eq_left (show g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2} from h3),
        ite_eq_left (show g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2} from h3)]
      have h3' : (oneCard g : ℝ) ≤ L ^ 2 := by exact_mod_cast h3
      split_ifs with h4
      · nlinarith [mul_le_mul_of_nonneg_right h3' hs, mul_nonneg hV.le hs]
      · have h5 : 64 * oneCard g ≤ L ^ 2 := by
          by_contra h6
          exact h4 ⟨by omega, by omega⟩
        have h5' : (64 * oneCard g : ℝ) ≤ L ^ 2 := by exact_mod_cast h5
        nlinarith [mul_le_mul_of_nonneg_right h5' hs]
    · rw [ite_eq_right (show g ∉ {g : LinkConf G L | oneCard g ≤ L ^ 2} from h3),
        ite_eq_right (show g ∉ {g : LinkConf G L | oneCard g ≤ L ^ 2} from h3), zero_add]
      split_ifs <;> positivity
  have h3 : W ≤ 1 / 250 * μ := by
    have h4 := mul_le_mul_of_nonneg_right hw1 hN.le
    linarith
  have h4 : ∑ g with g ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 ≤
      L ^ 2 / 40 * μ := by
    have h5 := mul_le_mul_of_nonneg_left h3 hV.le
    have h6 := mul_nonneg hV.le hμ0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hle)
  refine le_of_mul_le_mul_right ?_ hμ0
  linarith

open scoped Classical in
/-- **A trial state with most links equal to one**, at a larger field. -/
theorem high_part_trial {h h' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hL : 4 ≤ L) (hle : h ≤ h') {l w : ℝ} {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    (hw : ∑ g with L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2 ≤
      w * ∑ g, Ω g ^ 2) (hw1 : w ≤ 1 / 500)
    (hhalf : ∑ g, Ω g ^ 2 ≤ 2 * ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2) :
    l - linkConstant L a b J h * w + (h' - h) * (2 * L ^ 2 - L ^ 2 / 40) ≤
      cutTop (linkMatrix G L a b J h') {g | ¬ oneCard g ≤ L ^ 2} := by
  have h1 : (l - linkConstant L a b J h * w) *
        ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 +
      (h' - h) * ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 ≤
        cutTop (linkMatrix G L a b J h') {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2} *
          ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 := by
    convert trial_ge (h' := h') ha hb hJ hh hL hΩ hl hw (.inr rfl) (by convert hhalf)
  set μ := ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, Ω g ^ 2 with hμ
  set W := ∑ g with L ^ 2 ≤ 64 * oneCard g ∧ 64 * oneCard g + L ^ 2 ≤ 2 * 64 * L ^ 2, Ω g ^ 2
    with hWd
  have hN : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
  have hμ0 : 0 < μ := by linarith
  have hV := sq_L_pos (L := L)
  have h2 : (2 * L ^ 2 - L ^ 2 / 64) * μ ≤
      ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 +
        2 * L ^ 2 * W := by
    rw [hμ, hWd, mul_sum, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have hs := sq_nonneg (Ω g)
    have hVs := mul_nonneg hV.le hs
    by_cases h3 : ¬ oneCard g ≤ L ^ 2
    · rw [ite_eq_left (show g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2} from h3),
        ite_eq_left (show g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2} from h3)]
      split_ifs with h4
      · have h5 : 0 ≤ (oneCard g : ℝ) * Ω g ^ 2 := by positivity
        linarith
      · have h5 : 2 * 64 * L ^ 2 ≤ 64 * oneCard g + L ^ 2 := by
          by_contra h6
          exact h4 ⟨by omega, by omega⟩
        have h5' : (2 * 64 * L ^ 2 : ℝ) ≤ 64 * oneCard g + L ^ 2 := by exact_mod_cast h5
        have h6 := mul_le_mul_of_nonneg_right h5' hs
        linarith
    · rw [ite_eq_right (show g ∉ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2} from h3),
        ite_eq_right (show g ∉ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2} from h3), zero_add]
      split_ifs <;> positivity
  have h3 : W ≤ 1 / 250 * μ := by
    have h4 := mul_le_mul_of_nonneg_right hw1 hN.le
    linarith
  have h4 : (2 * L ^ 2 - L ^ 2 / 40) * μ ≤
      ∑ g with g ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}, (oneCard g : ℝ) * Ω g ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left h3 hV.le
    have h6 := mul_nonneg hV.le hμ0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hle)
  refine le_of_mul_le_mul_right ?_ hμ0
  linarith

/-! ### The slopes of the two parts -/

/-- With few links equal to one the energy changes at least with the slope `L²`. -/
theorem cutTop_low_le [Nontrivial G] {h h' : ℝ} (hle : h ≤ h') :
    cutTop (linkMatrix G L a b J h') {g | oneCard g ≤ L ^ 2} ≤
      cutTop (linkMatrix G L a b J h) {g | oneCard g ≤ L ^ 2} + (h' - h) * L ^ 2 := by
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (linkMatrix G L a b J h') (nonempty_low (G := G) (L := L))
  obtain ⟨-, -, -, h2⟩ := exists_cutTop (linkMatrix G L a b J h) (nonempty_low (G := G) (L := L))
  have h3 := form_diagonal (fun h ↦ linkMatrix G L a b J h) (d := fun g ↦ (oneCard g : ℝ))
    (fun s t x y ↦ linkMatrix_field s t x y) h' h u
  rw [← h1]
  refine (le_of_eq h3).trans (add_le_add (h2 u hu)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hle)))
  calc _ ≤ ∑ x, (L : ℝ) ^ 2 * u x ^ 2 := sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ {g : LinkConf G L | oneCard g ≤ L ^ 2}
        · have h4 : oneCard x ≤ L ^ 2 := hx
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (sq_nonneg _)
        · simp [hu.2 x hx]
    _ = _ := by rw [← mul_sum, hu.1, mul_one]

/-- With most links equal to one it changes at most with this slope. -/
theorem le_cutTop_high {h h' : ℝ} (hle : h ≤ h') :
    cutTop (linkMatrix G L a b J h) {g | ¬ oneCard g ≤ L ^ 2} + (h' - h) * L ^ 2 ≤
      cutTop (linkMatrix G L a b J h') {g | ¬ oneCard g ≤ L ^ 2} := by
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (linkMatrix G L a b J h) (nonempty_high (G := G) (L := L))
  obtain ⟨-, -, -, h2⟩ := exists_cutTop (linkMatrix G L a b J h') (nonempty_high (G := G) (L := L))
  have h3 := form_diagonal (fun h ↦ linkMatrix G L a b J h) (d := fun g ↦ (oneCard g : ℝ))
    (fun s t x y ↦ linkMatrix_field s t x y) h' h u
  rw [← h1]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hle)) _)
    ((le_of_eq h3.symm).trans (h2 u hu))
  calc (L : ℝ) ^ 2 = ∑ x, (L : ℝ) ^ 2 * u x ^ 2 := by rw [← mul_sum, hu.1, mul_one]
    _ ≤ _ := sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ {g : LinkConf G L | ¬ oneCard g ≤ L ^ 2}
        · have h4 : ¬ oneCard x ≤ L ^ 2 := hx
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (not_le.1 h4).le) (sq_nonneg _)
        · simp [hu.2 x hx]

/-- The largest mean in a part is at most the largest eigenvalue. -/
theorem cutTop_le_top (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {h : ℝ} (hh : 0 ≤ h) {l : ℝ}
    {Ω : LinkConf G L → ℝ} (hΩ : ∀ g, 0 < Ω g) (hl : linkMatrix G L a b J h *ᵥ Ω = l • Ω)
    {A : Set (LinkConf G L)} (hA : A.Nonempty) : cutTop (linkMatrix G L a b J h) A ≤ l := by
  obtain ⟨u, hu, h1, -⟩ := exists_cutTop (linkMatrix G L a b J h) hA
  have h2 := LevelCount.sum_mul_mulVec_le (isHermitian_eventMatrix (Λ := squareTorus L)
    (plaq := squareTorusPlaquettes L)) (fun x y _ ↦ eventMatrix_nonneg ha hb hJ hh x y) hΩ hl u
  rw [hu.1, mul_one] at h2
  exact h1 ▸ h2

/-! ### The gap -/

/-- **One ground state with a gap, if the field is not too near to the crossing.** `w` bounds the
weight of the intermediate densities at the field `h'` in the middle. -/
theorem hasGap_of_far [Nontrivial G] {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) {t τ M v g w h h₀ : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) (hh₀ : 0 ≤ h₀)
    (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (horder : τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2)) (hg : 0 < g) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (htv : 18 / t ≤ v ^ 81) (hv2 : 8829 ^ 16 * v ^ 12 ≤ Real.exp (-(16 * (g * τ))))
    (ht2 : 2 ^ 32 * (18 / t) ≤ Real.exp (-(16 * (g * τ))))
    (hw : w = 3 * (2 * (ℓ : ℝ)) ^ 2 * Real.exp (-(ℓ / 128))) (hw1 : w ≤ 1 / 500)
    (hcost : linkConstant (2 * ℓ) a b J ((h + h₀) / 2) * w ≤ g / 5)
    (hcut : cutTop (linkMatrix G (2 * ℓ) a b J h₀) {g | oneCard g ≤ (2 * ℓ) ^ 2} =
      cutTop (linkMatrix G (2 * ℓ) a b J h₀) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2})
    (hfar : 64 * g ≤ |h - h₀| * (2 * (ℓ : ℝ)) ^ 2) : HasGap G (2 * ℓ) a b J h g := by
  classical
  set h' := (h + h₀) / 2 with hh'd
  have hh' : 0 ≤ h' := by positivity
  have key : ∀ h, 0 ≤ h → ∃ (l : ℝ) (Ω : LinkConf G (2 * ℓ) → ℝ), (∀ g, 0 < Ω g) ∧
      linkMatrix G (2 * ℓ) a b J h *ᵥ Ω = l • Ω := fun h hh ↦
    exists_pos_eigenvector (Λ := squareTorus (2 * ℓ)) (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb
      hJ.le hh
  obtain ⟨l, Ω, hΩ, hl⟩ := key h hh
  obtain ⟨l', Ω', hΩ', hl'⟩ := key h' hh'
  have hsmall : 2 ^ 14 * ((64 : ℕ) : ℝ) * (18 / t) ≤ 1 := by
    have h1 : Real.exp (-(16 * (g * τ))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_pos hg hτ; linarith)
    have h2 : 0 < 18 / t := by have := one_pos.trans_le H.one_le; positivity
    push_cast
    linarith
  have h1 := window_le_of (N := 64) hτ ha hJ hh' H (eventually_hasEnergy_two (by positivity)
    (by positivity) (by positivity) horder) (by norm_num) hsmall hΩ' hl'
  have hw' : ∑ g with (2 * ℓ) ^ 2 ≤ 64 * oneCard g ∧
      64 * oneCard g + (2 * ℓ) ^ 2 ≤ 2 * 64 * (2 * ℓ) ^ 2, Ω' g ^ 2 ≤ w * ∑ g, Ω' g ^ 2 := by
    rw [hw, show (ℓ : ℝ) / 128 = ℓ / (2 * ((64 : ℕ) : ℝ)) by norm_num]
    convert h1 <;> (unfold oneCard; congr)
  have hV : (0 : ℝ) < (2 * ℓ) ^ 2 := by
    have : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
    positivity
  have hcast : (((2 * ℓ : ℕ) : ℝ)) ^ 2 = (2 * (ℓ : ℝ)) ^ 2 := by push_cast; rfl
  have hL : 4 ≤ 2 * ℓ := by omega
  have hC : ∀ x y, linkConstant (2 * ℓ) a b J x - linkConstant (2 * ℓ) a b J y =
      2 * (x - y) * (2 * (ℓ : ℝ)) ^ 2 := fun x y ↦ by
    rw [linkConstant_eq, linkConstant_eq, hcast]
    ring
  have low := isLowest_realState ha.le hb hJ.le hh hΩ hl
  have low' := isLowest_realState ha.le hb hJ.le hh' hΩ' hl'
  have top := fun {A} ↦ cutTop_le_top (A := A) ha.le hb hJ.le hh hΩ hl
  have top' := fun {A} ↦ cutTop_le_top (A := A) ha.le hb hJ.le hh' hΩ' hl'
  rcases le_total h₀ h with hle | hle
  · -- most links are equal to one
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at hfar
    have h2 : h - h' = (h - h₀) / 2 := by rw [hh'd]; ring
    have h3 : h' - h₀ = (h - h₀) / 2 := by rw [hh'd]; ring
    have h4 : h₀ ≤ h' := by linarith
    have h5 : h' ≤ h := by linarith
    have hhalf := (half_or_half Ω').resolve_left fun hbad ↦ by
      have h6 := low_part_trial ha.le hb hJ.le hh' hL h4 hΩ' hl' hw' hw1 (by convert hbad)
      have h7 := le_cutTop_high (G := G) (L := 2 * ℓ) (a := a) (b := b) (J := J) h4
      have h8 := top' (nonempty_high (G := G) (L := 2 * ℓ))
      rw [hcast, h3] at h6 h7
      linarith
    have h6 := high_part_trial ha.le hb hJ.le hh' hL h5 hΩ' hl' hw' hw1 (by convert hhalf)
    have h7 := top (nonempty_high (G := G) (L := 2 * ℓ))
    rw [hcast, h2] at h6
    have h8 : h + (bif false then (h - h₀) / 2 else -((h - h₀) / 2)) = h' := by
      simp only [Bool.cond_false]
      linarith
    refine hasGap_of_slope (E₁ := linkConstant (2 * ℓ) a b J h' - l') (f' := realState Ω') hτ ha hb
      hJ hh H horder hg hv hv1 htv hv2 ht2 (lam := (h - h₀) / 2) (by linarith) false
      (by rw [h8]; exact hh') (by linarith) low (by rw [h8]; exact low') ?_
    have h9 := hC h h'
    rw [h2] at h9
    simp only [Bool.cond_false]
    linarith
  · -- few links are equal to one
    rw [abs_of_nonpos (sub_nonpos.2 hle)] at hfar
    have h2 : h' - h = (h₀ - h) / 2 := by rw [hh'd]; ring
    have h3 : h₀ - h' = (h₀ - h) / 2 := by rw [hh'd]; ring
    have h4 : h' ≤ h₀ := by linarith
    have h5 : h ≤ h' := by linarith
    have hhalf := (half_or_half Ω').resolve_right fun hbad ↦ by
      have h6 := high_part_trial ha.le hb hJ.le hh' hL h4 hΩ' hl' hw' hw1 (by convert hbad)
      have h7 := cutTop_low_le (G := G) (L := 2 * ℓ) (a := a) (b := b) (J := J) h4
      have h8 := top' (nonempty_low (G := G) (L := 2 * ℓ))
      rw [hcast, h3] at h6 h7
      linarith
    have h6 := low_part_trial ha.le hb hJ.le hh' hL h5 hΩ' hl' hw' hw1 (by convert hhalf)
    have h7 := top (nonempty_low (G := G) (L := 2 * ℓ))
    rw [hcast, h2] at h6
    have h8 : h + (bif true then (h₀ - h) / 2 else -((h₀ - h) / 2)) = h' := by
      simp only [Bool.cond_true]
      linarith
    refine hasGap_of_slope (E₁ := linkConstant (2 * ℓ) a b J h' - l') (f' := realState Ω') hτ ha hb
      hJ hh H horder hg hv hv1 htv hv2 ht2 (lam := (h₀ - h) / 2) (by linarith) true
      (by rw [h8]; exact hh') (by linarith) low (by rw [h8]; exact low') ?_
    have h9 := hC h' h
    rw [h2] at h9
    simp only [Bool.cond_true]
    linarith

end Torus

/-- A smaller gap. -/
theorem HasGap.mono {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
    {a b J h g g' : ℝ} (H : HasGap G L a b J h g) (hg : g' ≤ g) : HasGap G L a b J h g' := by
  obtain ⟨E₀, f, hf, h1⟩ := H
  refine ⟨E₀, f, hf, fun f' hf' ↦ le_trans ?_ (h1 f' hf')⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- The weight of the intermediate densities vanishes for a large torus. -/
theorem tendsto_window : Tendsto (fun ℓ : ℕ ↦ (2 * (ℓ : ℝ)) ^ 2 *
    (3 * (2 * (ℓ : ℝ)) ^ 2 * Real.exp (-(ℓ / 128)))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 128))
  have h2 := h1.const_mul (48 * 128 ^ 4)
  rw [mul_zero] at h2
  refine h2.congr fun ℓ ↦ ?_
  simp only [Function.comp_apply]
  ring

/-- **The fields far from the transition**, where `LGT.GroupElement.exists_gap` is enough. -/
theorem hasGap_far_field {G : Type*} [Group G] [Fintype G] [DecidableEq G] {K : ℝ} (hK : 1 ≤ K)
    (hq : ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
      s ≤ K * (2 * a - b) → ∀ h : ℝ, 0 ≤ h →
      s / (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) ≤ |h - (2 * a + J - b) / 2| →
      ∀ (ℓ : ℕ) [NeZero ℓ],
        HasGap G (2 * ℓ) a b J h (min (s / K) |h - (2 * a + J - b) / 2| / 2 ^ 17))
    {s a b J h_c h : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hsb : s ≤ b) (hsJ : s ≤ J) (haK : a ≤ K * s)
    (hJK : J ≤ K * s) (hab : s ≤ K * (2 * a - b)) (h7 : 6 * K ≤ √(Fintype.card G : ℝ))
    (h8 : 2 ≤ (Fintype.card G : ℝ) ^ (1 / 200 : ℝ))
    (hc1 : |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G))
    (hbig : h_c + 2 * s ≤ h) (hh : 0 ≤ h) {ℓ : ℕ} [NeZero ℓ] :
    HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K)) := by
  have hK0 : 0 < K := by linarith
  have h9 : (2 * a + J) / √(Fintype.card G : ℝ) ≤ s / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h10 : s ≤ h - (2 * a + J - b) / 2 := by
    have := (abs_le.1 (hc1.trans h9)).1
    linarith
  refine (hq s a b J hs hsa hsb hsJ haK hJK hab h hh ?_ ℓ).mono ?_
  · rw [abs_of_nonneg (by linarith)]
    refine le_trans ?_ h10
    exact div_le_self hs.le (by linarith)
  · have h11 : s / K ≤ min (s / K) |h - (2 * a + J - b) / 2| := by
      refine le_min le_rfl ?_
      rw [abs_of_nonneg (by linarith)]
      exact (div_le_self hs.le hK).trans h10
    calc s / (2 ^ 22 * K) = s / K / 2 ^ 22 := by field_simp
      _ ≤ s / K / 2 ^ 17 := by gcongr <;> norm_num
      _ ≤ _ := by gcongr

/-- The rate of the gap for slabs of the length `16 K log q / s`. -/
theorem rpow_eq_exp {K s q : ℝ} (hK0 : 0 < K) (hs : 0 < s) (hq : 1 < q) :
    q ^ (-(1 / 16384) : ℝ) =
      Real.exp (-(16 * (s / (2 ^ 22 * K) * (16 * K * Real.log q / s)))) := by
  rw [Real.rpow_def_of_pos (one_pos.trans hq)]
  congr 1
  field_simp
  ring

/-- **The crossing on a finite torus**, with the energies of the two parts. -/
theorem exists_rounded_levels {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) ∧
      0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - h_c| < δ ∧
        (∀ h : ℝ, 0 ≤ h → s / (2 ^ 16 * K * (2 * ℓ) ^ 2) ≤ |h - h_L| →
          HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
        cutTop (linkMatrix G (2 * ℓ) a b J h_L) {g | oneCard g ≤ (2 * ℓ) ^ 2} =
          cutTop (linkMatrix G (2 * ℓ) a b J h_L) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2} ∧
        ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
          IsLowest a b J h_L E₀ f ∧
          linkConstant (2 * ℓ) a b J h_L -
            cutTop (linkMatrix G (2 * ℓ) a b J h_L) {g | oneCard g ≤ (2 * ℓ) ^ 2} ≤
              E₀ + cutCost ℓ a b J h_L ∧
          (∃ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            Module.finrank ℂ W = 2 ∧
            ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f⟫_ℂ ≤
              (E₀ + 6 * (2 * a + b + J + 2 * h_L) * (2 * ℓ) ^ 4 * Real.exp (-(2 * ℓ / 16))) *
                ‖f‖ ^ 2) ∧
          ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f⟫_ℂ <
              (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2 := by
  obtain ⟨q₁, hq₁⟩ := exists_order_one_level hK
  obtain ⟨q₂, hq₂⟩ := exists_crossing_levels hK
  obtain ⟨q₃, hq₃⟩ := exists_gap hK
  have h0 : ∀ᶠ q : ℕ in atTop, 6 * K ≤ √(q : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  have h0' : ∀ᶠ q : ℕ in atTop, 2 ≤ (q : ℝ) ^ (1 / 200 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _)
  obtain ⟨q₄, hq₄⟩ := eventually_atTop.1 (h0.and h0')
  refine ⟨max (max q₁ q₂) (max q₃ q₄), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  simp only [max_le_iff] at hG
  obtain ⟨⟨hG1, hG2⟩, hG3, hG4⟩ := hG
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hq₁ _ hG1
  obtain ⟨h7, h8⟩ := hq₄ _ hG4
  obtain ⟨e, h_c, he, hj1, hj2, hc0, hc1, -, hc2⟩ := hq₂ G hG2 s a b J hs hsa hsb hsJ haK hJK hab
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by exact_mod_cast h1)
  refine ⟨e, h_c, he, hj1, hj2, hc0, hc1, fun δ hδ ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := hc2 (min δ s) (lt_min hδ hs)
  set g := s / (2 ^ 22 * K) with hg
  have hg0 : 0 < g := by positivity
  -- the cost of a cut for all fields up to `h_c + 2 s`
  set R := 2 * a + b + J + 2 * (h_c + 2 * s) with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (tendsto_window.eventually
    (gt_mem_nhds (lt_min (by positivity : 0 < g / (5 * R)) (by norm_num : (0 : ℝ) < 1 / 500))))
  refine ⟨max L₁ (max (2 * ℓ₀) 4), fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ1, hℓ2, hℓ3⟩ := hℓ
  obtain ⟨h_L, hL0, hLc, hcut, hlev⟩ := hL₁ ℓ hℓ1
  refine ⟨h_L, hL0, hLc.trans_le (min_le_left _ _), fun h hh hfar ↦ ?_, hcut, hlev⟩
  have hLs := abs_lt.1 (hLc.trans_le (min_le_right _ _))
  have hw := lt_min_iff.1 (hℓ₀ ℓ (by omega))
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 2 ≤ ℓ)
  have hV : (1 : ℝ) ≤ (2 * ℓ) ^ 2 := by nlinarith
  set w := 3 * (2 * (ℓ : ℝ)) ^ 2 * Real.exp (-(ℓ / 128)) with hwd
  have hw0 : 0 ≤ w := by positivity
  by_cases hbig : h_c + 2 * s ≤ h
  · exact hasGap_far_field hK (hq₃ G hG3) hs hsa hsb hsJ haK hJK hab h7 h8 hc1 hbig hh
  push Not at hbig
  have hτ : 0 < 16 * K * Real.log (Fintype.card G) / s := by
    have := Real.log_pos h1
    positivity
  obtain ⟨H, horder⟩ := isLarge_scale hK h1 h2 hs hsa hsb hsJ haK hJK hab rfl
  have hexp := rpow_eq_exp hK0 hs h1
  rw [← hg] at hexp
  rw [hexp] at h5 h6
  refine hasGap_of_far (by omega) hτ ha hb.le hJ hh hL0 H horder hg0 (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)) h4 h5 h6 hwd ?_ ?_ hcut ?_
  · exact (le_mul_of_one_le_left hw0 hV).trans hw.2.le
  · rw [linkConstant_eq]
    push_cast
    have h9 : 2 * a + b + J + 2 * ((h + h_L) / 2) ≤ R := by rw [hR]; linarith
    have h10 : (2 * (ℓ : ℝ)) ^ 2 * w ≤ g / (5 * R) := hw.1.le
    calc _ = (2 * a + b + J + 2 * ((h + h_L) / 2)) * ((2 * (ℓ : ℝ)) ^ 2 * w) := by ring
      _ ≤ R * (g / (5 * R)) := mul_le_mul h9 h10 (by positivity) hR0.le
      _ = _ := by field_simp
  · rw [div_le_iff₀ (by positivity)] at hfar
    have h9 : 64 * g = s / (2 ^ 16 * K) := by
      rw [hg]
      field_simp
      norm_num
    rw [h9, div_le_iff₀ (by positivity)]
    linarith

/-- **The transition on a finite torus.** `h_c` is the corner of the energy per vertex `e`. For
every large even `L` there is a field `h_L`, near `h_c`, such that the gap is bounded below for all
fields at a distance of at least a constant times `1 / L²` from `h_L`, and two levels at `h_L` are
exponentially close. -/
theorem exists_rounded_transition {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) ∧
      0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - h_c| < δ ∧
        (∀ h : ℝ, 0 ≤ h → s / (2 ^ 16 * K * (2 * ℓ) ^ 2) ≤ |h - h_L| →
          HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
        ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
          IsLowest a b J h_L E₀ f ∧
          (∃ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            Module.finrank ℂ W = 2 ∧
            ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f⟫_ℂ ≤
              (E₀ + 6 * (2 * a + b + J + 2 * h_L) * (2 * ℓ) ^ 4 * Real.exp (-(2 * ℓ / 16))) *
                ‖f‖ ^ 2) ∧
          ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h_L f⟫_ℂ <
              (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_rounded_levels hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨e, h_c, he, hj1, hj2, h1, h2, h3⟩ := hq₀ G hG s a b J hs hsa hsb hsJ haK hJK hab
  refine ⟨e, h_c, he, hj1, hj2, h1, h2, fun δ hδ ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h3 δ hδ
  refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h_L, h4, h5, h6, -, E₀, f, h7, -, h8⟩ := hL₀ ℓ hℓ
  exact ⟨h_L, h4, h5, h6, E₀, f, h7, h8⟩

end LGT.GroupElement

end
