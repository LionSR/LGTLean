/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleJump
import LGTLean.Examples.MatterPhases

/-!
# The pressure of the histories of links and matter variables

On the `L × L` torus let `l` be the eigenvalue with a positive eigenvector of

`Σ_e a P_e + Σ_v J P_v + b #{flat plaquettes} + h #{aligned links}`

on the functions of the links and matter variables, for a finite group `G` (`LGT.MatterCells.pot` is
the diagonal part). No Gauss law is imposed.

* `LGT.MatterCells.exists_jump_of_density`: if a density of events has the values nearly zero or
  nearly one only, then the limit of the eigenvalue per event, as a function of the coupling of
  this density, has one jump of its slope. This is the case of the square torus of
  `LGT.CircleLaw.exists_jump`.
* `LGT.MatterCells.exists_jump_aligned`: **so it is for the aligned links, that is for `h`**, for
  all groups of large order, at fixed `a, b, J > 0` and on every interval of `h ≥ 0`.
* `LGT.MatterCells.exists_jump_flat`: **and for the flat plaquettes, that is for `b`**, at fixed
  `a, J > 0` and `h ≥ 0`, on every interval of `b` above a positive number.

First the number of the steps and then the size of the torus becomes large, as in
`LGTLean/Examples/HistoryPressure.lean`.
-/

open Finset Function Filter Topology MeasureTheory

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CircleLaw PressureJump VariableRates

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The diagonal part of the operator**: `b` for each flat plaquette, `h` for each aligned
link. -/
def pot {L : ℕ} [NeZero L] (b h : ℝ) (U : Var L → G) : ℝ :=
  b * count FlatAt U + h * count Aligned U

theorem weight_eq_exp {L : ℕ} [NeZero L] {r : ℝ} (hr : r ≠ 0) (β η : ℝ) (U : Var L → G) :
    weight (Real.exp (β / (2 * r)) ^ 2) (Real.exp (η / (4 * r)) ^ 4) U =
      Real.exp (r⁻¹ * pot β η U) := by
  classical
  have h1 : Real.exp (β / (2 * r)) ^ 2 = Real.exp (r⁻¹ * β) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h2 : Real.exp (η / (4 * r)) ^ 4 = Real.exp (r⁻¹ * η) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h3 : ∀ (P : Prop) [Decidable P] (y : ℝ), (if P then Real.exp y else 1) =
      Real.exp (y * if P then 1 else 0) := fun P _ y ↦ by split_ifs <;> simp
  rw [h1, h2, weight]
  simp only [h3, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
  rw [pot, count, count]
  congr 1
  rw [mul_add, mul_assoc, mul_assoc]
  congr!

theorem rate_smul {L : ℕ} (c x y : ℝ) (e : Var L) : c * rate x y e = rate (c * x) (c * y) e := by
  rcases e with e | v <;> rfl

/-- **The jump of the slope for a density with the values zero and one only.** `Q L` are events on
the `L × L` torus, `k L²` of them, and `c` is their coupling; `b' c`, `h' c` are the couplings of
the operator. `τ` is the length of a slab. -/
theorem exists_jump_of_density {ι : ℕ → Type*} [instF : ∀ L [NeZero L], Fintype (ι L)]
    (Q : ∀ L, ι L → (Var L → G) → Prop) {k : ℝ} (hk : 0 < k)
    (hcard : ∀ L [NeZero L], (Fintype.card (ι L) : ℝ) = k * (L : ℝ) ^ 2)
    {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) {b' h' : ℝ → ℝ} {p₀ : ∀ L, (Var L → G) → ℝ}
    (hpot : ∀ c L [NeZero L] (U : Var L → G), pot (b' c) (h' c) U = p₀ L U + c * count (Q L) U)
    {A B τ η : ℝ} (hAB : A < B) (hτ : 0 < τ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hdens : ∀ c ∈ Set.Ioo A B, ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G)) (τ * J / (r * Fintype.card G))
        (Real.exp (τ * b' c / (2 * r))) (Real.exp (τ * h' c / (4 * r))) g *
          (density (Q (2 * ℓ)) g * (1 - density (Q (2 * ℓ)) g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
          (τ * J / (r * Fintype.card G)) (Real.exp (τ * b' c / (2 * r)))
            (Real.exp (τ * h' c / (4 * r))) g)
    {g : ℝ → ℝ} {l : ℝ → ℕ → ℝ} (hl : ∀ c, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot (b' c) (h' c)) (l c L) φ)
    (hg : ∀ c ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l c L / (k * (L : ℝ) ^ 2)) atTop (𝓝 (g c))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  have hcard' : ∀ m : ℕ, (Fintype.card (ι (2 * (m + 1))) : ℝ) = k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2 :=
    fun m ↦ hcard _
  have hpot' : ∀ c m, (fun U : Var (2 * (m + 1)) → G ↦ p₀ _ U + c * count (Q (2 * (m + 1))) U) =
      pot (b' c) (h' c) := fun c m ↦ funext fun U ↦ (hpot c _ U).symm
  refine CircleLaw.exists_jump (V := fun m ↦ Var (2 * (m + 1))) (ι := fun m ↦ ι (2 * (m + 1)))
    (X := G) (fun m ↦ Q (2 * (m + 1))) (a := fun m ↦ rate a J) (fun m ↦ rate_nonneg ha.le hJ.le)
    (fun m ↦ p₀ (2 * (m + 1))) (κ := 3 / k) (fun m ↦ ?_) (fun m ↦ ?_) hAB hτ hη hη1
    (fun c hc ↦ ?_) (l := fun c m ↦ l c (2 * (m + 1))) (fun c m ↦ ?_) (fun c hc ↦ ?_)
  · have h1 : (0 : ℝ) < Fintype.card (ι (2 * (m + 1))) := by rw [hcard']; positivity
    exact_mod_cast h1
  · rw [hcard', Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      Fintype.card_bool]
    push_cast
    refine le_of_eq ?_
    field_simp
    ring
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually (hdens c hc)] with m hm
    filter_upwards [hm] with r hr _
    have h1 : ∀ g : Hist G (m + 1) r, slabLaw τ (rate a J)
        (fun U : Var (2 * (m + 1)) → G ↦ p₀ _ U + c * count (Q (2 * (m + 1))) U) r g =
        circleWeight (τ * a / (r * Fintype.card G)) (τ * J / (r * Fintype.card G))
          (Real.exp (τ * b' c / (2 * r))) (Real.exp (τ * h' c / (4 * r))) g := fun g ↦ by
      rw [hpot', circleWeight_eq_law, slabLaw]
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
      have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      congr 1
      · funext e
        rcases e with e | v <;> simp only [rate, Sum.elim_inl, Sum.elim_inr] <;> field_simp
      · funext U
        rw [weight_eq_exp hr0, pot, pot]
        congr 1
        ring
    have h2 := hr
    simp only [← h1] at h2
    exact h2
  · rw [hpot']
    exact hl c _
  · simp only [hcard']
    exact (hg c hc).comp (tendsto_atTop_mono (fun m ↦ by simp only [id]; omega) tendsto_id)

/-- **The jump in `h`**: at fixed `a, b, J > 0`, for a group of large order. `g h` is the limit of
the eigenvalue per link. The length of a slab is `τ`. -/
theorem exists_jump_aligned {t u η τ : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1) (htu : 18 / t ≤ u ^ 4) (hη : 0 < η)
    (hη1 : η < 1 / 2) (huη : 4 * (768 * Real.exp 1 + 2) * u ≤ η ^ 2) {a b J : ℝ} (ha : 0 < a)
    (hJ : 0 < J) (hτ : 0 < τ) (hτa : 8 * Real.log (Fintype.card G) ≤ τ * a)
    (hτJ : 8 * Real.log (Fintype.card G) ≤ τ * J) (hτb : 4 * Real.log (Fintype.card G) ≤ τ * b)
    (hM : 51 * (τ * max a J) ≤ t ^ 8) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) {g : ℝ → ℝ}
    {l : ℝ → ℕ → ℝ} (hl : ∀ h, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) (l h L) φ)
    (hg : ∀ h ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l h L / (2 * (L : ℝ) ^ 2)) atTop (𝓝 (g h))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  refine exists_jump_of_density (ι := fun L ↦ (ZMod L × ZMod L) × Bool)
    (instF := fun L _ ↦ inferInstance) (fun L ↦ Aligned)
    two_pos (fun L _ ↦ by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
      push_cast
      ring) ha hJ (b' := fun _ ↦ b) (h' := fun h ↦ h)
    (p₀ := fun L U ↦ if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; b * count FlatAt U)
    (fun c L hL U ↦ by rw [dite_eq_right hL.out, pot]) hAB hτ hη hη1 (fun c hc ↦ ?_) hl hg
  filter_upwards [eventually_ge_atTop 1560] with ℓ hℓ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ * max a J))]
    with r hr _
  have h1 := aligned_density_le (G := G) (ℓ := ℓ) (r := r) (t := t) (u := u) (α := τ * a)
    (β := τ * b) (γ := τ * J) (η := τ * c) (M := τ * max a J)
    ⟨ht, hq, hτa, mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le, hτJ,
      mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le, hτb,
      mul_nonneg hτ.le (hA.trans hc.1.le), hM, by omega, hr, hu0, hu, htu⟩
  refine h1.trans ?_
  have h2 : 0 ≤ ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
      (τ * J / (r * Fintype.card G)) (Real.exp (τ * b / (2 * r))) (Real.exp (τ * c / (4 * r))) g :=
    sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity) (by positivity) _ _ g
  nlinarith [mul_le_mul_of_nonneg_right huη h2]

/-- **The jump in `b`**: at fixed `a, J > 0` and `h ≥ 0`, for a group of large order. `g b` is the
limit of the eigenvalue per plaquette. -/
theorem exists_jump_flat {t u η τ : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1) (htu : 18 / t ≤ u ^ 4) (hη : 0 < η)
    (hη1 : η < 1 / 2) (huη : 4 * (768 * Real.exp 1 + 2) * u ≤ η ^ 2) {a J h : ℝ} (ha : 0 < a)
    (hJ : 0 < J) (hh : 0 ≤ h) (hτ : 0 < τ) (hτa : 8 * Real.log (Fintype.card G) ≤ τ * a)
    (hτJ : 8 * Real.log (Fintype.card G) ≤ τ * J) {A B : ℝ}
    (hτA : 4 * Real.log (Fintype.card G) ≤ τ * A) (hM : 51 * (τ * max a J) ≤ t ^ 8)
    (hAB : A < B) {g : ℝ → ℝ}
    {l : ℝ → ℕ → ℝ} (hl : ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) (l b L) φ)
    (hg : ∀ b ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l b L / (1 * (L : ℝ) ^ 2)) atTop (𝓝 (g b))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  refine exists_jump_of_density (ι := fun L ↦ ZMod L × ZMod L)
    (instF := fun L _ ↦ inferInstance) (fun L ↦ FlatAt)
    one_pos (fun L _ ↦ by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring) ha hJ (b' := fun b ↦ b) (h' := fun _ ↦ h)
    (p₀ := fun L U ↦ if h' : L = 0 then 0 else haveI : NeZero L := ⟨h'⟩; h * count Aligned U)
    (fun c L hL U ↦ by rw [dite_eq_right hL.out, pot, add_comm]) hAB hτ hη hη1 (fun c hc ↦ ?_) hl
      hg
  filter_upwards [eventually_ge_atTop 1560] with ℓ hℓ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ * max a J))]
    with r hr _
  have h1 := flat_density_le (G := G) (ℓ := ℓ) (r := r) (t := t) (u := u) (α := τ * a)
    (β := τ * c) (γ := τ * J) (η := τ * h) (M := τ * max a J)
    ⟨ht, hq, hτa, mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le, hτJ,
      mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le,
      hτA.trans (mul_le_mul_of_nonneg_left hc.1.le hτ.le),
      mul_nonneg hτ.le hh, hM, by omega, hr, hu0, hu, htu⟩
  refine h1.trans ?_
  have h2 : 0 ≤ ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
      (τ * J / (r * Fintype.card G)) (Real.exp (τ * c / (2 * r))) (Real.exp (τ * h / (4 * r))) g :=
    sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity) (by positivity) _ _ g
  nlinarith [mul_le_mul_of_nonneg_right huη h2]

end LGT.MatterCells

end
