/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCorner
import LGTLean.Examples.LabelEnergy

/-!
# The jump of the slope for values that are not in a group

Let `X` be a finite set of values of links and vertices (`LGT.SquareValues`) such that a condition
allows at most the part `κ/|X|` of the values of each variable.

* `LGT.Hypercubic.exists_densitiesFor`: **the densities of the aligned links and of the flat
  plaquettes in the slabs are nearly zero or nearly one** if `κ/|X|` is small. The number `|X|` does
  not enter in any other way.
* `LGT.Hypercubic.exists_jump_label`, `LGT.Hypercubic.exists_jump_label_plaquette`: so the limit of
  the largest eigenvalue per vertex along any filter of sizes has one jump of its slope, as a
  function of the field `h` and as a function of the coupling `b` of the plaquettes.

For a group and `κ = 1` see `LGTLean/Examples/CubeCorner.lean`.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

open CompactGroup GroupElement

variable {d : ℕ}

section Law

variable {X : Type} [SquareValues X] [Fintype X] [DecidableEq X] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

omit [Fintype X] [DecidableEq X] in
theorem conWeight_eq_exp_label {s t : ℝ} (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → X) :
    conWeight (Real.exp s) (Real.exp t) U = Real.exp (s * CircleLaw.count (squares (2 * ℓ) d).Flat U
      + t * CircleLaw.count (squares (2 * ℓ) d).Aligned U) := by
  classical
  have h3 : ∀ (P : Prop) [Decidable P] (y : ℝ), (if P then Real.exp y else 1) =
      Real.exp (y * if P then 1 else 0) := fun P _ y ↦ by split_ifs <;> simp
  rw [conWeight, prod_conFactor, Squares.weight]
  simp only [h3, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
  unfold CircleLaw.count
  congr!

/-- The law of the histories in slabs of the length `τ`, for any values. -/
theorem slabLaw_eq_label {m : ℕ} [NeZero m] (hd : 2 ≤ d) (τ a b J h : ℝ) (g : Hist X d ℓ m r) :
    CircleLaw.slabLaw τ (Squares.rate a J) (labelPot (2 * ℓ) d b h) r g =
    CircleLaw.law (byType (τ * a / (r * Fintype.card X)) (τ * J / (r * Fintype.card X)))
      (conWeight (Real.exp (τ * b / r)) (Real.exp (τ * h / (r * linkDegree d)) ^ linkDegree d))
        g := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hq : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  rw [CircleLaw.slabLaw, ← Real.exp_natCast_mul]
  congr 1
  · funext u
    rcases u with e | v <;> simp only [Squares.rate, byType, Sum.elim_inl, Sum.elim_inr] <;>
      field_simp
  · funext U
    rw [conWeight_eq_exp_label, labelPot]
    congr 1
    field_simp

end Law

/-- **The densities of the aligned links and of the flat plaquettes in the slabs are nearly zero or
nearly one** if the part `κ/|X|` of the values that a condition allows is small. -/
theorem exists_densitiesFor (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ T : ℝ, 0 < T ∧ ∀ (X : Type) [SquareValues X] [Fintype X] [DecidableEq X]
      (κ : ℕ), SquareValues.IsBounded X κ → (κ : ℝ) ≤ θ * Fintype.card X →
      ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ → 0 ≤ h →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
        (∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
            (labelPot (2 * (m + 1)) d b h) r g *
          (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
            (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
          η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
            (labelPot (2 * (m + 1)) d b h) r g) ∧
        (∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
            (labelPot (2 * (m + 1)) d b h) r g *
          (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
            (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
          η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
            (labelPot (2 * (m + 1)) d b h) r g) := by
  have hp := peierls_pos d
  set u : ℝ := min (1 / (32 * Real.exp 1)) (η ^ 2 / (4 * peierls d)) with hu
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  have hu1 : 32 * Real.exp 1 * u ≤ 1 := by
    calc _ ≤ 32 * Real.exp 1 * (1 / (32 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 := by field_simp
  have hu2 : 2 * (peierls d * u) ≤ η ^ 2 / 2 := by
    calc _ ≤ 2 * (peierls d * (η ^ 2 / (4 * peierls d))) := by
          gcongr
          exact min_le_right _ _
      _ = η ^ 2 / 2 := by field_simp; ring
  obtain ⟨T, hT, -, c₀, hc₀, H⟩ := exists_costsFor hd (pow_pos hu0 4) 0
  refine ⟨c₀ / K ^ 8, by positivity, T, hT, fun X _ _ _ κ hX hκ μ a b J h hμ ha hb hJ haK hJK hh ↦
    ?_⟩
  have hκ' : κ * K ^ 8 ≤ c₀ * Fintype.card X := by
    have h1 := mul_le_mul_of_nonneg_right hκ (by positivity : (0 : ℝ) ≤ K ^ 8)
    refine h1.trans (le_of_eq ?_)
    field_simp
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (H κ (Fintype.card X) K Fintype.card_pos hK hκ' hμ ha hb hJ haK hJK hh)] with m hm
  filter_upwards [hm] with r hr _
  obtain ⟨A, B, Λ, w, ε, z, θ, ξl, ξv, H, hΛ, hcost⟩ := hr
  have hnn : 0 ≤ ∑ g : Hist X d (m + 1) (m + 1) r,
      CircleLaw.law (byType (T / μ * a / (r * Fintype.card X)) (T / μ * J / (r * Fintype.card X)))
        (conWeight (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d)) ^ linkDegree d)) g :=
    sum_nonneg fun g _ ↦ CircleLaw.law_nonneg (byType_nonneg H.x_nonneg H.y_nonneg)
      (conWeight_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)) g
  simp only [slabLaw_eq_label hd]
  have h3 : ∀ S : ℝ, 0 ≤ S → 2 * (peierls d * u * S) ≤ η ^ 2 / 2 * S := fun S hS ↦ by
    calc _ = 2 * (peierls d * u) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu2 hS
  exact ⟨(aligned_density_le hX hd H hΛ hu0.le hu1 hcost).trans (h3 _ hnn),
    (flat_density_le hX hd H hΛ hu0.le hu1 hcost).trans (h3 _ hnn)⟩

/-- **One jump of the slope in the field** for any values, along any filter of sizes. -/
theorem exists_jump_label (hd : 2 ≤ d) {X : Type} [SquareValues X] [Fintype X] [DecidableEq X]
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a b J η τ A B : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη1 : η < 1 / 2) (hτ : 0 < τ) (hAB : A < B)
    (hdens : ∀ h ∈ Set.Ioo A B, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw τ (Squares.rate a J)
          (labelPot (2 * (m + 1)) d b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
        η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw τ (Squares.rate a J)
          (labelPot (2 * (m + 1)) d b h) r g)
    {l : ℝ → ℕ → ℝ} (hl : ∀ h m, ∃ φ, VariableRates.IsTop (Squares.rate a J)
      (labelPot (X := X) (2 * (m + 1)) d b h) (l h m) φ) {t : ℝ → ℝ}
    (ht : ∀ h ∈ Set.Ioo A B,
      Tendsto (fun m : ℕ ↦ l h m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t h))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → t y - t x ≤ d * η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → d * (1 - η) * (y - x) ≤ t y - t x := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcard := fun m : ℕ ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.1
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump_of_filter (X := X) hF
    (ι := fun m ↦ Link (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Aligned) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha hJ)
    (fun m U ↦ b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Link (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd hd1 m (hcard m)) hAB hτ hη hη1
    (fun h hh ↦ hF (hdens h hh)) (g := fun h ↦ t h / d) (l := l) hl
    (fun h hh ↦ by
      refine ((ht h hh).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, (t y / d - t x / d) * d = t y - t x := fun x y ↦ by field_simp
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith

/-- **One jump of the slope in the coupling of the plaquettes**, as
`LGT.Hypercubic.exists_jump_label`. -/
theorem exists_jump_label_plaquette (hd : 2 ≤ d) {X : Type} [SquareValues X] [Fintype X]
    [DecidableEq X] {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a h J η τ A B : ℝ} (ha : 0 ≤ a)
    (hJ : 0 ≤ J)
    (hη : 0 < η) (hη1 : η < 1 / 2) (hτ : 0 < τ) (hAB : A < B)
    (hdens : ∀ b ∈ Set.Ioo A B, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw τ (Squares.rate a J)
          (labelPot (2 * (m + 1)) d b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
        η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabLaw τ (Squares.rate a J)
          (labelPot (2 * (m + 1)) d b h) r g)
    {l : ℝ → ℕ → ℝ} (hl : ∀ b m, ∃ φ, VariableRates.IsTop (Squares.rate a J)
      (labelPot (X := X) (2 * (m + 1)) d b h) (l b m) φ) {t : ℝ → ℝ}
    (ht : ∀ b ∈ Set.Ioo A B,
      Tendsto (fun m : ℕ ↦ l b m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t b))) :
    ∃ c ∈ Set.Icc A B,
      (∀ x y, A < x → x < y → y < c → t y - t x ≤ squaresPerVertex d * η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → squaresPerVertex d * (1 - η) * (y - x) ≤ t y - t x := by
  have hd0 := squaresPerVertex_pos hd
  have hcard : ∀ m : ℕ, (Fintype.card (Square (2 * (m + 1)) d) : ℝ) =
      squaresPerVertex d * ((2 * (m + 1) : ℕ) : ℝ) ^ d :=
    fun m ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.2
  have hpot : ∀ b (m : ℕ), (fun U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U +
      b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) =
        labelPot (X := X) (2 * (m + 1)) d b h := fun b m ↦ funext fun U ↦ add_comm _ _
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump_of_filter (X := X) hF
    (ι := fun m ↦ Square (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Flat) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha hJ)
    (fun m U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Square (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd (one_le_squaresPerVertex hd) m (hcard m)) hAB hτ hη hη1
    (fun b hb ↦ by simp only [hpot]; exact hF (hdens b hb))
    (g := fun b ↦ t b / squaresPerVertex d) (l := l) (fun b m ↦ by rw [hpot]; exact hl b m)
    (fun b hb ↦ by
      refine ((ht b hb).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, (t y / squaresPerVertex d - t x / squaresPerVertex d) *
      squaresPerVertex d = t y - t x := fun x y ↦ by
    rw [← sub_div, div_mul_cancel₀ _ hd0.ne']
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith

end LGT.Hypercubic

end
