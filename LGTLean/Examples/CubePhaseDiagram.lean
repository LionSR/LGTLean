/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCornerPure
import LGTLean.Examples.CubeOneLevel
import LGTLean.Examples.StrongFieldDimensions
import LGTLean.Examples.TwoFieldLevels

/-!
# Confinement and the Higgs regime in every space dimension, for groups of large order

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus `(ℤ/L)^d`, `d ≥ 2`, for a finite group `G` of large order, abelian or not: a
gauge theory with a matter field with values in `G`. The energy per vertex converges for `L → ∞`
(`LGT.GroupElement.exists_energyDensity_dimensions`), so the theorems of
`LGTLean/Examples/CubeCorner.lean` hold without this hypothesis.

* `LGT.Hypercubic.exists_energy_corner_field`, `LGT.Hypercubic.exists_energy_corner_plaquette`,
  `LGT.Hypercubic.exists_energy_corner_pure`: **one corner of the energy per vertex**, in `h`, in
  `b`, and in `b` for the pure gauge theory, with an error that is a power of `1/|G|`.
* `LGT.Hypercubic.exists_phase_diagram`: **for `d a > d (d - 1) / 2 b` there is one field `h_c` with
  a corner of the energy. For every `h ≠ h_c` there is one ground state with a uniform gap on all
  large tori of even size.** Outside of a window of the width `s |G| ^ (-1/10)` around `h*` this
  holds on every torus of even size. There are at most two low levels for every `h ≥ 0`, and in
  every neighbourhood of `h_c` there are large tori without one ground state with a given gap.
* `LGT.Hypercubic.exists_line_ends`: **the line of these transitions ends**: for strong fields the
  two sides of it are joined by a path of couplings with one ground state and a uniform gap.

**What is not proved.** There is no bound for the size `L₀(h)` from which on there is one level in
the window; it comes from the convergence of the energy per vertex. Nothing is proved at `h = h_c`
beyond the bound of two levels, and the one-level theorem is for tori of even size. The analogous
statement in the coupling `b` is not expected, since the topologically ordered side has more than
one level. There is nothing on string tensions or on the energy of static charges. The constants are
not computed. The group is a type in the lowest universe, as in the theorem on the convergence.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-! ### The corners without a hypothesis on the limit -/

/-- **The energy per vertex converges.** -/
theorem exists_isEnergyDensity (hd : 2 ≤ d) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) : ∃ x, IsEnergyDensity G d a b J h x :=
  exists_energyDensity_dimensions ha hb hJ hh (by omega)

/-- **The energy per vertex of the pure theory converges.** -/
theorem exists_isPureEnergyDensity (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ x, IsPureEnergyDensity G d a b x := by
  obtain ⟨x, hx⟩ := exists_isEnergyDensity (G := G) hd ha.le hb ha.le le_rfl
  exact ⟨x, fun E₀ hE ↦ hx E₀ fun L _ hL ↦
    let ⟨_, hφ⟩ := hE L hL
    ⟨_, hφ.isLowestTwoField ha hb ha⟩⟩

/-- A choice of limits for nonnegative values of a parameter. -/
theorem exists_choice {P : ℝ → ℝ → Prop} (h : ∀ x, 0 ≤ x → ∃ y, P x y) :
    ∃ e : ℝ → ℝ, ∀ x, 0 ≤ x → P x (e x) := by
  have h1 : ∀ x, ∃ y, 0 ≤ x → P x y := fun x ↦ by
    by_cases hx : 0 ≤ x
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose e he using h1
  exact ⟨e, he⟩

/-- **One corner of the energy in the field `h`**, in every dimension `d ≥ 2`: see
`LGT.Hypercubic.exists_corner_field`. Here `ε` is any number from `C |G| ^ (-1 / (48 · 2 ^ d))` to
`1/4`, and `e h` is the limit of the lowest energy per vertex. -/
theorem exists_energy_corner_field (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
    ∃ (e : ℝ → ℝ) (h_c : ℝ), (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) ∧ 0 < h_c ∧
      |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
        2 * (1 / √(Fintype.card G)) * (d * a + J) / d ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) ∧
      ∀ h δ, 0 ≤ h → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε - δ ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε + δ) := by
  obtain ⟨C, hC, q₀, H⟩ := exists_corner_field_rate hd K
  refine ⟨C, hC, q₀, fun G _ _ _ hG ε hε hε4 a b J ha hb hJ hK ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_choice fun h hh ↦
    exists_isEnergyDensity (G := G) (h := h) hd ha.le hb.le hJ.le hh
  obtain ⟨h_c, h1⟩ := H G hG ε hε hε4 a b J ha hb hJ hK e he
  exact ⟨e, h_c, he, h1⟩

/-- **One corner of the energy in the coupling `b`** of the plaquettes, in every dimension `d ≥ 2`:
see `LGT.Hypercubic.exists_corner_plaquette`. -/
theorem exists_energy_corner_plaquette (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a J h s : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < s →
    s = (min (d * a + d * h) (d * a + J) - d * h) / squaresPerVertex d →
    max a J ≤ K * min (min a J) s →
    ∃ (e : ℝ → ℝ) (b_c : ℝ), (∀ b, 0 ≤ b → IsEnergyDensity G d a b J h (e b)) ∧ 0 < b_c ∧
      |b_c - s| ≤ 2 * (1 / √(Fintype.card G)) * min (d * a + d * h) (d * a + J) /
        squaresPerVertex d ∧
      (∀ x y, 0 ≤ x → x < y → y < b_c →
        squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
      ∀ b δ, 0 ≤ b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (b < b_c → 1 - ε - δ ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) ∧
          (b_c < b → vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε + δ) := by
  obtain ⟨C, hC, q₀, H⟩ := exists_corner_plaquette_rate hd K
  refine ⟨C, hC, q₀, fun G _ _ _ hG ε hε hε4 a J h s ha hJ hh hs hs' hK ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_choice fun b hb ↦
    exists_isEnergyDensity (G := G) (b := b) hd ha.le hb hJ.le hh
  obtain ⟨b_c, h1⟩ := H G hG ε hε hε4 a J h s ha hJ hh hs hs' hK e he
  exact ⟨e, b_c, he, h1⟩

/-- **One corner of the energy of the pure gauge theory**, in every dimension `d ≥ 2`, near
`b = 2 a / (d - 1)`: see `LGT.Hypercubic.exists_corner_pure`. -/
theorem exists_energy_corner_pure (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a : ℝ, 0 < a →
    ∃ (e : ℝ → ℝ) (b_c : ℝ), (∀ b, 0 ≤ b → IsPureEnergyDensity G d a b (e b)) ∧ 0 < b_c ∧
      |b_c - 2 * a / (d - 1)| ≤ 4 * a / ((d - 1) * √(Fintype.card G)) ∧
      (∀ x y, 0 ≤ x → x < y → y < b_c →
        squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
      ∀ b δ, 0 ≤ b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (φ : PureState ℂ G (Fin d → ZMod L) (Link L d)),
        IsPhysicalGround (hypercubicTorus L d) (hypercubicSquares L d) a b E₀ φ →
          (b < b_c → squaresPerVertex d * L ^ d * (1 - ε - δ) ≤
            vortexNumber (hypercubicTorus L d) (hypercubicSquares L d) φ) ∧
          (b_c < b → vortexNumber (hypercubicTorus L d) (hypercubicSquares L d) φ ≤
            squaresPerVertex d * L ^ d * (ε + δ)) := by
  obtain ⟨C, hC, q₀, H⟩ := exists_corner_pure_rate hd
  refine ⟨C, hC, q₀, fun G _ _ _ hG ε hε hε4 a ha ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_choice fun b hb ↦ exists_isPureEnergyDensity (G := G) hd ha hb
  obtain ⟨b_c, h1⟩ := H G hG ε hε hε4 a ha e he
  exact ⟨e, b_c, he, h1⟩

/-! ### No gap at the corner -/

/-- **The energy per vertex is differentiable** in `h`, if for the fields near `h` all tori larger
than `L₀` have one ground state and a gap of at least `g`. -/
theorem exists_hasDerivAt_of_gap (hd : 2 ≤ d) {a b J h g r : ℝ} (hg : 0 < g) (hr : 0 < r) (L₀ : ℕ)
    (H : ∀ t, |t| < r → ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasGapTwoField G (hypercubicTorus L d)
      (hypercubicSquares L d) a b J (h + t) g) {e : ℝ → ℝ}
    (he : ∀ t, |t| < r → IsEnergyDensity G d a b J (h + t) (e t)) :
    ∃ e', HasDerivAt e e' 0 := by
  set N₀ := L₀ + 2 with hN₀
  have hfact : ∀ n : ℕ, Fact (1 < n + N₀) := fun n ↦ ⟨by omega⟩
  have hV : ∀ n : ℕ, (Fintype.card (Fin d → ZMod (n + N₀)) : ℝ) = ((n + N₀ : ℕ) : ℝ) ^ d := fun n ↦
    by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hN : ∀ n : ℕ, (0 : ℝ) < ((n + N₀ : ℕ) : ℝ) ^ d := fun n ↦ by positivity
  refine exists_hasDerivAt_energy_of_lattices (G := G) (a := a) (h := h) (x := 0) (y := 1)
    (fun n ↦ hypercubicTorus (n + N₀) d) (fun n ↦ hypercubicSquares (n + N₀) d) (k := 2 * d + 2)
    (fun n p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun n v ↦ (card_filter_hypercubic_ends v).le.trans (Nat.le_add_right _ _))
    (N := fun n ↦ ((n + N₀ : ℕ) : ℝ) ^ d) (ν := d + Fintype.card (Plane d)) hN
    (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) hg hr
    (fun t ht n ↦ by
      rw [mul_zero, add_zero, mul_one]
      exact H t ht (n + N₀) (by omega))
    fun t ht E₀ hE₀ ↦ ?_
  · rw [Fintype.card_prod, Nat.cast_mul, hV, Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hN n).le
  · rw [Fintype.card_prod, Nat.cast_mul, hV, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hN n).le
  · rw [hV]
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    exact le_mul_of_one_le_left (hN n).le (h1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · rw [mul_zero, add_zero, mul_one] at hE₀
    choose E₁ f₁ h₁ using fun L : ℕ ↦ exists_isLowestTwoField (G := G)
      (Λ := hypercubicTorus (L + 2) d) (plaq := hypercubicSquares (L + 2) d) a b J (h + t)
    refine ((he t ht (fun L ↦ if N₀ ≤ L then E₀ (L - N₀) else E₁ (L - 2)) fun L _ hL ↦ ?_).comp
      (tendsto_add_atTop_nat N₀)).congr fun n ↦ ?_
    · by_cases hL' : N₀ ≤ L
      · obtain ⟨n, rfl⟩ : ∃ n, L = n + N₀ := ⟨L - N₀, by omega⟩
        simp only [ite_eq_left hL', Nat.add_sub_cancel]
        convert hE₀ n
      · obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
        simp only [ite_eq_right hL', Nat.add_sub_cancel]
        refine ⟨f₁ n, ?_⟩
        convert h₁ n
    · simp

/-- **No uniform gap near a corner**: if the slope of the energy per vertex jumps at `h_c`, then for
every `g > 0` there are fields arbitrarily near `h_c` and arbitrarily large tori without a gap
`g`. -/
theorem exists_not_hasGap_of_jump (hd : 2 ≤ d) {a b J h_c ε : ℝ} {e : ℝ → ℝ}
    (he : ∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) (hc0 : 0 < h_c) (hε : ε < 1 / 2)
    (hj1 : ∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x)
    (hj2 : ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) {g r : ℝ} (hg : 0 < g)
    (hr : 0 < r) (L₀ : ℕ) : ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧ ∀ [NeZero L],
      ¬ HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) a b J h g := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  by_contra! hno
  have hr0 : 0 < min r h_c := lt_min hr hc0
  obtain ⟨e', h1⟩ := exists_hasDerivAt_of_gap (G := G) (a := a) (b := b) (J := J) (h := h_c)
    (e := fun t ↦ e (h_c + t)) hd hg hr0 L₀ (fun t ht L hL hL' ↦ by
      obtain ⟨_, h1⟩ := hno (h_c + t)
        (by rw [add_sub_cancel_left]; exact ht.trans_le (min_le_left _ _)) L hL' (NeZero.ne L)
      exact h1) fun t ht ↦ he _ (by
        have := (abs_lt.1 ht).1
        have := min_le_right r h_c
        linarith)
  refine not_hasDerivAt_of_jump hc0 (mul_lt_mul_of_pos_left (by linarith : ε < 1 - ε) hd0) hj1 hj2
    (e' := e') ?_
  have h2 := HasDerivAt.comp_sub_const (x := h_c) (a := h_c) (f := fun t ↦ e (h_c + t))
    (f' := e') (by rwa [sub_self])
  simpa using h2

/-! ### The phase diagram -/

/-- **Confinement and the Higgs regime, for groups of large order, in every dimension `d ≥ 2`.** Let
`D = d (d - 1) / 2`, `a, b, J ≥ s > 0`, `a, J ≤ K s` and `d a - D b ≥ s / K`, and let
`h* = (d a + J - D b) / d`. Let `e h` be the limit of the lowest energy per vertex. There is one
field `h_c > 0` with `|h_c - h*| ≤ 2 (d a + J) / (d √|G|)` such that

* the slope of `e` is at least `d (1 - ε)` below `h_c` and at most `d ε` above;
* for `h < h_c` in all lowest states of large tori the density of the links with `g_e ≠ 1` is at
  least `1 - ε - δ`, and for `h > h_c` at most `ε + δ`;
* **for every `h ≥ 0` other than `h_c` there is one ground state on all tori `(ℤ/2ℓ)^d` with
  `2 ℓ ≥ L₀(h)`, with a gap of at least `c s / K`**;
* for every `h ≥ 0` outside of the window `|h - h*| < s |G| ^ (-1/10)` and every `ℓ ≥ 1` there is
  one ground state on `(ℤ/2ℓ)^d`, with a gap of at least `c min (s / K) |h - h*|`;
* for every `h ≥ 0` at most two levels are below `E₀ + c s / K`;
* for all `g, r > 0` there are `h` with `|h - h_c| < r` and arbitrarily large tori on which there is
  not one ground state with a gap of at least `g`.

The number `c > 0` depends on `d` only. -/
theorem exists_phase_diagram (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K ε : ℝ, 1 ≤ K → 0 < ε → ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) →
    let h' := (d * a + J - squaresPerVertex d * b) / d
    ∃ (e : ℝ → ℝ) (h_c : ℝ), (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) ∧ 0 < h_c ∧
      |h_c - h'| ≤ 2 * (1 / √(Fintype.card G)) * (d * a + J) / d ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) ∧
      (∀ h δ, 0 ≤ h → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε - δ ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε + δ)) ∧
      (∀ h, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
          (c * (s / K))) ∧
      (∀ h, 0 ≤ h → s / (Fintype.card G : ℝ) ^ (1 / 10 : ℝ) ≤ |h - h'| → ∀ (ℓ : ℕ) [NeZero ℓ],
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
          (c * min (s / K) |h - h'|)) ∧
      (∀ h, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
        ∀ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
          (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ < (E₀ + c * (s / K)) * ‖f‖ ^ 2) →
          Module.finrank ℂ W ≤ 2) ∧
      ∀ g r : ℝ, 0 < g → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - h_c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧ L ≠ 0 ∧
        ∀ [NeZero L], ¬ HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) a b J h
          g := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_gap hd
  obtain ⟨c₂, hc₂, H₂⟩ := exists_two_levels hd
  obtain ⟨c₃, hc₃, H₃⟩ := exists_gap_of_jump hd
  set c := min c₁ (min c₂ c₃) with hc
  have hcc₂ : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, lt_min hc₁ (lt_min hc₂ hc₃), fun K ε hK hε ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := H₁ K hK
  obtain ⟨q₂, hq₂⟩ := H₂ K hK
  obtain ⟨q₃, hq₃⟩ := H₃ K hK
  set ε₁ := min ε (1 / 256) with hε₁
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁1 : ε₁ ≤ 1 / 256 := min_le_right _ _
  obtain ⟨q₄, hq₄⟩ := exists_corner_field hd K (lt_min hε (by norm_num) : 0 < ε₁)
    (hε₁1.trans (by norm_num))
  refine ⟨max (max q₁ q₂) (max q₃ q₄), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  intro h'
  obtain ⟨⟨hG1, hG2⟩, hG3, hG4⟩ := And.imp max_le_iff.1 max_le_iff.1 (max_le_iff.1 hG)
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have hDb : squaresPerVertex d * b ≤ d * a := by
    have := (pos_iff_pos_of_mul_pos (hs.trans_le hab)).1 hK0
    linarith
  obtain ⟨e, he⟩ := exists_choice fun h hh ↦
    exists_isEnergyDensity (G := G) (h := h) hd ha.le hb.le hJ.le hh
  obtain ⟨h_c, hc0, hhc, hj1, hj2, hden⟩ := hq₄ G hG4 a b J ha hb hJ
    ((max_le haK hJK).trans (mul_le_mul_of_nonneg_left (le_min (le_min hsa hsb) hsJ) hK0.le)) e he
  rw [min_eq_right hDb] at hhc
  have hj1' : ∀ η, ε₁ ≤ η → ∀ x y, 0 ≤ x → x < y → y < h_c →
      d * (1 - η) * (y - x) ≤ e y - e x := fun η hη x y hx hxy hy ↦
    le_trans (by have := sub_pos.2 hxy; gcongr) (hj1 x y hx hxy hy)
  have hj2' : ∀ η, ε₁ ≤ η → ∀ x y, h_c < x → x < y → e y - e x ≤ d * η * (y - x) :=
    fun η hη x y hx hxy ↦ (hj2 x y hx hxy).trans (by have := sub_pos.2 hxy; gcongr)
  refine ⟨e, h_c, he, hc0, hhc, hj1' ε hε₁ε, hj2' ε hε₁ε, fun h δ hh hδ ↦ ?_,
    fun h hh hne ↦ ?_, fun h hh hwin ℓ _ ↦ (hq₁ G hG1 s a b J hs hsa hsb hsJ haK hJK hab h hh hwin
      ℓ).mono ?_, fun h hh ℓ _ E₀ f hf W hW ↦ ?_, fun g r hg hr L₀ ↦
        exists_not_hasGap_of_jump hd he hc0 (by linarith) hj1 hj2 hg hr L₀⟩
  · filter_upwards [hden h δ hh hδ] with L h1 _ E₀ f hf
    obtain ⟨h2, h3⟩ := h1 E₀ f hf
    exact ⟨fun h4 ↦ by linarith [h2 h4], fun h4 ↦ by linarith [h3 h4]⟩
  · obtain ⟨L₀, h1⟩ := hq₃ G hG3 s a b J hs hsa hsb hsJ haK hJK hab e h_c he hc0
      (hj1' _ hε₁1) (hj2' _ hε₁1) h hh hne
    exact ⟨L₀, fun ℓ _ hℓ ↦ (h1 ℓ hℓ).mono
      (mul_le_mul_of_nonneg_right hcc₃ (by positivity))⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min (by positivity) (abs_nonneg _))
  · refine hq₂ G hG2 s a b J hs hsa hsb hsJ haK hJK hab h hh ℓ E₀ f hf W fun f hfW hf0 ↦
      (hW f hfW hf0).trans_le ?_
    have h3 := mul_le_mul_of_nonneg_right hcc₂ (by positivity : 0 ≤ s / K)
    gcongr

/-! ### The line ends -/

/-- **There is a jump** on the segment from `(a, a/2)` to `(a, 2a)`, `a = K max(b, J)`,
`K ≥ 2 d`. -/
theorem hasFieldJump (hd : 2 ≤ d) {K : ℝ} (hK : 2 * d ≤ K) {ε : ℝ} (hε : 0 < ε) :
    HasFieldJump d K ε := by
  obtain ⟨q₀, H⟩ := exists_corner_field_large hd hK hε
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨q₀, fun G _ _ _ hG b J hb hJ hbJ ↦ ?_⟩
  have ha : 0 ≤ K * max b J :=
    mul_nonneg (by linarith) (hb.le.trans (le_max_left _ _))
  obtain ⟨e, he⟩ := exists_choice fun h hh ↦
    exists_isEnergyDensity (G := G) (h := h) hd ha hb.le hJ.le hh
  exact H G hG _ b J hb hJ hbJ rfl e he

/-- **The line of transitions between confinement and the Higgs regime ends, in every dimension
`d ≥ 2`**, for all finite groups of large order. Let `m = max(b, J) ≤ K min(b, J)` and `a = K m`,
`K > 2 C_d`. On the segment from `(a, a/2)` to `(a, 2a)` the density of the links with `g_e ≠ 1`
jumps at one field `h_c` from at least `1 - ε` to at most `ε`. The ends of the segment are joined by
a path in the region `W`, where every torus has one ground state and a gap of at least `m`, the
energy per vertex is differentiable and the local expectations are Lipschitz continuous
(`LGT.GroupElement.strong_region_dimensions`). -/
theorem exists_line_ends (hd : 2 ≤ d) {K ε : ℝ} (hK : 2 * dimensionConstant d < K) (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let a := K * max b J
    (∃ h_c, a / 2 < h_c ∧ h_c < 2 * a ∧ ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε)) ∧
    JoinedIn (dimensionRegion G d b J) (a, a / 2) (a, 2 * a) := by
  refine line_ends_of_hasFieldJump hK (hasFieldJump hd ?_ hε)
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : (d : ℝ) ≤ dimensionConstant d := by
    rw [dimensionConstant_eq]
    have h4 : (1 : ℝ) ≤ Real.exp 1 * 2 ^ d := one_le_mul_of_one_le_of_one_le h1 h2
    calc (d : ℝ) ≤ 1 * ((2 * d + 1) * (2 * d + 2)) := by nlinarith
      _ ≤ 4 * (Real.exp 1 * 2 ^ d) * ((2 * d + 1) * (2 * d + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  linarith

end LGT.Hypercubic

end
