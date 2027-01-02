/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCornerLimit
import LGTLean.Examples.CubeDensities
import LGTLean.Examples.CubeRounding
import LGTLean.Net.SlopeJump

/-!
# Confinement and the Higgs regime in every space dimension, for groups of large order

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus `(ℤ/L)^d`, `d ≥ 2`, for a finite group `G` of large order, abelian or not: a
gauge theory with a matter field with values in `G`. The energy per vertex converges for `L → ∞`
(`LGT.GroupElement.exists_energyDensity_dimensions`), so the theorems of
`LGTLean/Examples/CubeCorner.lean` hold without this hypothesis.

* `LGT.Hypercubic.IsTransition`: the properties of the field `h_c`: the corner of the energy, the
  jump of the densities, the gap at every other field, the number of the low levels, and the
  transition on a finite torus, rounded on the scale `1 / L ^ d` around a field with two levels that
  are exponentially close.
* `LGT.Hypercubic.exists_isTransition`: there is such a field, for a given limit `e h` of the energy
  per vertex.
* `LGT.Hypercubic.exists_phase_diagram`: **for `d a > d (d - 1) / 2 b` there is one field `h_c` with
  a corner of the energy. For every `h ≠ h_c` there is one ground state with a uniform gap on all
  large tori of even size.** Outside of a window of the width `s |G| ^ (-1/10)` around `h*` this
  holds on every torus of even size. There are at most two low levels for every `h ≥ 0`, and in
  every neighbourhood of `h_c` there are large tori without one ground state with a given gap.

That the line of these transitions ends is `LGT.GroupElement.exists_line_ends_dimensions`, in
`LGTLean/Examples/StrongFieldDimensions.lean`. The whole curve is in
`LGTLean/Examples/TransitionLineDimensions.lean`.

**What is not proved.** The sizes from which on the statements on large tori hold are not computed;
they come from the convergence of the energy per vertex. Nothing is proved at `h = h_c` or `h = h_L`
beyond the bound of two levels, and the theorems on levels are for tori of even size. There is no
lower bound for the distance of the two close levels; the exponent of the upper bound is
proportional to the area of a wall between the two phases, and its constant is not the tension of a
wall. The analogous statement in the coupling `b` is not expected, since the topologically ordered
side has more than one level. There is nothing on string tensions or on the energy of static
charges. The constants are not computed. In `LGT.Hypercubic.exists_phase_diagram` the group is a
type in the lowest universe, as in the theorem on the convergence.
-/

open Finset Function Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement CutLevels

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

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
  refine SlopeJump.not_hasDerivAt_of_jump hc0
    (mul_lt_mul_of_pos_left (by linarith : ε < 1 - ε) hd0) hj1 hj2
    (e' := e') ?_
  have h2 := HasDerivAt.comp_sub_const (x := h_c) (a := h_c) (f := fun t ↦ e (h_c + t))
    (f' := e') (by rwa [sub_self])
  simpa using h2

/-! ### The phase diagram -/

/-- **A transition at the field `c`** for the couplings `a, b, J` in dimension `d`, with the error
`ε`, the gap `g`, and the width `r / (d L ^ d)` on a torus of size `L`. `e h` is the limit of the
lowest energy per vertex. -/
structure IsTransition (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d : ℕ) (e : ℝ → ℝ)
    (a b J ε g r c : ℝ) : Prop where
  pos : 0 < c
  /-- The place of the corner. -/
  place : |c - (d * a + J - squaresPerVertex d * b) / d| ≤
    2 * (1 / √(Fintype.card G)) * (d * a + J) / d
  /-- The slopes of the energy before the corner. -/
  slope_before : ∀ x y, 0 ≤ x → x < y → y < c → d * (1 - ε) * (y - x) ≤ e y - e x
  /-- The slopes of the energy after the corner. -/
  slope_after : ∀ x y, c < x → x < y → e y - e x ≤ d * ε * (y - x)
  /-- The densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1` in
  the lowest states of large tori. -/
  density : ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
    (f : EuclideanSpace ℂ (Link L d → G)),
    IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
      (h < c → 1 - ε ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ∧
        1 - ε ≤ fieldMean f) ∧
      (c < h → vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε ∧ fieldMean f ≤ ε)
  /-- One ground state with a gap at every other field, on large tori of even size. -/
  hasGap : ∀ h, 0 ≤ h → h ≠ c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
    HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g
  /-- At most two low levels at every field, on every torus of even size. -/
  two_levels : ∀ h, 0 ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ] (E₀ : ℝ)
    (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
    IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h E₀ f →
    ∀ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
      (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
        (hypercubicSquares (2 * ℓ) d) a b J h f⟫_ℂ < (E₀ + g) * ‖f‖ ^ 2) →
      Module.finrank ℂ W ≤ 2
  /-- **The transition on a finite torus**: on every large torus of even size there is a field `h_L`
  near `c` at which two levels are exponentially close, and one ground state with a gap at every
  field that is not within the width of `h_L`. -/
  rounding : ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
    ∃ h_L : ℝ, 0 ≤ h_L ∧ |h_L - c| < δ ∧
      (∀ h, 0 ≤ h → r / (d * (2 * ℓ) ^ d) ≤ |h - h_L| →
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) ∧
      cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L)
          (TwoFieldCut.low G (Link (2 * ℓ) d)) =
        cutTop (eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L)
          (TwoFieldCut.high G (Link (2 * ℓ) d)) ∧
      ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (2 * ℓ) d → G)),
        IsLowestTwoField (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h_L E₀ f ∧
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Link (2 * ℓ) d → G)), Module.finrank ℂ W = 2 ∧
          ∀ f ∈ W, RCLike.re ⟪f, twoFieldHamiltonian (hypercubicTorus (2 * ℓ) d)
            (hypercubicSquares (2 * ℓ) d) a b J h_L f⟫_ℂ ≤
              (E₀ + 6 * (d * a + squaresPerVertex d * b + J + d * h_L) * (2 * ℓ) ^ (2 * d) *
                Real.exp (-((2 * ℓ) ^ (d - 1) / 16))) * ‖f‖ ^ 2
  /-- No uniform gap around the corner. -/
  not_hasGap : ∀ g' r : ℝ, 0 < g' → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧
    L ≠ 0 ∧ ∀ [NeZero L],
      ¬ HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) a b J h g'

/-- The statements hold with a smaller gap. -/
theorem IsTransition.mono_gap {e : ℝ → ℝ} {a b J ε g g' r c : ℝ}
    (H : IsTransition G d e a b J ε g' r c) (hg : g ≤ g') : IsTransition G d e a b J ε g r c :=
  { H with
    hasGap := fun h hh hne ↦
      let ⟨L₀, h1⟩ := H.hasGap h hh hne
      ⟨L₀, fun ℓ _ hℓ ↦ (h1 ℓ hℓ).mono hg⟩
    two_levels := fun h hh ℓ _ E₀ f hf W hW ↦ H.two_levels h hh ℓ E₀ f hf W fun f hfW hf0 ↦
      (hW f hfW hf0).trans_le (by gcongr)
    rounding := fun δ hδ ↦
      let ⟨L₀, h1⟩ := H.rounding δ hδ
      ⟨L₀, fun ℓ _ hℓ ↦
        let ⟨h_L, h2, h3, h4, h5⟩ := h1 ℓ hℓ
        ⟨h_L, h2, h3, fun h hh hfar ↦ (h4 h hh hfar).mono hg, h5⟩⟩ }

/-- **The density of the plaquettes**, from that of the links with `g_e ≠ 1`. -/
theorem density_of_fieldMean (hd : 2 ≤ d) {K s a b J h h_c ε η : ℝ} (hK : 1 ≤ K) (hs : 0 < s)
    (hsa : s ≤ a) (hsb : s ≤ b) (hsJ : s ≤ J) (haK : a ≤ K * s) (hJK : J ≤ K * s)
    (hab : s ≤ K * (d * a - squaresPerVertex d * b)) (hη : 13 * d * K ^ 2 * η ≤ ε)
    (hq : 1 / √(Fintype.card G) ≤ η) (hη1 : η ≤ 1)
    (hc : |h_c - (d * a + J - squaresPerVertex d * b) / d| ≤
      2 * (1 / √(Fintype.card G)) * (d * a + J) / d) (hh : 0 ≤ h) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {E₀ : ℝ} {f : EuclideanSpace ℂ (Link L d → G)}
    (hf : IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) :
    (h < h_c → 1 - 2 * η ≤ fieldMean f →
      1 - ε ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) ∧
    (fieldMean f ≤ 2 * η → vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε) := by
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ 1 / √(Fintype.card G : ℝ) := by positivity
  have hη0 := hq0.trans hq
  have hD : 1 ≤ squaresPerVertex d := by unfold squaresPerVertex; nlinarith
  obtain ⟨-, ⟨hv0, hv1⟩, -, hfm0, hfm1⟩ := means_mem (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) f
  set v := vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f with hv
  have hdK : d * a ≤ d * (K * s) := mul_le_mul_of_nonneg_left haK hd0.le
  have hKs : 0 < K * s := by positivity
  have hJd : J ≤ d * (K * s) := hJK.trans (le_mul_of_one_le_left hKs.le (by linarith))
  refine ⟨fun hlt hfm ↦ ?_, fun hfm ↦ ?_⟩
  · have h1 := one_sub_vortexMean_le hd hL ha.le hb.le hJ.le hh hf
    rw [← hv] at h1
    have h2 : d * h ≤ 6 * (d * (K * s)) := by
      have h3 := (abs_le.1 hc).2
      have h4 : d * (h_c - (d * a + J - squaresPerVertex d * b) / d) =
          d * h_c - (d * a + J - squaresPerVertex d * b) := by field_simp
      have h5 : d * (2 * (1 / √(Fintype.card G : ℝ)) * (d * a + J) / d) =
          2 * (1 / √(Fintype.card G : ℝ)) * (d * a + J) := by field_simp
      have h6 := mul_le_mul_of_nonneg_left h3 hd0.le
      rw [h4, h5] at h6
      have h7 : 1 / √(Fintype.card G : ℝ) * (d * a + J) ≤ 1 * (d * a + J) :=
        mul_le_mul_of_nonneg_right (hq.trans hη1) (by positivity)
      have h8 : 0 ≤ squaresPerVertex d * b := by positivity
      have h9 := mul_le_mul_of_nonneg_left hlt.le hd0.le
      linarith
    have h3 : d * a * (1 / √(Fintype.card G : ℝ)) ≤ d * (K * s) * η := by gcongr
    have h4 : d * h * (1 - fieldMean f) ≤ 6 * (d * (K * s)) * (2 * η) :=
      mul_le_mul h2 (by linarith) (by linarith) (by positivity)
    have h5 := mul_le_mul_of_nonneg_right hab (sub_nonneg.2 hv1)
    have h6 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h3 h4)) hK0.le
    have h7 := mul_le_mul_of_nonneg_left hη hs.le
    have h8 : s * (1 - v) ≤ s * ε := by nlinarith
    linarith [le_of_mul_le_mul_left h8 hs]
  · have h1 := vortexMean_le hd hL ha.le hb.le hJ.le hh hf
    rw [← hv] at h1
    have h2 : s * v ≤ squaresPerVertex d * b * v := mul_le_mul_of_nonneg_right
      (hsb.trans (le_mul_of_one_le_left hb.le hD)) hv0
    have h3 : (d * a + J) * (1 / √(Fintype.card G : ℝ) + fieldMean f) ≤
        2 * (d * (K * s)) * (3 * η) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h4 : 6 * d * K * η ≤ 13 * d * K ^ 2 * η := by
      have h5 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
      gcongr
      norm_num
    have h7 := mul_le_mul_of_nonneg_left (h4.trans hη) hs.le
    have h8 : s * v ≤ s * ε := by linarith
    exact le_of_mul_le_mul_left h8 hs

/-- The order of the group from which on its tenth root is at least two. -/
theorem exists_order_root : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → 2 ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
  eventually_atTop.1 (((tendsto_rpow_atTop (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop _))

omit [DecidableEq G] in
/-- A field above `h_c + s` is at least at the distance `s / 2` from `h*`. -/
theorem far_field (hd : 2 ≤ d) {K s a b J h h_c η : ℝ} (hs : 0 < s) (hsa : s ≤ a) (hsJ : s ≤ J)
    (haK : a ≤ K * s) (hJK : J ≤ K * s) (hq : 1 / √(Fintype.card G) ≤ η)
    (hη : 8 * K * η ≤ 1)
    (hc : |h_c - (d * a + J - squaresPerVertex d * b) / d| ≤
      2 * (1 / √(Fintype.card G)) * (d * a + J) / d) (hh : h_c + s ≤ h) :
    s / 2 ≤ |h - (d * a + J - squaresPerVertex d * b) / d| := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hJ := hs.trans_le hsJ
  have ha := hs.trans_le hsa
  have h1 : (d * a + J) / d ≤ 2 * (K * s) := by
    rw [div_le_iff₀ hd0]
    nlinarith
  have h2 : 2 * (1 / √(Fintype.card G : ℝ)) * (d * a + J) / d ≤ s / 2 := by
    have h3 : 0 ≤ (d * a + J) / d := by positivity
    have h4 : 0 ≤ 1 / √(Fintype.card G : ℝ) := by positivity
    have hη0 := h4.trans hq
    calc _ = 2 * (1 / √(Fintype.card G : ℝ)) * ((d * a + J) / d) := by ring
      _ ≤ 2 * η * (2 * (K * s)) := by gcongr
      _ = 8 * K * η * (s / 2) := by ring
      _ ≤ 1 * (s / 2) := mul_le_mul_of_nonneg_right hη (by linarith)
      _ = _ := one_mul _
  have h3 := (abs_le.1 (hc.trans h2)).1
  exact le_trans (by linarith) (le_abs_self _)

/-- **The gap at the fields above `h_c + s`**, on every torus of even size. -/
theorem exists_gap_far (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 ≤ K → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ h_c : ℝ,
    |h_c - (d * a + J - squaresPerVertex d * b) / d| ≤
      2 * (1 / √(Fintype.card G)) * (d * a + J) / d →
    ∀ h, 0 ≤ h → h_c + s ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ],
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
        (c * (s / K)) := by
  obtain ⟨c, hc, H⟩ := exists_gap hd
  refine ⟨c / 2, by positivity, fun K hK ↦ ?_⟩
  have hK0 : 0 < K := by linarith
  obtain ⟨q₁, hq₁⟩ := H K hK
  obtain ⟨q₂, hq₂⟩ := exists_order_root
  obtain ⟨n, hn⟩ := exists_nat_gt ((8 * K) ^ 2)
  refine ⟨max q₁ (max q₂ n), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab h_c hhc h hh hbig ℓ
    _ ↦ ?_⟩
  simp only [max_le_iff] at hG
  obtain ⟨hG1, hG2, hG3⟩ := hG
  have hq : 1 / √(Fintype.card G : ℝ) ≤ 1 / (8 * K) := one_div_le_one_div_of_le (by positivity)
    (Real.le_sqrt_of_sq_le (hn.le.trans (Nat.cast_le.2 hG3)))
  have h1 := far_field hd hs hsa hsJ haK hJK hq (mul_one_div_cancel (by positivity)).le hhc hbig
  refine (hq₁ G hG1 s a b J hs hsa hsb hsJ haK hJK hab h hh (le_trans ?_ h1) ℓ).mono ?_
  · exact div_le_div_of_nonneg_left hs.le two_pos (hq₂ _ hG2)
  · have h2 : s / K / 2 ≤ min (s / K) |h - (d * a + J - squaresPerVertex d * b) / d| :=
      le_min (half_le_self (by positivity)) ((div_le_div_of_nonneg_right
        (div_le_self hs.le hK) two_pos.le).trans h1)
    calc c / 2 * (s / K) = c * (s / K / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le

/-- **Confinement and the Higgs regime, for groups of large order, in every dimension `d ≥ 2`.** Let
`D = d (d - 1) / 2`, `a, b, J ≥ s > 0`, `a, J ≤ K s` and `d a - D b ≥ s / K`, and let `e h` be the
limit of the lowest energy per vertex. There is one field `h_c` with the properties
`LGT.Hypercubic.IsTransition`, with the gap `c s / K` and the width `s / (d L ^ d)`. The number
`c > 0` depends on `d` only. -/
theorem exists_isTransition (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K ε : ℝ, 1 ≤ K → 0 < ε → ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) → ∀ e : ℝ → ℝ,
    (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) →
    ∃ h_c : ℝ, IsTransition G d e a b J ε (c * (s / K)) s h_c := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_gap_far hd
  obtain ⟨c₂, hc₂, H₂⟩ := exists_two_levels hd
  obtain ⟨c₃, hc₃, H₃⟩ := exists_gap_of_jump hd
  obtain ⟨c₄, hc₄, H₄⟩ := exists_rounding hd
  obtain ⟨c, hc0, h01, h02, h03, h04, h05⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ ∧
      c ≤ c₄ ∧ c ≤ 1 / 128 :=
    ⟨min c₁ (min c₂ (min c₃ (min c₄ (1 / 128)))), by positivity, by simp, by simp, by simp,
      by simp, by simp⟩
  refine ⟨c, hc0, fun K ε hK hε ↦ ?_⟩
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 < K := by linarith
  have hN : 1 ≤ 13 * d * K ^ 2 := by
    have := one_le_pow₀ hK (n := 2)
    nlinarith
  obtain ⟨q₂, hq₂⟩ := H₂ K hK
  obtain ⟨q₃, hq₃⟩ := H₃ K hK
  obtain ⟨q₁, hq₁⟩ := H₁ K hK
  obtain ⟨q₅, hq₅⟩ := H₄ K hK
  set η := min ε (1 / 256) / (13 * d * K ^ 2) with hη
  have hm0 : 0 < min ε (1 / 256) := lt_min hε (by norm_num)
  have hη0 : 0 < η := by positivity
  have hηm : 13 * d * K ^ 2 * η = min ε (1 / 256) := by rw [hη]; field_simp
  have hη2 : 2 * η ≤ min ε (1 / 256) := by
    rw [← hηm]
    refine mul_le_mul_of_nonneg_right ?_ hη0.le
    have := one_le_pow₀ hK (n := 2)
    nlinarith
  have hηε : 2 * η ≤ ε := hη2.trans (min_le_left _ _)
  have hη1 : 2 * η ≤ 1 / 256 := hη2.trans (min_le_right _ _)
  obtain ⟨q₄, hq₄⟩ := exists_corner_field hd K hη0 (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / η) ^ 2)
  refine ⟨max (max (max q₂ n) q₁) (max q₃ (max q₄ q₅)), fun G _ _ _ hG s a b J hs hsa hsb hsJ
    haK hJK hab e he ↦ ?_⟩
  simp only [max_le_iff] at hG
  obtain ⟨⟨⟨hG2, hGn⟩, hG1⟩, hG3, hG4, hG5⟩ := hG
  have hq : 1 / √(Fintype.card G : ℝ) ≤ η := by
    have h1 : 1 / η ≤ √(Fintype.card G : ℝ) :=
      Real.le_sqrt_of_sq_le (hn.le.trans (Nat.cast_le.2 hGn))
    rw [div_le_iff₀ hη0] at h1
    rw [div_le_iff₀ (by have := Fintype.card_pos (α := G); positivity)]
    linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have hDb : squaresPerVertex d * b ≤ d * a := by
    have := (pos_iff_pos_of_mul_pos (hs.trans_le hab)).1 hK0
    linarith
  obtain ⟨h_c, hhc0, hhc, hj1, hj2, hden⟩ := hq₄ G hG4 a b J ha hb hJ
    ((max_le haK hJK).trans (mul_le_mul_of_nonneg_left (le_min (le_min hsa hsb) hsJ) hK0.le)) e he
  rw [min_eq_right hDb] at hhc
  have hj1' : ∀ δ, η ≤ δ → ∀ x y, 0 ≤ x → x < y → y < h_c →
      d * (1 - δ) * (y - x) ≤ e y - e x := fun δ hδ x y hx hxy hy ↦
    le_trans (by have := sub_pos.2 hxy; gcongr) (hj1 x y hx hxy hy)
  have hj2' : ∀ δ, η ≤ δ → ∀ x y, h_c < x → x < y → e y - e x ≤ d * δ * (y - x) :=
    fun δ hδ x y hx hxy ↦ (hj2 x y hx hxy).trans (by have := sub_pos.2 hxy; gcongr)
  have hgap : ∀ h, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
      HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
        (c * (s / K)) := fun h hh hne ↦ by
    obtain ⟨L₀, h1⟩ := hq₃ G hG3 s a b J hs hsa hsb hsJ haK hJK hab e h_c he hhc0
      (hj1' _ (by linarith)) (hj2' _ (by linarith)) h hh hne
    exact ⟨L₀, fun ℓ _ hℓ ↦ (h1 ℓ hℓ).mono
      (mul_le_mul_of_nonneg_right h03 (by positivity))⟩
  have hg0 : 0 < c * (s / K) := by positivity
  have hgs : 128 * (c * (s / K)) ≤ s := by
    have h1 := mul_le_mul_of_nonneg_right h05 (by positivity : 0 ≤ s / K)
    have h2 := div_le_self hs.le hK
    linarith
  have hbig : ∀ h, h_c + s ≤ h → ∀ (ℓ : ℕ) [NeZero ℓ], HasGapTwoField G
      (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h (c * (s / K)) :=
    fun h hh ℓ _ ↦ (hq₁ G hG1 s a b J hs hsa hsb hsJ haK hJK hab h_c hhc h (by linarith) hh ℓ).mono
      (mul_le_mul_of_nonneg_right h01 (by positivity))
  refine ⟨h_c, hhc0, hhc, hj1' ε (by linarith), hj2' ε (by linarith), fun h hh ↦ ?_, hgap,
    fun h hh ℓ _ E₀ f hf W hW ↦ ?_, fun δ hδ ↦ ?_, fun g r hg hr L₀ ↦
      exists_not_hasGap_of_jump hd he hhc0 (by linarith) hj1 hj2 hg hr L₀⟩
  · filter_upwards [hden h η hh hη0, eventually_ge_atTop 2] with L h1 hL _ E₀ f hf
    obtain ⟨h2, h3⟩ := h1 E₀ f hf
    obtain ⟨h4, h5⟩ := density_of_fieldMean hd hK hs hsa hsb hsJ haK hJK hab
      (hηm.le.trans (min_le_left _ _)) hq (by linarith) hhc hh hL hf
    exact ⟨fun h6 ↦ ⟨h4 h6 (by linarith [h2 h6]), by linarith [h2 h6]⟩,
      fun h6 ↦ ⟨h5 (by linarith [h3 h6]), by linarith [h3 h6]⟩⟩
  · refine hq₂ G hG2 s a b J hs hsa hsb hsJ haK hJK hab h hh ℓ E₀ f hf W fun f hfW hf0 ↦
      (hW f hfW hf0).trans_le ?_
    have h3 := mul_le_mul_of_nonneg_right h02 (by positivity : 0 ≤ s / K)
    gcongr
  · obtain ⟨L₀, h1⟩ := hq₅ G hG5 s a b J hs hsa hsb hsJ haK hJK hab h_c _ hhc0 hg0
      (mul_le_mul_of_nonneg_right h04 (by positivity)) (fun h hh ↦ by
        filter_upwards [hden h η hh hη0] with L h1 _ E₀ f hf
        obtain ⟨h2, h3⟩ := h1 E₀ f hf
        exact ⟨fun h6 ↦ by linarith [h2 h6], fun h6 ↦ by linarith [h3 h6]⟩) hgap hbig δ hδ
    refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
    obtain ⟨h_L, h2, h3, h4, h5⟩ := h1 ℓ hℓ
    exact ⟨h_L, h2, h3, fun h hh hfar ↦ h4 h hh (le_trans (by gcongr) hfar), h5⟩

/-- **The phase diagram in the field `h`**, for a finite group of large order, abelian or not, in
every dimension `d ≥ 2`. Let `D = d (d - 1) / 2`, `a, b, J ≥ s > 0`, `a, J ≤ K s` and
`d a - D b ≥ s / K`, and let `h* = (d a + J - D b) / d`. The energy per vertex converges to a number
`e h`, and there is one field `h_c > 0` near `h*` such that (`LGT.Hypercubic.IsTransition`)

* the slope of `e` is at least `d (1 - ε)` below `h_c` and at most `d ε` above;
* in all lowest states of large tori the densities of the plaquettes with nontrivial holonomy and of
  the links with `g_e ≠ 1` are at least `1 - ε` for `h < h_c`, and at most `ε` for `h > h_c`;
* **for every `h ≥ 0` other than `h_c` there is one ground state on all tori `(ℤ/2ℓ)^d` with
  `2 ℓ ≥ L₀(h)`, with a gap of at least `c s / K`**;
* for every `h ≥ 0` at most two levels are below `E₀ + c s / K`;
* **for every `δ > 0` and every even `L ≥ L₀(δ)` there is a field `h_L` with `|h_L - h_c| < δ` at
  which two levels are at most `E₀ + 6 (d a + D b + J + d h_L) L ^ (2 d) e^{- L ^ (d - 1) / 16}`,
  and at every field `h ≥ 0` with `|h - h_L| ≥ s / (d L ^ d)` there is one ground state on `(ℤ/L)^d`
  with a gap of at least `c s / K`**;
* for all `g, r > 0` there are `h` with `|h - h_c| < r` and arbitrarily large tori on which there is
  not one ground state with a gap of at least `g`.

For every `h ≥ 0` outside of the window `|h - h*| < s |G| ^ (-1/10)` and every `ℓ ≥ 1` there is one
ground state on `(ℤ/2ℓ)^d`, with a gap of at least `c min (s / K) |h - h*|`. The number `c > 0`
depends on `d` only. -/
theorem exists_phase_diagram (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K ε : ℝ, 1 ≤ K → 0 < ε → ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s →
    s ≤ K * (d * a - squaresPerVertex d * b) →
    (∃ (e : ℝ → ℝ) (h_c : ℝ), (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) ∧
      IsTransition G d e a b J ε (c * (s / K)) s h_c) ∧
    ∀ h, 0 ≤ h → let y := |h - (d * a + J - squaresPerVertex d * b) / d|
      s / (Fintype.card G : ℝ) ^ (1 / 10 : ℝ) ≤ y → ∀ (ℓ : ℕ) [NeZero ℓ],
        HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h
          (c * min (s / K) y) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_gap hd
  obtain ⟨c₂, hc₂, H₂⟩ := exists_isTransition hd
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun K ε hK hε ↦ ?_⟩
  obtain ⟨q₁, hq₁⟩ := H₁ K hK
  obtain ⟨q₂, hq₂⟩ := H₂ K ε hK hε
  have hK0 : 0 < K := by linarith
  refine ⟨max q₁ q₂, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨e₀, he₀⟩ := exists_energyDensity G (d := d) (by omega)
    have he : ∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e₀ a b J h) := fun h hh ↦
      he₀ a b J h (hs.le.trans hsa) (hs.le.trans hsb) (hs.le.trans hsJ) hh
    obtain ⟨h_c, h1⟩ := hq₂ G ((le_max_right _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab _ he
    exact ⟨_, h_c, he, h1.mono_gap
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))⟩
  · intro h hh y hwin ℓ _
    exact (hq₁ G ((le_max_left _ _).trans hG) s a b J hs hsa hsb hsJ haK hJK hab h hh hwin ℓ).mono
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min (by positivity) (abs_nonneg _)))

end LGT.Hypercubic

end
