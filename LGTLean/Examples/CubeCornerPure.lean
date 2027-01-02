/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCorner
import LGTLean.Models.PureGauge.PureInMatter

/-!
# A corner of the ground-state energy of the pure gauge theory in every dimension

Let `G` be a finite group, abelian or not, and `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` on the
gauge-invariant states of the torus `(ℤ/L)^d`, `d ≥ 2`.

* `LGT.Hypercubic.exists_corner_pure`: **for all finite groups of large order the lowest energy per
  vertex, as a function of `b`, has exactly one corner `b_c`**, near `2 a / (d - 1)`. Before `b_c`
  nearly all plaquettes have nontrivial holonomy in all gauge-invariant ground states of large tori,
  and after it nearly none.

*Proof.* This is the theory with a matter field for `h = 0`, with the energy `J = a` of a charge
(`LGT.GroupElement.IsPhysicalGround.isLowestTwoField`), and
`LGT.Hypercubic.exists_corner_plaquette`.

The error is at most `C |G| ^ (-1 / (48 · 2 ^ d))` (`LGT.Hypercubic.exists_corner_pure_rate`).
That the limit of the energy per vertex exists is `LGT.Hypercubic.exists_pureEnergyDensity`, in
`LGTLean/Examples/CubeCornerLimit.lean`. For `d = 2` see also
`LGT.GroupElement.exists_corner_large_group`.

**What is not proved.** Nothing on gaps, on the number of the ground states, or on a string tension,
and the order of the group is not computed.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

variable (G) in
/-- **`x` is the lowest energy per vertex of the gauge-invariant states** in the limit of large
tori. -/
def IsPureEnergyDensity (d : ℕ) (a b x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∃ φ : PureState ℂ G (Fin d → ZMod L) (Link L d),
      IsPhysicalGround (hypercubicTorus L d) (hypercubicSquares L d) a b (E₀ L) φ) →
    Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- The energy of the pure theory is that of the theory with matter for `h = 0`. -/
theorem IsPureEnergyDensity.isEnergyDensity {a b J x : ℝ} (H : IsPureEnergyDensity G d a b x)
    (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) : IsEnergyDensity G d a b J 0 x := fun E₀ hE ↦ by
  refine H E₀ fun L _ hL ↦ ?_
  obtain ⟨f, hf⟩ := hE L hL
  obtain ⟨E₁, φ, hφ, -⟩ :=
    exists_isPhysicalGround G (hypercubicTorus L d) (hypercubicSquares L d) a b
  have h1 := hφ.isLowestTwoField ha hb hJ
  have h2 := hf.energy_le_add h1
  have h3 := h1.energy_le_add hf
  simp only [sub_self, zero_mul, add_zero] at h2 h3
  exact ⟨φ, le_antisymm h2 h3 ▸ hφ⟩

/-- **The corner with a power of the order of the group**: as `LGT.Hypercubic.exists_corner_pure`,
with `ε = C |G| ^ (-1 / (48 · 2 ^ d))`, and for every larger `ε ≤ 1/4`. The number `C` depends on
`d` only. -/
theorem exists_corner_pure_rate (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a : ℝ, 0 < a → ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureEnergyDensity G d a b (e b)) →
    ∃ b_c : ℝ, 0 < b_c ∧ |b_c - 2 * a / (d - 1)| ≤ 4 * a / ((d - 1) * √(Fintype.card G)) ∧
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
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hD0 := squaresPerVertex_pos hd
  obtain ⟨C, hC, q₀, hq₀⟩ := exists_corner_plaquette_rate hd d
  refine ⟨C, hC, q₀, fun G _ _ _ hG ε hCε hε4 a ha e he ↦ ?_⟩
  have hmin : min (d * a + d * 0) (d * a + a) = d * a := by
    rw [mul_zero, add_zero]
    exact min_eq_left (by linarith)
  have hs : 2 * a / (d - 1) = (d * a) / squaresPerVertex d := by
    unfold squaresPerVertex
    field_simp
  have hs0 : 0 < 2 * a / (d - 1) := by positivity
  have hK : max a a ≤ d * min (min a a) (2 * a / (d - 1)) := by
    rw [max_self, min_self]
    have h1 : a ≤ d * a := le_mul_of_one_le_left ha.le (by linarith)
    have h2 : a ≤ d * (2 * a / (d - 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hd1]
      nlinarith
    rcases min_choice a (2 * a / (d - 1)) with h | h <;> rw [h] <;> assumption
  obtain ⟨c, hc0, hc, h1, h2, h3⟩ := hq₀ G hG ε hCε hε4 a a 0 (2 * a / (d - 1)) ha ha le_rfl hs0
    (by rw [hmin, mul_zero, sub_zero, hs]) hK e fun b hb ↦ (he b hb).isEnergyDensity ha hb ha
  refine ⟨c, hc0, hc.trans (le_of_eq ?_), h1, h2, fun b δ hb hδ ↦ ?_⟩
  · have hq : (0 : ℝ) < √(Fintype.card G) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    rw [hmin]
    unfold squaresPerVertex
    field_simp
    ring
  · filter_upwards [h3 b δ hb hδ] with L h4 _ E₀ φ hφ
    obtain ⟨h5, h6⟩ := h4 E₀ _ (hφ.isLowestTwoField ha hb ha)
    have h7 : vortexNumber (hypercubicTorus L d) (hypercubicSquares L d) φ =
        squaresPerVertex d * L ^ d *
          vortexMean (hypercubicTorus L d) (hypercubicSquares L d) (waveEquiv _ _ _ φ) := by
      rw [(numbers_eq hφ.ne_zero).2, (cards_hypercubic (L := L) hd).2.2, squaresPerVertex]
    have h8 : 0 ≤ squaresPerVertex d * (L : ℝ) ^ d := by positivity
    rw [h7]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left (h5 h) h8, fun h ↦ mul_le_mul_of_nonneg_left (h6 h) h8⟩

/-- **A corner of the energy of the pure gauge theory in every dimension `d ≥ 2`**, for all finite
groups of large order, abelian or not. For `0 < ε ≤ 1/4` there is `q₀` such that for every finite
group `G` with at least `q₀` elements, every `a > 0` and the lowest energy `e b` per vertex of the
gauge-invariant states in the limit of large tori there is one `b_c > 0` with
`|b_c - 2 a / (d - 1)| ≤ 4 a / ((d - 1) √|G|)`, such that

* with `D = d (d - 1) / 2`, all slopes of `e` before `b_c` are at least `D (1 - ε)` and all slopes
  after it at most `D ε`;
* for `b < b_c` every gauge-invariant ground state of a large torus has in the mean at least
  `D L^d (1 - ε - δ)` plaquettes with nontrivial holonomy, of `D L^d`, and for `b > b_c` at most
  `D L^d (ε + δ)`, for every `δ > 0`. -/
theorem exists_corner_pure (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a : ℝ, 0 < a → ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureEnergyDensity G d a b (e b)) →
    ∃ b_c : ℝ, 0 < b_c ∧ |b_c - 2 * a / (d - 1)| ≤ 4 * a / ((d - 1) * √(Fintype.card G)) ∧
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
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_corner_pure_rate hd
  obtain ⟨q₂, hq₂⟩ := exists_order_rpow d C hε
  exact ⟨max q₁ q₂, fun G _ _ _ hG ↦ hq₁ G ((le_max_left _ _).trans hG) ε
    (hq₂ _ ((le_max_right _ _).trans hG)) hε4⟩

end LGT.Hypercubic

end
