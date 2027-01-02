/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Examples.StrongFieldDimensions
import LGTLean.Net.SlopeJump

/-!
# The line of first-order transitions in every space dimension

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus `(ℤ/L)^d`, `d ≥ 2`, for a finite group `G`, abelian or not. Let `m = max(b, J)`
and let `d m / 2 ≤ a ≤ K m`.

* `LGT.Hypercubic.exists_transition_line`: for a group of large order there is a curve `a ↦ h_c(a)`,
  Lipschitz continuous and near the line `h = (d a + J - D b) / d`, `D = d (d - 1) / 2`. On it the
  slope of the energy per vertex and the densities of the plaquettes with nontrivial holonomy and of
  the links with `g_e ≠ 1` jump, from confinement to the Higgs regime. At every other point there is
  one ground state with a gap that depends neither on the point nor on the size of the torus. The
  two sides are joined by a path around the end of the curve, in a region with a uniform gap, where
  the energy is differentiable and the local expectations are Lipschitz continuous.

For `d = 2` this is `LGT.GroupElement.exists_transition_line` in
`LGTLean/Examples/TransitionLine.lean`, with other constants.

**What is not proved.** Where the curve ends, and what happens at the end. The gap off the curve is
for tori of even size from a size on that depends on the point, and may grow near the curve. On the
curve there are at most two low levels, and nothing more is proved. Smaller corners, with a jump of
the slope by at most `d ε`, are not excluded at the points with a gap that are not in the region of
the path. The order of the group and the gap are not computed.
-/

open Finset Filter Topology ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Hypercubic

open GroupElement ProductVacuum

variable {d : ℕ}

/-- **One transition for each `a`** with `d max(b, J) / 2 ≤ a ≤ K max(b, J)`. -/
theorem exists_isTransition_of_le (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K ε : ℝ, 1 ≤ K → 0 < ε →
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J → d * max b J / 2 ≤ a → a ≤ K * max b J →
    ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) →
    ∃ h_c, IsTransition G d e a b J ε (c * (min b J / K ^ 2)) (min b J) h_c := by
  obtain ⟨c, hc, H⟩ := exists_isTransition hd
  refine ⟨c, hc, fun K ε hK hε ↦ ?_⟩
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  obtain ⟨q₀, hq₀⟩ := H (K ^ 2) ε hK2 hε
  refine ⟨q₀, fun G _ _ _ hG a b J hb hJ hbJ hma haK e he ↦ ?_⟩
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set m := max b J with hm
  set s := min b J with hs
  have hbm : b ≤ m := le_max_left _ _
  have hJm : J ≤ m := le_max_right _ _
  have hm0 : 0 < m := hb.trans_le hbm
  have hs0 : 0 < s := lt_min hb hJ
  have hsb : s ≤ b := min_le_left _ _
  have hsm : s ≤ m := hsb.trans hbm
  have hma' : m ≤ a := le_trans (by nlinarith) hma
  have hKs : K * m ≤ K ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hbJ (by linarith : 0 ≤ K)
    rwa [← mul_assoc, ← sq] at this
  have hab : s ≤ d * a - squaresPerVertex d * b := by
    have h1 := mul_le_mul_of_nonneg_left hma (by linarith : (0 : ℝ) ≤ d)
    have h2 := mul_le_mul_of_nonneg_left hbm (squaresPerVertex_pos hd).le
    have h3 : squaresPerVertex d * m = d * (d * m / 2) - d * m / 2 := by
      unfold squaresPerVertex
      ring
    nlinarith
  exact hq₀ G hG s a b J hs0 (hsm.trans hma') hsb (min_le_right _ _) (haK.trans hKs)
    (hJm.trans ((le_mul_of_one_le_left hm0.le hK).trans hKs))
      (hab.trans (le_mul_of_one_le_left (hs0.le.trans hab) hK2)) e he

/-- **The line of first-order transitions between confinement and the Higgs regime**, with a gap on
both sides and a way around its end, for every finite group of large order, abelian or not, in every
dimension `d ≥ 2`.

There is `c > 0`, which depends on `d` only, such that the following holds for `K > 2 C_d`
(`LGT.GroupElement.dimensionConstant`) and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite
group `G` with at least `q₀` elements and all `b, J > 0` with `m = max(b, J) ≤ K min(b, J)` the
limit `e (a, h)` of the lowest energy per vertex exists, and with the region `W` of strong fields
(`LGT.GroupElement.dimensionRegion`):

* For every `a` with `d m / 2 ≤ a ≤ K m` there is one corner `h_c(a)` of `h ↦ e (a, h)`, with the
  properties `LGT.Hypercubic.IsTransition`: the slope and the densities jump, and at every
  `h ≠ h_c(a)` there is one ground state with the gap `c min(b, J) / K²` on all tori of large even
  size.
* `|h_c(a') - h_c(a)| ≤ 2 |a' - a| / (1 - 2 ε)`.
* `a/2 < h_c(a) < 2 a` for `a = K m`, and the points `(a, a/2)` and `(a, 2a)` on the two sides are
  joined by a path in `W`.
* At every point of `W` there is one ground state with a gap of at least `m` on every torus with
  `L ≥ 2`, and `e` is differentiable in every direction.
* For every `p ∈ W` the expectations of all local operators in the lowest states of the tori
  converge to numbers `ω p B A`, which are Lipschitz continuous in `p`. -/
theorem exists_transition_line (hd : 2 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ K ε : ℝ,
    2 * dimensionConstant d < K → 0 < ε → ε ≤ 1 / 4 → ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let m := max b J
    let W := dimensionRegion G d b J
    ∃ (e : ℝ × ℝ → ℝ) (h_c : ℝ → ℝ),
      (∀ a h, 0 ≤ a → 0 ≤ h → IsEnergyDensity G d a b J h (e (a, h))) ∧
      (∀ a ∈ Set.Icc (d * m / 2) (K * m),
        IsTransition G d (fun h ↦ e (a, h)) a b J ε (c * (min b J / K ^ 2)) (min b J)
          (h_c a)) ∧
      (∀ a ∈ Set.Icc (d * m / 2) (K * m), ∀ a' ∈ Set.Icc (d * m / 2) (K * m),
        |h_c a' - h_c a| ≤ 2 * |a' - a| / (1 - 2 * ε)) ∧
      (K * m / 2 < h_c (K * m) ∧ h_c (K * m) < 2 * (K * m) ∧
        JoinedIn W (K * m, K * m / 2) (K * m, 2 * (K * m))) ∧
      (∀ p ∈ W, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
          HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 m) ∧
        ∀ x y : ℝ, ∃ e', HasDerivAt (fun t ↦ e (p.1 + t * x, p.2 + t * y)) e' 0) ∧
      ∃ ω : ℝ × ℝ → ∀ B : Finset (IntLink d), Matrix (↥B → G) (↥B → G) ℂ → ℂ,
        (∀ p ∈ W, IsLimitMean G (fun L _ ↦ hypercubicPatch d L) linkRadius (2 * d) b J p (ω p)) ∧
        ∀ p ∈ W, ∀ p' ∈ W, ∀ (B : Finset (IntLink d)) (A : Matrix (↥B → G) (↥B → G) ℂ)
          (s : Finset ↥B), A ∈ supportedOperators (fun _ : ↥B ↦ G) s →
            ‖ω p' B A - ω p B A‖ ≤ 4 * localBound (2 * d) s.card ‖A‖ * (dist p' p / m) := by
  obtain ⟨c, hc, H⟩ := exists_isTransition_of_le hd
  refine ⟨c, hc, fun K ε hK hε hε4 ↦ ?_⟩
  have hd1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hKd : 4 * d < K := (by linarith [two_mul_le_dimensionConstant d] :
    (4 : ℝ) * d ≤ 2 * dimensionConstant d).trans_lt hK
  obtain ⟨q₁, hq₁⟩ := H K ε (by linarith) hε
  obtain ⟨q₂, hq₂⟩ := exists_line_ends_dimensions hd hK hε
  refine ⟨max (max q₁ q₂) (32 ^ 2), fun G _ _ _ hG b J hb hJ hbJ ↦ ?_⟩
  obtain ⟨hG12, hG3⟩ := max_le_iff.1 hG
  obtain ⟨hG1, hG2⟩ := max_le_iff.1 hG12
  intro m W
  have hbm : b ≤ m := le_max_left _ _
  have hJm : J ≤ m := le_max_right _ _
  have hm : 0 < m := hb.trans_le hbm
  obtain ⟨hgap, ⟨e, he, hdiff⟩, hω, -⟩ := strong_region_dimensions G hd hb hJ
  have he' : ∀ a h, 0 ≤ a → 0 ≤ h → IsEnergyDensity G d a b J h (e (a, h)) := fun a h ha hh ↦
    he (a, h) ha hh
  have hpos : ∀ a ∈ Set.Icc (d * m / 2) (K * m), 0 ≤ a := fun a ha ↦
    le_trans (by positivity) ha.1
  have hex : ∀ a, ∃ h_c, a ∈ Set.Icc (d * m / 2) (K * m) →
      IsTransition G d (fun h ↦ e (a, h)) a b J ε (c * (min b J / K ^ 2)) (min b J) h_c :=
    fun a ↦ by
      by_cases ha : a ∈ Set.Icc (d * m / 2) (K * m)
      · obtain ⟨h_c, h1⟩ := hq₁ G hG1 a b J hb hJ hbJ ha.1 ha.2 (fun h ↦ e (a, h))
          fun h hh ↦ he' a h (hpos a ha) hh
        exact ⟨h_c, fun _ ↦ h1⟩
      · exact ⟨0, fun h ↦ absurd h ha⟩
  choose h_c hh_c using hex
  refine ⟨e, h_c, he', hh_c, fun a ha a' ha' ↦ ?_, ?_, fun p hp ↦ ⟨hgap p hp, hdiff p hp⟩, hω⟩
  · have h1 := hh_c a ha
    have h2 := hh_c a' ha'
    refine (SlopeJump.abs_corner_sub_le
      (mul_lt_mul_of_pos_left (by linarith : ε < 1 - ε) hd0) h1.pos.le
      h2.pos.le h1.slope_before h1.slope_after h2.slope_before h2.slope_after fun x hx ↦
        IsEnergyDensity.abs_sub_le hd (hpos a ha) (hpos a' ha') hb.le hJ.le hx
          (he' a x (hpos a ha) hx) (he' a' x (hpos a' ha') hx)).trans_eq ?_
    rw [show d * (1 - ε) - d * ε = d * (1 - 2 * ε) by ring,
      show 2 * (d * |a' - a|) = d * (2 * |a' - a|) by ring, mul_div_mul_left _ _ hd0.ne']
  · have hKm : 4 * d * m ≤ K * m := mul_le_mul_of_nonneg_right hKd.le hm.le
    have hdm : 2 * m ≤ d * m := mul_le_mul_of_nonneg_right hd1 hm.le
    have h1 := abs_le.1 (hh_c (K * m) ⟨by linarith, le_rfl⟩).place
    have h2 : (32 : ℝ) ≤ √(Fintype.card G : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hG3)
    have h3 : 1 / √(Fintype.card G : ℝ) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) h2
    have h4 : (d * (K * m) + J) / d ≤ 2 * (K * m) := by
      rw [div_le_iff₀ hd0]
      nlinarith
    have h5 : 2 * (1 / √(Fintype.card G : ℝ)) * (d * (K * m) + J) / d ≤ K * m / 8 := by
      have hKm0 : 0 ≤ K * m := le_trans (by positivity) hKm
      have h6 : 0 ≤ (d * (K * m) + J) / d := by positivity
      calc _ = 2 * (1 / √(Fintype.card G : ℝ)) * ((d * (K * m) + J) / d) := by ring
        _ ≤ 2 * (1 / 32) * (2 * (K * m)) := by gcongr
        _ = _ := by ring
    have h6 : (d * (K * m) + J - squaresPerVertex d * b) / d = K * m + J / d - (d - 1) / 2 * b := by
      unfold squaresPerVertex
      field_simp
    have h7 : 0 ≤ J / d := by positivity
    have h8 : J / d ≤ m := (div_le_self hJ.le (by linarith)).trans hJm
    have h9 : (d - 1) / 2 * b ≤ (d - 1) / 2 * m := mul_le_mul_of_nonneg_left hbm (by linarith)
    have h10 : 0 ≤ (d - 1) / 2 * b := mul_nonneg (by linarith) hb.le
    rw [h6] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2], (hq₂ G hG2 b J hb hJ hbJ).2⟩

end LGT.Hypercubic

end
