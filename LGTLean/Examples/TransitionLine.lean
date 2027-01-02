/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupSmoothPath
import LGTLean.Examples.TwoFieldOneLevel

/-!
# The line of first-order transitions, with a gap on both sides and an end

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the `L × L` torus, for a finite group with `q` elements, abelian or not. Let
`m = max(b, J)` and let `m ≤ a ≤ K m`.

* `LGT.GroupElement.exists_transition_line`: for a group of large order there is a curve
  `a ↦ h_c(a)`, Lipschitz continuous and near the line `h = (2a + J - b) / 2`. On it the slope of
  the energy per vertex and the densities of the plaquettes with nontrivial holonomy and of the
  links with `g_e ≠ 1` jump, from confinement to the Higgs regime. At every other point there is one
  ground state with a gap that depends neither on the point nor on the size of the torus. The two
  sides are joined by a path around the end of the curve, in a region with a uniform gap, where the
  energy is differentiable and the local expectations are Lipschitz continuous.
* `LGT.GroupElement.abs_corner_sub_le`: the corner of a function of two variables with bounded
  slopes in the first one depends on it in a Lipschitz continuous way.

**What is not proved.** Where the curve ends, and what happens at the end. The gap off the curve is
for tori of even size from a size on that depends on the point, and may grow near the curve; on the
curve the number of the ground states is not determined. For other dimensions see
`LGTLean/Examples/TransitionLineDimensions.lean`. Smaller corners, with a jump of the slope
by at most `2 ε`, are not excluded at the points with a gap that are not in the region of the path.
The order of the group is not computed, and it is enormous.
-/

open Finset Filter Topology ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

open ProductVacuum
open AbelianDuality (TorusLink)

/-- **Two functions with one corner each**, with slopes at least `A` before it and at most `B < A`
after it. If they differ by at most `D`, the corners differ by at most `2 D / (A - B)`. -/
theorem corner_sub_le {e e' : ℝ → ℝ} {c c' A B D : ℝ} (hAB : B < A) (hc : 0 ≤ c)
    (h1 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x))
    (h2 : ∀ x y, 0 ≤ x → x < y → y < c' → A * (y - x) ≤ e' y - e' x)
    (hD : ∀ x, 0 ≤ x → |e' x - e x| ≤ D) : c' - c ≤ 2 * D / (A - B) := by
  have hAB' : 0 < A - B := sub_pos.2 hAB
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 le_rfl)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  by_contra! h
  have h3 : 0 ≤ 2 * D / (A - B) := by positivity
  have h4 := h1 (c + η / 3) (c' - η / 3) (by linarith) (by linarith)
  have h5 := h2 (c + η / 3) (c' - η / 3) (by linarith) (by linarith) (by linarith)
  have h6 := abs_le.1 (hD (c + η / 3) (by linarith))
  have h7 := abs_le.1 (hD (c' - η / 3) (by linarith))
  have h8 : (A - B) * (c' - η / 3 - (c + η / 3)) ≤ 2 * D := by linarith [h6.1, h7.2]
  have h9 := (le_div_iff₀' hAB').2 h8
  linarith

/-- The corners of two functions that are near each other are near each other. -/
theorem abs_corner_sub_le {e e' : ℝ → ℝ} {c c' A B D : ℝ} (hAB : B < A) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → A * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ B * (y - x))
    (h1' : ∀ x y, 0 ≤ x → x < y → y < c' → A * (y - x) ≤ e' y - e' x)
    (h2' : ∀ x y, c' < x → x < y → e' y - e' x ≤ B * (y - x))
    (hD : ∀ x, 0 ≤ x → |e' x - e x| ≤ D) : |c' - c| ≤ 2 * D / (A - B) :=
  abs_le.2 ⟨by
    have := corner_sub_le hAB hc' h2' h1 fun x hx ↦ (abs_sub_comm _ _).trans_le (hD x hx)
    linarith, corner_sub_le hAB hc h2 h1' hD⟩

section Energy

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The lowest energies at two values of `a`, on one torus. -/
theorem lowest_sub_le {L : ℕ} [NeZero L] {a a' b J h E₀ E₀' : ℝ}
    {f f' : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hf : IsLowest a b J h E₀ f)
    (hf' : IsLowest a' b J h E₀' f') : E₀' - E₀ ≤ L ^ 2 * (2 * |a' - a|) := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  have h1 := hf'.lowest f
  rw [re_inner_eq a' b J h hf.ne_zero] at h1
  have h2 := le_of_mul_le_mul_right h1 hn
  have h3 := hf.energy_eq
  obtain ⟨⟨h4, h5⟩, -⟩ := density_mem hf.ne_zero
  have h6 : (a' - a) * fluxDensity f ≤ |a' - a| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) h4).trans (mul_le_of_le_one_right (abs_nonneg _) h5)
  calc E₀' - E₀ ≤ L ^ 2 * (2 * ((a' - a) * fluxDensity f)) := by rw [h3]; linarith
    _ ≤ _ := by gcongr

/-- The limit of the lowest energy per vertex is Lipschitz continuous in `a`. -/
theorem abs_energy_sub_le {a a' b J h x x' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 ≤ b)
    (hJ : 0 < J) (hh : 0 ≤ h)
    (hx : ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 x))
    (hx' : ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a' b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 x')) : |x' - x| ≤ 2 * |a' - a| := by
  obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb hh
  obtain ⟨E', hE'⟩ := exists_states (G := G) ha' hJ hb hh
  refine le_of_tendsto ((hx' E' hE').sub (hx E hE)).abs ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have : NeZero L := ⟨by omega⟩
  obtain ⟨f, hf⟩ := hE L hL
  obtain ⟨f', hf'⟩ := hE' L hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := sq_L_pos
  have h1 := lowest_sub_le hf hf'
  have h2 := lowest_sub_le hf' hf
  rw [abs_sub_comm a a'] at h2
  rw [← sub_div, abs_div, abs_of_pos hL2, div_le_iff₀ hL2, abs_le]
  constructor <;> linarith

end Energy

/-- The properties of the corner `c` of the energy per vertex `e` at the couplings `a, b, J`, with
the error `ε` and the gap `g`. -/
structure IsTransition (G : Type*) [Group G] [Fintype G] [DecidableEq G] (e : ℝ → ℝ)
    (a b J ε g c : ℝ) : Prop where
  pos : 0 < c
  /-- The place of the corner. -/
  place : |c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G)
  /-- The slopes of the energy before the corner. -/
  slope_before : ∀ x y, 0 ≤ x → x < y → y < c → 2 * (1 - ε) * (y - x) ≤ e y - e x
  /-- The slopes of the energy after the corner. -/
  slope_after : ∀ x y, c < x → x < y → e y - e x ≤ 2 * ε * (y - x)
  /-- The densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1` in
  the lowest states of large tori. -/
  density : ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
    (f : EuclideanSpace ℂ (TorusLink L L → G)), IsLowest a b J h E₀ f →
      (h < c → 1 - ε ≤ vortexDensity f ∧ 1 - ε ≤ fieldDensity f) ∧
      (c < h → vortexDensity f ≤ ε ∧ fieldDensity f ≤ ε)
  /-- One ground state with a gap at every other field, on large tori of even size. -/
  hasGap : ∀ h, 0 ≤ h → h ≠ c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
    HasGap G (2 * ℓ) a b J h g
  /-- No uniform gap around the corner. -/
  not_hasGap : ∀ g' r : ℝ, 0 < g' → 0 < r → ∀ L₀ : ℕ, ∃ h : ℝ, |h - c| < r ∧ ∃ L : ℕ, L₀ ≤ L ∧
    L ≠ 0 ∧ ∀ [NeZero L], ¬ HasGap G L a b J h g'

/-- **One transition for each `a`.** -/
theorem exists_isTransition {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J → max b J ≤ a → a ≤ K * max b J →
    ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) →
    ∃ c, IsTransition G e a b J ε (min b J / (2 ^ 22 * K ^ 2)) c := by
  obtain ⟨q₁, hq₁⟩ := exists_confinement_higgs (K ^ 2) (ε := ε / 3) (by positivity) (by linarith)
  obtain ⟨q₂, hq₂⟩ := exists_corner_gap (one_le_pow₀ hK : 1 ≤ K ^ 2)
  obtain ⟨n, hn⟩ := exists_nat_gt ((9 * K ^ 2 / ε) ^ 2)
  refine ⟨max (max q₁ q₂) (n + 1), fun G _ _ _ hG a b J hb hJ hbJ hma haK e he ↦ ?_⟩
  have hG1 := (le_max_left q₁ q₂).trans ((le_max_left _ _).trans hG)
  have hG2 := (le_max_right q₁ q₂).trans ((le_max_left _ _).trans hG)
  have hG3 : n ≤ Fintype.card G := (Nat.le_succ n).trans ((le_max_right _ _).trans hG)
  set m := max b J with hm
  set s := min b J with hs
  have hbm : b ≤ m := le_max_left _ _
  have hJm : J ≤ m := le_max_right _ _
  have hm0 : 0 < m := hb.trans_le hbm
  have ha : 0 < a := by linarith
  have hs0 : 0 < s := lt_min hb hJ
  have hsb : s ≤ b := min_le_left _ _
  have hsJ : s ≤ J := min_le_right _ _
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have haK' : a ≤ K ^ 2 * s := haK.trans (by
    have := mul_le_mul_of_nonneg_left hbJ (by linarith : 0 ≤ K)
    linarith [this, sq K, mul_assoc K K s, congrArg (· * s) (sq K)])
  have hJK : J ≤ K ^ 2 * s := by linarith
  have hmin : min (min a b) J = s := by rw [min_eq_right (by linarith : b ≤ a)]
  obtain ⟨e₁, c, h1, h2, h3, h4, h5, h6⟩ := hq₁ G hG1 a b J ha hb hJ (by linarith)
    (by rw [hmin]; exact max_le haK' hJK)
  obtain ⟨e₂, c₂, k1, k2, k3, k4, -, k5, k6⟩ := hq₂ G hG2 s a b J hs0 (by linarith) hsb hsJ haK'
    hJK (by nlinarith)
  -- the limits of the energy agree, so the corners agree
  have hee : ∀ e' : ℝ → ℝ, (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e' h))) →
      ∀ h, 0 ≤ h → e' h = e h := fun e' he' h hh ↦ by
    obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb.le hh
    exact tendsto_nhds_unique (he' h hh E hE) (he h hh E hE)
  have h7 := hee e₁ h1
  have h8 := hee e₂ k1
  have s1 : ∀ x y, 0 ≤ x → x < y → y < c → 2 * (1 - ε) * (y - x) ≤ e y - e x := fun x y hx hxy hy ↦
    by
      have := h4 x y hx hxy hy
      rw [h7 x hx, h7 y (by linarith)] at this
      exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans this
  have s2 : ∀ x y, c < x → x < y → e y - e x ≤ 2 * ε * (y - x) := fun x y hx hxy ↦ by
    have := h5 x y hx hxy
    rw [h7 x (by linarith), h7 y (by linarith)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hcc : c₂ = c := by
    have h9 : |c₂ - c| ≤ 2 * 0 / (2 * (1 - 1 / 4) - 2 * (1 / 4)) := by
      refine abs_corner_sub_le (e := e) (e' := e) (by norm_num) h3.le k4.le
        (fun x y hx hxy hy ↦ (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
          (s1 x y hx hxy hy))
        (fun x y hx hxy ↦ (s2 x y hx hxy).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
        (fun x y hx hxy hy ↦ ?_) (fun x y hx hxy ↦ ?_) (fun x _ ↦ by simp)
      · have := k2 x y hx hxy hy
        rw [h8 x hx, h8 y (by linarith)] at this
        exact (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)).trans this
      · have := k3 x y hx hxy
        rw [h8 x (by linarith), h8 y (by linarith)] at this
        exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
    rw [mul_zero, zero_div] at h9
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h9)
  subst hcc
  refine ⟨c₂, h3, h2, s1, s2, fun h hh ↦ ?_, k5, k6⟩
  -- the error of the densities
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hsq : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 hq
  have hr : (2 * a + J) / (√(Fintype.card G) * s) ≤ ε / 3 := by
    have h9 : 9 * K ^ 2 / ε ≤ √(Fintype.card G : ℝ) :=
      Real.le_sqrt_of_sq_le (hn.le.trans (Nat.cast_le.2 hG3))
    rw [div_le_iff₀ hε] at h9
    rw [div_le_iff₀ (by positivity)]
    have h10 := mul_le_mul_of_nonneg_right h9 hs0.le
    linarith
  filter_upwards [(h6 s hs0 hsb hsJ (by linarith) h hh).1 (ε / 3) (by positivity)] with L h9 _ E₀ f
    hf
  obtain ⟨h10, h11⟩ := h9 E₀ f hf
  exact ⟨fun h12 ↦ ⟨by linarith [(h10 h12).1], by linarith [(h10 h12).2]⟩,
    fun h12 ↦ ⟨by linarith [(h11 h12).1], by linarith [(h11 h12).2]⟩⟩

/-- **The line of first-order transitions between confinement and the Higgs regime**, with a gap on
both sides and a way around its end, for every finite group of large order, abelian or not.

Let `K > 960 e` and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite group `G` with `q ≥ q₀`
elements and all `b, J > 0` with `max(b, J) ≤ K min(b, J)` the following holds with `m = max(b, J)`
and `W = {a, h > 0, 480 e m < √((a - h)² + 4 a h / q)}`. Let `e a h` be the limit of the lowest
energy per vertex.

* For every `a` with `m ≤ a ≤ K m` there is one corner `h_c(a)` of `e a`, with the properties
  `LGT.GroupElement.IsTransition`: the slope and the densities jump, and at every `h ≠ h_c(a)` there
  is one ground state with the gap `min(b, J) / (2 ^ 22 K²)` on all tori of large even size.
* `|h_c(a') - h_c(a)| ≤ 2 |a' - a| / (1 - 2 ε)`.
* `a/2 < h_c(a) < 2 a` for `a = K m`, and the points `(a, a/2)` and `(a, 2a)` on the two sides are
  joined by a path in `W`.
* At every point of `W` there is one ground state with a gap of at least `128 e m` on every torus
  with `L ≥ 2`, and `e` is differentiable in every direction.
* For every `p ∈ W` the expectations of all local operators in the lowest states of the tori
  converge to numbers `ω p B A`, which are Lipschitz continuous in `p`. -/
theorem exists_transition_line {K ε : ℝ} (hK : 2 * (480 * Real.exp 1) < K) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let m := max b J
    let W := strongRegion (Fintype.card G) (480 * Real.exp 1 * m)
    ∃ (e : ℝ → ℝ → ℝ) (h_c : ℝ → ℝ),
      (∀ a h, 0 < a → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e a h))) ∧
      (∀ a ∈ Set.Icc m (K * m),
        IsTransition G (e a) a b J ε (min b J / (2 ^ 22 * K ^ 2)) (h_c a)) ∧
      (∀ a ∈ Set.Icc m (K * m), ∀ a' ∈ Set.Icc m (K * m),
        |h_c a' - h_c a| ≤ 2 * |a' - a| / (1 - 2 * ε)) ∧
      (K * m / 2 < h_c (K * m) ∧ h_c (K * m) < 2 * (K * m) ∧
        JoinedIn W (K * m, K * m / 2) (K * m, 2 * (K * m))) ∧
      (∀ p ∈ W, (∀ (L : ℕ) [NeZero L], 2 ≤ L → HasGap G L p.1 b J p.2 (128 * Real.exp 1 * m)) ∧
        ∀ x y : ℝ, ∃ e', HasDerivAt (fun t ↦ e (p.1 + t * x) (p.2 + t * y)) e' 0) ∧
      ∃ ω : ℝ × ℝ → ∀ B : Finset ((ℤ × ℤ) × Bool), Matrix (↥B → G) (↥B → G) ℂ → ℂ,
        (∀ p ∈ W, IsLimitMean G (fun L _ ↦ squarePatch L) planeRadius 4 b J p (ω p)) ∧
        ∀ p ∈ W, ∀ p' ∈ W, ∀ (B : Finset ((ℤ × ℤ) × Bool)) (A : Matrix (↥B → G) (↥B → G) ℂ)
          (s : Finset ↥B), A ∈ supportedOperators (fun _ : ↥B ↦ G) s →
            ‖ω p' B A - ω p B A‖ ≤
              4 * (√2 ^ s.card * ‖A‖ * Real.exp (s.card / 4)) * (dist p' p / m) := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨q₁, hq₁⟩ := exists_line_ends (K := K) (by linarith) hε hε4
  obtain ⟨q₂, hq₂⟩ := exists_smooth_path_around_jump hK hε hε4
  obtain ⟨q₃, hq₃⟩ := exists_isTransition (K := K) (by linarith) hε hε4
  refine ⟨max (max q₁ q₂) (max q₃ (100 ^ 2)), fun G _ _ _ hG b J hb hJ hbJ ↦ ?_⟩
  have hG1 := (le_max_left q₁ q₂).trans ((le_max_left _ _).trans hG)
  have hG2 := (le_max_right q₁ q₂).trans ((le_max_left _ _).trans hG)
  have hG3 := (le_max_left q₃ (100 ^ 2)).trans ((le_max_right _ _).trans hG)
  have hG4 := (le_max_right q₃ (100 ^ 2)).trans ((le_max_right _ _).trans hG)
  intro m W
  have hbm : b ≤ m := le_max_left _ _
  have hJm : J ≤ m := le_max_right _ _
  have hm : 0 < m := hb.trans_le hbm
  obtain ⟨hgap, e, he, -, -, hdiff⟩ := hq₁ G hG1 b J hb hJ hbJ
  obtain ⟨-, hpath, hω, -⟩ := hq₂ G hG2 b J hb hJ hbJ
  have hsub : ∀ p ∈ W, p ∈ strongRegion (Fintype.card G) (160 * Real.exp 1 * max b J) :=
    fun p hp ↦ ⟨hp.1, hp.2.1, lt_trans (by
      have : 0 < Real.exp 1 * max b J := by positivity
      linarith) hp.2.2⟩
  have hex : ∀ a, ∃ c, a ∈ Set.Icc m (K * m) →
      IsTransition G (e a) a b J ε (min b J / (2 ^ 22 * K ^ 2)) c := fun a ↦ by
    by_cases ha : a ∈ Set.Icc m (K * m)
    · obtain ⟨c, hc⟩ := hq₃ G hG3 a b J hb hJ hbJ ha.1 ha.2 (e a)
        fun h hh ↦ he a h (hm.trans_le ha.1) hh
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose h_c hc using hex
  refine ⟨e, h_c, he, hc, fun a ha a' ha' ↦ ?_, ?_, fun p hp ↦ ⟨hgap p (hsub p hp),
    hdiff p (hsub p hp)⟩, hω⟩
  · have h1 := hc a ha
    have h2 := hc a' ha'
    refine (abs_corner_sub_le (by linarith) h1.pos.le h2.pos.le h1.slope_before h1.slope_after
      h2.slope_before h2.slope_after fun x hx ↦ abs_energy_sub_le (hm.trans_le ha.1)
        (hm.trans_le ha'.1) hb.le hJ hx (he a x (hm.trans_le ha.1) hx)
          (he a' x (hm.trans_le ha'.1) hx)).trans_eq ?_
    rw [show 2 * (1 - ε) - 2 * ε = 2 * (1 - 2 * ε) by ring, mul_div_mul_left _ _ two_ne_zero]
  · have hKm : 900 * m ≤ K * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
    have h1 := abs_le.1 (hc (K * m) ⟨by linarith, le_rfl⟩).place
    have h2 : (100 : ℝ) ≤ √(Fintype.card G : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hG4)
    have h3 : (2 * (K * m) + J) / √(Fintype.card G : ℝ) ≤ (2 * (K * m) + J) / 100 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h2
    exact ⟨by linarith [h1.1], by linarith [h1.2], hpath⟩

end LGT.GroupElement

end
