/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupEnergyDensity
import LGTLean.Models.PureGauge.StrongRegion

/-!
# Confinement and the Higgs regime in every space dimension: around a transition

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus `(ℤ/L)^d`, `d ≥ 2`, for a finite group with `q` elements, abelian or not. Let
`b, J > 0`, `m = max(b, J)`, `C_d = 4 e 2^d (2d + 1) (2d + 2)`, and

`W = {(a, h) : a, h > 0, C_d m < √((a - h)² + 4 a h / q)}`.

* `LGT.GroupElement.strong_region_dimensions`, **for every finite group**: at every point of `W`
  every torus with `L ≥ 2` has one ground state and a gap of at least `m`; the lowest energy per
  vertex converges, and the limit is differentiable in every direction; the expectations of all
  local operators converge, and the limits are Lipschitz continuous in `(a, h)`; so are the
  densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1`, uniformly in
  `L`.
* `LGT.GroupElement.line_ends_of_hasFieldJump`, **conditional**: if on the segment from `(a, a/2)`
  to `(a, 2a)`, `a = K m`, `K > 2 C_d`, the density of the links with `g_e ≠ 1` jumps
  (`LGT.GroupElement.HasFieldJump`), the two ends of the segment are joined by a path in `W`, on
  which all of the above holds. So the transition can be avoided.

**What is not proved.** The jump is a hypothesis here. For `d = 2` it is proved, for groups of large
order, in `LGTLean/Examples/LargeGroupLineEnds.lean`, and for every `d ≥ 2` in
`LGTLean/Examples/CubePhaseDiagram.lean`, with the theorem without this hypothesis.
The constants are far from optimal. Loops that grow with the system and static charges are not
covered. The limits are those of the ground states of the tori.
-/

open Finset Filter Topology ManyBody
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

open ProductVacuum

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- The constant `C_d = 4 e 2^d (2d + 1) (2d + 2)` of the region. -/
def dimensionConstant (d : ℕ) : ℝ := 2 * expansionConstant (2 * d) (2 * d + 2)

theorem dimensionConstant_eq (d : ℕ) :
    dimensionConstant d = 4 * Real.exp 1 * 2 ^ d * (2 * d + 1) * (2 * d + 2) := by
  rw [dimensionConstant, expansionConstant, pow_mul, Real.sq_sqrt zero_le_two]
  push_cast
  ring

variable (G) in
/-- **The region of strong fields** in dimension `d`. -/
def dimensionRegion (d : ℕ) (b J : ℝ) : Set (ℝ × ℝ) :=
  strongRegion (Fintype.card G) (dimensionConstant d * max b J)

/-- One ground state and a uniform gap in every dimension. -/
theorem hasGap_dimensionRegion (hd : 2 ≤ d) {b J : ℝ} (hb : 0 < b) (hJ : 0 < J) {p : ℝ × ℝ}
    (hp : p ∈ dimensionRegion G d b J) {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 (max b J) := by
  have hB := (exhausts_hypercubicPatch hd).bounded L hL
  have hm : 0 < max b J := hb.trans_le (le_max_left _ _)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have hC : expansionConstant (2 * d) (2 * d) ≤ dimensionConstant d := by
    rw [dimensionConstant, expansionConstant, expansionConstant]
    push_cast
    have : 0 ≤ 2 * Real.exp 1 * √2 ^ (2 * d) * (2 * d + 1) := by positivity
    nlinarith
  obtain ⟨E₀, f, h1, h3⟩ := hasGapTwoField_of_mem_strongRegion (hypercubicTorus L d)
    (hypercubicSquares L d) (k := 2 * d) (D := 2 * d) (by omega) hB.plaquette_le hB.star_le
    (fun e ↦ Nat.le_of_add_le_add_right (b := 2) (hB.link_le e)) hb hJ hC hp
  refine ⟨E₀, f, h1, fun f' hf' ↦ le_trans ?_ (h3 f' hf')⟩
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ E₀) (sq_nonneg _)
  have h4 : 2 ≤ dimensionConstant d := by
    rw [dimensionConstant_eq]
    have h5 : 1 ≤ Real.exp 1 * 2 ^ d := one_le_mul_of_one_le_of_one_le he h2
    have h6 : 1 ≤ (2 * d + 1 : ℝ) * (2 * d + 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h7 := one_le_mul_of_one_le_of_one_le h5 h6
    linarith
  have h6 : (1 : ℝ) / 2 ≤ ((2 * d : ℕ) : ℝ) / (((2 * d : ℕ) : ℝ) + 1) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    push_cast
    linarith
  have h7 : 2 * max b J ≤ dimensionConstant d * max b J := mul_le_mul_of_nonneg_right h4 hm.le
  nlinarith

/-- **The energy per vertex is differentiable** in every direction at a point with a uniform gap
around it. -/
theorem exists_hasDerivAt_dimensions {b J g r : ℝ} {p : ℝ × ℝ} {x y : ℝ} (hg : 0 < g) (hr : 0 < r)
    (hd : 1 ≤ d)
    (H : ∀ t, |t| < r → ∀ (L : ℕ) [NeZero L], 2 ≤ L → HasGapTwoField G (hypercubicTorus L d)
      (hypercubicSquares L d) (p.1 + t * x) b J (p.2 + t * y) g) {e : ℝ → ℝ}
    (he : ∀ t, |t| < r → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G), IsLowestTwoField (hypercubicTorus L d)
        (hypercubicSquares L d) (p.1 + t * x) b J (p.2 + t * y) (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 (e t))) :
    ∃ e', HasDerivAt e e' 0 := by
  have hfact : ∀ n : ℕ, Fact (1 < n + 2) := fun n ↦ ⟨by omega⟩
  have hV : ∀ n : ℕ, (Fintype.card (Fin d → ZMod (n + 2)) : ℝ) = ((n + 2 : ℕ) : ℝ) ^ d := fun n ↦ by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hN : ∀ n : ℕ, (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ d := fun n ↦ by positivity
  refine exists_hasDerivAt_energy_of_lattices (G := G) (fun n ↦ hypercubicTorus (n + 2) d)
    (fun n ↦ hypercubicSquares (n + 2) d) (k := 2 * d + 2)
    (fun n p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun n v ↦ (card_filter_hypercubic_ends v).le.trans (Nat.le_add_right _ _))
    (N := fun n ↦ ((n + 2 : ℕ) : ℝ) ^ d) (ν := d + Fintype.card (Plane d)) hN
    (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) hg hr (fun t ht n ↦ H t ht (n + 2) (by omega))
    fun t ht E₀ hE₀ ↦ ?_
  · rw [Fintype.card_prod, Nat.cast_mul, hV, Fintype.card_fin, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (hN n).le
  · rw [Fintype.card_prod, Nat.cast_mul, hV, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (hN n).le
  · rw [hV]
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact le_mul_of_one_le_left (hN n).le (h1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · refine ((he t ht (fun L ↦ E₀ (L - 2)) fun L _ hL ↦ ?_).comp
      (tendsto_add_atTop_nat 2)).congr fun n ↦ ?_
    · obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      convert hE₀ n
    · simp

/-- **The region of strong fields in every dimension, for every finite group.** See the module
docstring. -/
theorem strong_region_dimensions (G : Type) [Group G] [Fintype G] [DecidableEq G] (hd : 2 ≤ d)
    {b J : ℝ} (hb : 0 < b) (hJ : 0 < J) :
    let m := max b J
    let W := dimensionRegion G d b J
    (∀ p ∈ W, ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 m) ∧
    (∃ e : ℝ × ℝ → ℝ, (∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → ∀ E₀ : ℕ → ℝ,
        (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∃ f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G),
          IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 (E₀ L) f) →
            Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 (e p))) ∧
      ∀ p ∈ W, ∀ x y : ℝ, ∃ e', HasDerivAt (fun t ↦ e (p.1 + t * x, p.2 + t * y)) e' 0) ∧
    (∃ ω : ℝ × ℝ → ∀ B : Finset (IntLink d), Matrix (↥B → G) (↥B → G) ℂ → ℂ,
      (∀ p ∈ W, IsLimitMean G (fun L _ ↦ hypercubicPatch d L) linkRadius (2 * d) b J p (ω p)) ∧
      ∀ p ∈ W, ∀ p' ∈ W, ∀ (B : Finset (IntLink d)) (A : Matrix (↥B → G) (↥B → G) ℂ)
        (s : Finset ↥B), A ∈ supportedOperators (fun _ : ↥B ↦ G) s →
          ‖ω p' B A - ω p B A‖ ≤ 4 * localBound (2 * d) s.card ‖A‖ * (dist p' p / m)) ∧
    ∀ p ∈ W, ∀ (p' : ℝ × ℝ) (L : ℕ) [NeZero L], 2 ≤ L → ∀ (E₀ E₀' : ℝ)
      (f f' : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 E₀ f →
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) p'.1 b J p'.2 E₀' f' →
        |vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f' -
          vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f| ≤
            4 * localBound (2 * d) (2 * d) 1 * (dist p' p / m) ∧
        |fieldMean f' - fieldMean f| ≤ 4 * localBound (2 * d) 1 1 * (dist p' p / m) := by
  intro m W
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hgap : ∀ p ∈ W, ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 m :=
    fun p hp L _ hL ↦ hasGap_dimensionRegion hd hb hJ hp hL
  refine ⟨hgap, ?_, ?_, fun p hp p' L _ hL E₀ E₀' f f' hf hf' ↦ ?_⟩
  · have h1 : ∀ p : ℝ × ℝ, ∃ e : ℝ, 0 ≤ p.1 → 0 ≤ p.2 → ∀ E₀ : ℕ → ℝ,
        (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∃ f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G),
          IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) p.1 b J p.2 (E₀ L) f) →
            Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 e) := fun p ↦ by
      by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
      · obtain ⟨e, he⟩ := exists_energyDensity_dimensions (G := G) (d := d) hp.1 hb.le hJ.le hp.2
          (by omega)
        exact ⟨e, fun _ _ ↦ he⟩
      · exact ⟨0, fun h h' ↦ absurd ⟨h, h'⟩ hp⟩
    choose e he using h1
    refine ⟨e, he, fun p hp x y ↦ ?_⟩
    have hcont : Continuous fun t : ℝ ↦ (p.1 + t * x, p.2 + t * y) := by fun_prop
    have hp' : p ∈ strongRegion (Fintype.card G) (dimensionConstant d * max b J) := hp
    have hnhds : (fun t : ℝ ↦ (p.1 + t * x, p.2 + t * y)) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_strongRegion _ _).preimage hcont).mem_nhds (by simpa using hp')
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hnhds
    have hW : ∀ t, |t| < r → (p.1 + t * x, p.2 + t * y) ∈ W := fun t ht ↦ hrW (by simpa using ht)
    exact exists_hasDerivAt_dimensions (G := G) hm hr (by omega)
      (fun t ht L _ hL ↦ hgap _ (hW t ht) L hL)
      fun t ht ↦ he _ (hW t ht).1.le (hW t ht).2.1.le
  · exact exists_limitMean_strongRegion (exhausts_hypercubicPatch hd) (by omega) (by omega) hb hJ
  · exact abs_density_sub_le_of_mem_strongRegion (by omega) (by omega) hb hJ
      ((exhausts_hypercubicPatch hd).bounded L hL) hp hf hf'

/-! ### Around a jump -/

/-- **A jump of the density of the links with a value other than one** on the segments from
`(a, a/2)` to `(a, 2a)`, `a = K max(b, J)`, in dimension `d`, for groups of large order: there is
`q₀` such that for every finite group with at least `q₀` elements and all `b, J > 0` with
`max(b, J) ≤ K min(b, J)` there is `h_c` between `a/2` and `2a` such that in all lowest states of
large tori the density is at least `1 - ε` for `h < h_c` and at most `ε` for `h > h_c`. This is a
property, used as a hypothesis below; it is not proved here. -/
def HasFieldJump (d : ℕ) (K ε : ℝ) : Prop :=
  ∃ q₀ : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
      ∃ h_c, K * max b J / 2 < h_c ∧ h_c < 2 * (K * max b J) ∧ ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop,
        ∀ [NeZero L], ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)),
          IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) (K * max b J) b J h E₀ f →
            (h < h_c → 1 - ε ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε)

/-- **The two sides of a jump are joined by a path without one**, in every dimension, under the
hypothesis that there is a jump. In the region `W` all statements of
`LGT.GroupElement.strong_region_dimensions` hold: a uniform gap, a differentiable energy, and local
expectations that are Lipschitz continuous. -/
theorem line_ends_of_hasFieldJump {K ε : ℝ} (hK : 2 * dimensionConstant d < K)
    (H : HasFieldJump d K ε) : ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let a := K * max b J
    (∃ h_c, a / 2 < h_c ∧ h_c < 2 * a ∧ ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((Fin d → ZMod L) × Fin d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε)) ∧
    JoinedIn (dimensionRegion G d b J) (a, a / 2) (a, 2 * a) := by
  obtain ⟨q₀, h⟩ := H
  refine ⟨q₀, fun G _ _ _ hG b J hb hJ hbJ ↦ ⟨h G hG b J hb hJ hbJ, ?_⟩⟩
  have hm : 0 < max b J := hb.trans_le (le_max_left _ _)
  have h0 : 0 ≤ dimensionConstant d := by rw [dimensionConstant_eq]; positivity
  refine joinedIn_strongRegion (Nat.cast_pos.2 Fintype.card_pos) (mul_nonneg h0 hm.le) ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hK hm

end LGT.GroupElement

end
