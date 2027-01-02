/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhaseDiagram
import LGTLean.Examples.GroupLattice.LimitStates

/-!
# Confinement and the Higgs regime coexist on the infinite lattice `ℤ^d`

The theory in two fields of a finite group on the links of `ℤ^d`, `d ≥ 2`, with its dynamics on the
quasi-local operators (`LGT.GroupLattice.latticeDynamics`), at the field `c` of a transition
(`LGT.Hypercubic.IsTransition`).

* `LGT.Hypercubic.IsTransition.exists_two_states`: **at the field `c` the dynamics of `ℤ^d` has two
  different ground states `ω₁`, `ω₂`, both translation invariant. In `ω₁` every link has a value
  other than one and every plaquette nontrivial holonomy, and in `ω₂` every link has the value one
  and every plaquette trivial holonomy, up to small probabilities.** Both are limits of ground
  states of tori of even size, `ω₁` with fields `h_n < c` and `ω₂` with fields `h_n > c`, `h_n → c`.

The hypotheses hold for groups of large order: see `LGT.Hypercubic.exists_phase_diagram`. For
`d = 2` see also `LGT.GroupPlane.exists_confinement_higgs_states`, where the ratios of the couplings
can grow with the order of the group.

* `LGT.Hypercubic.IsTransition.exists_two_limits`: the same, with the fact that the tori have the
  gap `g` of the transition (`LGT.Hypercubic.IsGappedLimit`).

Both states are pure and have the gap `g`: see `LGT.Hypercubic.IsTransition.exists_pure_phases`.

**What is not proved.** That these are the only ground states at `c`.
-/

open Finset Filter Topology ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.Hypercubic

open GroupElement GroupLattice

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- **A limit of ground states of tori with the gap `g`**, with fields `h_n → h₀` that can depend on
the torus. -/
def IsGappedLimit (d : ℕ) (a b J h₀ g : ℝ)
    (ω : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ) : Prop :=
  ∃ (hd : 0 < d) (h : ℕ → ℝ) (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (E₀ : ℕ → ℝ)
    (f : ∀ n, EuclideanSpace ℂ (Link (L n) d → G)),
    Tendsto h atTop (𝓝 h₀) ∧ Tendsto L atTop atTop ∧ (∀ n, ‖f n‖ = 1) ∧
    (∀ n, IsLowestTwoField (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n)
      (E₀ n) (f n)) ∧
    (∀ n, HasGapTwoField G (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n) g) ∧
    ∀ X, Tendsto (fun n ↦ ⟪placed (torusPlacement G hd (L n)).link fun g ↦ f n g,
      X.val (placed (torusPlacement G hd (L n)).link fun g ↦ f n g)⟫_ℂ) atTop (𝓝 (ω X))

/-- Ground states of tori of even size with given fields, and with a property that all ground states
of large tori have. The torus `n` has at least the size `N₀ n`. -/
theorem exists_even_tori {a b J : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {h : ℕ → ℝ}
    (hh0 : ∀ n, 0 ≤ h n) (N₀ : ℕ → ℕ)
    {P : ℕ → ∀ (L : ℕ) [NeZero L], EuclideanSpace ℂ (Link L d → G) → Prop}
    (hP : ∀ n, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link L d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J (h n) E₀ f → P n L f) :
    ∃ (L : ℕ → ℕ) (_ : ∀ n, NeZero (L n)) (E₀ : ℕ → ℝ)
      (f : ∀ n, EuclideanSpace ℂ (Link (L n) d → G)),
      Tendsto L atTop atTop ∧ (∀ n, Even (L n) ∧ N₀ n ≤ L n) ∧ (∀ n, ‖f n‖ = 1) ∧
      (∀ n, IsLowestTwoField (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n)
        (E₀ n) (f n)) ∧ ∀ n, P n (L n) (f n) := by
  have h1 : ∀ n, ∃ N : ℕ, ∀ L, N ≤ L → ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ (Link L d → G)), IsLowestTwoField (hypercubicTorus L d)
        (hypercubicSquares L d) a b J (h n) E₀ f → P n L f := fun n ↦ eventually_atTop.1 (hP n)
  choose N hN using h1
  set L : ℕ → ℕ := fun n ↦ 2 * (N n + N₀ n + n + 1) with hL
  have hne : ∀ n, NeZero (L n) := fun n ↦ ⟨by simp only [hL]; omega⟩
  have h2 : ∀ n, ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link (L n) d → G)), ‖f‖ = 1 ∧
      IsLowestTwoField (hypercubicTorus (L n) d) (hypercubicSquares (L n) d) a b J (h n) E₀ f :=
    fun n ↦ by
      obtain ⟨E₀, f, hf1, hf, -⟩ := (TwoFieldSplitting.hasGap (G := G)
        (Λ := hypercubicTorus (L n) d) (plaq := hypercubicSquares (L n) d) ha hb hJ
          (hh0 n)).exists_unit
      exact ⟨E₀, f, hf1, hf⟩
  choose E₀ f hf1 hf using h2
  refine ⟨L, hne, E₀, f, tendsto_atTop_mono (fun n ↦ ?_) tendsto_id,
    fun n ↦ ⟨even_two_mul _, ?_⟩, hf1, hf, fun n ↦ hN n (L n) (by simp only [hL]; omega) _ _ (hf n)⟩
  · simp only [hL, id]
    omega
  · simp only [hL]
    omega

/-- A gap on the tori with an even number `2 ℓ`. -/
theorem hasGap_of_even {a b J h g : ℝ} {N : ℕ} (H : ∀ (ℓ : ℕ) [NeZero ℓ], N ≤ 2 * ℓ →
    HasGapTwoField G (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h g) {L : ℕ}
    [hL0 : NeZero L] (hL : Even L ∧ N ≤ L) :
    HasGapTwoField G (hypercubicTorus L d) (hypercubicSquares L d) a b J h g := by
  obtain ⟨ℓ, hℓ⟩ := hL.1
  obtain rfl : L = 2 * ℓ := by omega
  have : NeZero ℓ := ⟨fun h0 ↦ hL0.out (by rw [h0, mul_zero])⟩
  exact H ℓ hL.2

/-- **Two ground states at the transition**, as limits of ground states of tori with the gap `g`. -/
theorem IsTransition.exists_two_limits (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₁ ∧
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₂ ∧
      (∀ z X, ω₁ (translate G z X) = ω₁ X ∧ ω₂ (translate G z X) = ω₂ X) ∧
      (∀ l, 1 - d * ε ≤ (ω₁ (nonunit G l)).re ∧ (ω₂ (nonunit G l)).re ≤ d * ε) ∧
      (∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (GroupLattice.excited G p)).re ∧
        (ω₂ (GroupLattice.excited G p)).re ≤ Fintype.card (Plane d) * ε) ∧
      (2 * (d * ε) < 1 → ω₁ ≠ ω₂) ∧ IsGappedLimit d a b J c g ω₁ ∧
      IsGappedLimit d a b J c g ω₂ := by
  have hd0 : 0 < d := by omega
  have hc := H.pos
  have hδ : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ0 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hδ1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hh₁ : Tendsto (fun n : ℕ ↦ c - c * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
    simpa using (hδ.const_mul c).const_sub c
  have hh₂ : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using hδ.const_add c
  have hp₁ : ∀ n : ℕ, 0 ≤ c - c * (1 / ((n : ℝ) + 1)) := fun n ↦ by nlinarith [hδ1 n]
  have hp₂ : ∀ n : ℕ, 0 ≤ c + 1 / ((n : ℝ) + 1) := fun n ↦ by linarith [hδ0 n]
  choose N₁ hN₁ using fun n ↦ H.hasGap _ (hp₁ n) (by nlinarith [mul_pos hc (hδ0 n)])
  choose N₂ hN₂ using fun n ↦ H.hasGap _ (hp₂ n) (by linarith [hδ0 n])
  obtain ⟨L₁, _, E₁, f₁, hL₁, he₁, hn₁, hf₁, hP₁⟩ :=
    exists_even_tori (G := G) (d := d) ha hb hJ hp₁ N₁
    (P := fun _ L _ f ↦ 1 - ε ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ∧
      1 - ε ≤ fieldMean f) fun n ↦ by
        filter_upwards [H.density _ (hp₁ n)] with L h1 _ E₀ f hf
        exact (h1 E₀ f hf).1 (by nlinarith [mul_pos hc (hδ0 n)])
  obtain ⟨L₂, _, E₂, f₂, hL₂, he₂, hn₂, hf₂, hP₂⟩ :=
    exists_even_tori (G := G) (d := d) ha hb hJ hp₂ N₂
    (P := fun _ L _ f ↦ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε ∧
      fieldMean f ≤ ε) fun n ↦ by
        filter_upwards [H.density _ (hp₂ n)] with L h1 _ E₀ f hf
        exact (h1 E₀ f hf).2 (by linarith [hδ0 n])
  obtain ⟨σ₁, ω₁, hσ₁, hω₁, hg₁, ht₁⟩ := exists_limitState hd0 ha hb hJ hp₁ hh₁ hL₁ hn₁ hf₁
  obtain ⟨σ₂, ω₂, hσ₂, hω₂, hg₂, ht₂⟩ := exists_limitState hd0 ha hb hJ hp₂ hh₂ hL₂ hn₂ hf₂
  obtain ⟨b1, -, b2, -⟩ := limit_bounds hd0 ha hb hJ hp₁ hL₁ hn₁ hf₁ hσ₁ hω₁ (η := ε)
  obtain ⟨-, b3, -, b4⟩ := limit_bounds hd0 ha hb hJ hp₂ hL₂ hn₂ hf₂ hσ₂ hω₂ (η := ε)
  have hlink := fun l ↦ And.intro (b1 (fun n ↦ (hP₁ n).2) l) (b3 (fun n ↦ (hP₂ n).2) l)
  refine ⟨ω₁, ω₂, hg₁, hg₂, fun z X ↦ ⟨ht₁ z X, ht₂ z X⟩, hlink,
    fun p ↦ ⟨b2 (fun n ↦ (hP₁ n).1) p, b4 (fun n ↦ (hP₂ n).1) p⟩, fun hε h12 ↦ ?_,
    ⟨hd0, _, fun n ↦ L₁ (σ₁ n), fun _ ↦ inferInstance, _, fun n ↦ f₁ (σ₁ n),
      hh₁.comp hσ₁.tendsto_atTop, hL₁.comp hσ₁.tendsto_atTop, fun n ↦ hn₁ _, fun n ↦ hf₁ _,
      fun n ↦ hasGap_of_even (hN₁ _) (he₁ _), hω₁⟩,
    ⟨hd0, _, fun n ↦ L₂ (σ₂ n), fun _ ↦ inferInstance, _, fun n ↦ f₂ (σ₂ n),
      hh₂.comp hσ₂.tendsto_atTop, hL₂.comp hσ₂.tendsto_atTop, fun n ↦ hn₂ _, fun n ↦ hf₂ _,
      fun n ↦ hasGap_of_even (hN₂ _) (he₂ _), hω₂⟩⟩
  obtain ⟨h1, h2⟩ := hlink (0, ⟨0, hd0⟩)
  rw [h12] at h1
  linarith

/-- **Two ground states at the transition.** -/
theorem IsTransition.exists_two_states (hd : 2 ≤ d) {e : ℝ → ℝ} {a b J ε g r c : ℝ}
    (H : IsTransition G d e a b J ε g r c) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) :
    ∃ ω₁ ω₂ : quasiLocalStarAlgebra ((Fin d → ℤ) × Fin d) G →L[ℂ] ℂ,
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₁ ∧
      ManyBody.IsGroundState (latticeDynamics d G a b J c) ω₂ ∧
      (∀ z X, ω₁ (translate G z X) = ω₁ X ∧ ω₂ (translate G z X) = ω₂ X) ∧
      (∀ l, 1 - d * ε ≤ (ω₁ (nonunit G l)).re ∧ (ω₂ (nonunit G l)).re ≤ d * ε) ∧
      (∀ p, 1 - Fintype.card (Plane d) * ε ≤ (ω₁ (GroupLattice.excited G p)).re ∧
        (ω₂ (GroupLattice.excited G p)).re ≤ Fintype.card (Plane d) * ε) ∧
      (2 * (d * ε) < 1 → ω₁ ≠ ω₂) := by
  obtain ⟨ω₁, ω₂, h1, h2, h3, h4, h5, h6, -, -⟩ := H.exists_two_limits hd ha hb hJ
  exact ⟨ω₁, ω₂, h1, h2, h3, h4, h5, h6⟩

end LGT.Hypercubic

end
