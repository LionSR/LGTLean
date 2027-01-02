/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupHiggsLine
import LGTLean.Examples.StrongFieldTorus
import LGTLean.Models.PureGauge.TwoFieldCurvature

/-!
# The energy in two fields has no corner where the gap is uniform

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of
the links of the `L × L` torus, for a finite group `G` of any order
(`LGT.GroupElement.torusTwoFieldHamiltonian`).

* `LGT.GroupElement.HasGap`: one ground state, and a gap of at least `g` above it.
* `LGT.GroupElement.exists_hasDerivAt_energy`: **if on a segment of couplings
  `(a + t x, h + t y)` the gap is at least `g > 0` on all large tori, then the limit of the lowest
  energy per vertex is differentiable** in `t` at every inner point of the segment. So a corner as
  in `LGTLean/Examples/LargeGroupHiggsLine.lean` excludes a uniform gap near it.

The theorem for any sequence of lattices is
`LGT.GroupElement.exists_hasDerivAt_energy_of_lattices`.
-/

open Finset Filter Topology

noncomputable section

namespace LGT.GroupElement

/-- **One ground state and a gap of at least `g`** on the `L × L` torus. -/
abbrev HasGap (G : Type*) [Group G] [Fintype G] [DecidableEq G] (L : ℕ) [NeZero L]
    (a b J h g : ℝ) : Prop :=
  HasGapTwoField G (squareTorus L) (squareTorusPlaquettes L) a b J h g

/-- **The energy has no corner where the gap is uniform.** Let the gap be at least `g > 0` on all
large tori, at all couplings `(a + t x, b, J, h + t y)` with `|t| < r`, and let `e t` be the limit
of the lowest energies per vertex there. Then `e` is differentiable at `0`. The group is any finite
group. -/
theorem exists_hasDerivAt_energy {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a b J h x y g r : ℝ} (hg : 0 < g) (hr : 0 < r) {L₀ : ℕ}
    (H : ∀ t, |t| < r → ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      HasGap G L (a + t * x) b J (h + t * y) g) {e : ℝ → ℝ}
    (he : ∀ t, |t| < r → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G),
        IsLowest (a + t * x) b J (h + t * y) (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e t))) :
    ∃ e', HasDerivAt e e' 0 := by
  set n₀ := L₀ + 1 with hn₀
  have hne : ∀ n, NeZero (n + n₀) := fun n ↦ ⟨by omega⟩
  have hcard : ∀ n, Fintype.card (ZMod (n + n₀) × ZMod (n + n₀)) =
      ((n + n₀ : ℕ) : ℝ) ^ 2 := fun n ↦ by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  refine exists_hasDerivAt_energy_of_lattices (G := G) (fun n ↦ squareTorus (n + n₀))
    (fun n ↦ squareTorusPlaquettes (n + n₀)) (k := 4)
    (fun n p ↦ by rw [links_rectanglePlaquettes]; exact card_le_four)
    (fun n ↦ card_starLinks_torus_le) (N := fun n ↦ ((n + n₀ : ℕ) : ℝ) ^ 2) (ν := 2)
    (fun n ↦ by positivity) (fun n ↦ ?_) (fun n ↦ ?_) (fun n ↦ ?_) hg hr
    (fun t ht n ↦ H t ht (n + n₀) (by omega)) fun t ht E₀ hE₀ ↦ ?_
  · rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, hcard]
    exact le_of_eq (mul_comm _ _)
  · rw [hcard]
    linarith [sq_nonneg ((n + n₀ : ℕ) : ℝ)]
  · rw [hcard]
    linarith [sq_nonneg ((n + n₀ : ℕ) : ℝ)]
  · have h1 : ∀ L : ℕ, ∃ E₁ : ℝ, ∀ [NeZero L], L₀ ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G),
          IsLowest (a + t * x) b J (h + t * y) E₁ f := fun L ↦ by
      by_cases hL : L = 0 ∨ L < L₀
      · refine ⟨0, fun {i} h ↦ ?_⟩
        rcases hL with hL | hL
        exacts [absurd hL i.out, absurd h (not_le.2 hL)]
      · rw [not_or, not_lt] at hL
        have : NeZero L := ⟨hL.1⟩
        obtain ⟨E₁, f, hf, -⟩ := H t ht L hL.2
        exact ⟨E₁, fun _ ↦ ⟨f, hf⟩⟩
    choose E₁ hE₁ using h1
    refine ((he t ht E₁ fun L _ hL ↦ hE₁ L hL).comp (tendsto_add_atTop_nat n₀)).congr fun n ↦ ?_
    obtain ⟨f, hf⟩ := hE₀ n
    obtain ⟨f', hf'⟩ := hE₁ (n + n₀) (by omega)
    exact congrArg (· / ((n + n₀ : ℕ) : ℝ) ^ 2) (hf'.energy_unique hf)

end LGT.GroupElement

end
