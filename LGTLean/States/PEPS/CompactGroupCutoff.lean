/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LocalInteraction
import LGTLean.States.PEPS.LogHeightCutoff
import LGTLean.States.PEPS.StrongCouplingPEPS

/-!
# A cutoff for a compact gauge group that does not know the size of the lattice

Let `G` be a compact matrix group and

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`, `a_e ≥ a₀ > 0`, `|β_p| ≤ B`,

on the links of the `L × L` square lattice, in an orthonormal eigenbasis of the electric energy of a
link. Cut the electric energy of the link `e` at `⌈√(E_e²/C)⌉ ≤ ⌈log (n + d(e, c))⌉`, with `d(e, c)`
the distance of the link from a point `c`. **The truncated Hamiltonian has a gap `Δ/2` and a ground
state within `n^{-s}` of the exact one, for every `L`**
(`LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_logHeight`).

**Hypotheses.** `Ω` is an eigenvector of `H` for a lower bound `E₀` of `H` on all states, and there
is a bounded self-adjoint operator `R` that commutes with the cutoff such that `Ω` is a ground state
of `H + R` with the gap `Δ` on *all* states. A gap of `H` among the gauge-invariant states is
weaker: to get from it to the hypothesis one needs a penalty `R` for the violation of Gauss' law,
built from gauge transformations, which commute with every cutoff of the electric energy. That step
is `LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_of_physical_gap`
(`LGTLean/States/PEPS/CompactGroupCutoffGap.lean`), which has the gap on the gauge-invariant states
as its hypothesis.

This is the statement for compact QED, `LGT.CompactQED.exists_isGapped_boxMatrix_logHeight`, for a
nonabelian group. Both are instances of `LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight`. It is
not an area law, and no gap is proved here.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped Matrix lp

noncomputable section

namespace LGT

namespace PlanarLinks

/-- The steps of a plaquette of the square lattice. -/
theorem steps_plaquette {L : ℕ} (p : Corner L) : (plaquette p).steps =
    [((p.val, 0), false), ((p.right, 1), false), ((p.up, 0), true), ((p.val, 1), true)] :=
  congrArg (List.cons _) <| (Lattice.Path.steps_cast _ _ _).trans <|
    congrArg (List.cons _) <| (Lattice.Path.steps_cast _ _ _).trans <|
      congrArg (List.cons _) <| (Lattice.Path.steps_cast _ _ _).trans rfl

/-- A plaquette of the square lattice visits a link at most once. -/
theorem nodup_map_fst_steps_plaquette {L : ℕ} (p : Corner L) :
    ((plaquette p).steps.map Prod.fst).Nodup := by
  have h1 : p.right ≠ p.val := fun h ↦ by
    have := congrArg (fun v : SquareLatticeVertex L L ↦ (v.1 : ℕ)) h
    simp [Corner.right] at this
  have h2 : p.up ≠ p.val := fun h ↦ by
    have := congrArg (fun v : SquareLatticeVertex L L ↦ (v.2 : ℕ)) h
    simp [Corner.up] at this
  simp [steps_plaquette, h1, h2.symm]

/-- The links of the steps of a plaquette. -/
theorem toFinset_map_fst_steps_plaquette {L : ℕ} (p : Corner L) :
    ((plaquette p).steps.map Prod.fst).toFinset = (plaquette p).links := by
  rw [links_plaquette, steps_plaquette]
  simp

end PlanarLinks

namespace YangMills

open RepFunctions PlanarLinks

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **A cutoff of the electric energy of the order of `log N` near a region of size `N`, without the
size of the lattice, for a compact gauge group.** For given `C`, `a₀ > 0`, `B`, `Δ > 0` and every
power `s` there is `N₀` with the following property. Let
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`, `a_e ≥ a₀`, `|β_p| ≤ B`, on the links of the
`L × L` square lattice, for any `L`. Let `H Ω = E₀ Ω` for a lower bound `E₀` of `H` on all states,
and let `Ω` be a normalized ground state with gap `Δ` on all states of `H + R`, where `R` is a
bounded self-adjoint operator that commutes with the cutoff. Then for `N ≥ N₀` and every point `x`
the operator `H + R` on the states with `⌈√(E_e²/C)⌉ ≤ ⌈log (N + d(e, x))⌉` for every link has a
unique ground state `Φ`, with a gap of at least `Δ/2`, and `‖Ω - Φ‖ ≤ N^{-s}` for a suitable phase
of `Φ`. -/
theorem IsLinkBasis.exists_isGapped_boxMatrix_logHeight (hb : IsLinkBasis μ hD hU T b ev o c)
    (hev : ∀ k, 0 ≤ ev k) {C : ℝ} (hC : 0 < C)
    (h : IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D)) {a₀ B : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
      {a : Link L → ℝ} {β : Corner L → ℂ} {R : ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ}
      {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ} (x : ℤ × ℤ), (∀ e, a₀ ≤ a e) → (∀ p, ‖β p‖ ≤ B) →
      (∀ y : ConfigL2 (Link L) κ, (Function.support y).Finite → E₀ * ‖y‖ ^ 2 ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaquette p).steps) y) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
      IsSelfAdjoint R →
      (∀ ψ, cut (heightBox (fun k ↦ casimirHeight C (ev k)) (logHeight N x)) (R ψ) =
        R (cut (heightBox (fun k ↦ casimirHeight C (ev k)) (logHeight N x)) ψ)) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, a e * ev (k e))
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps + R) Ω E₀ Δ →
      ∀ e : I ↪ (Link L → κ),
        Set.range e = heightBox (fun k ↦ casimirHeight C (ev k)) (logHeight N x) →
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix e (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps + R)) E₁ (Δ / 2) ∧
          groundSpace (boxMatrix e (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps + R)) E₁ = Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl e Φ‖ ≤ ((N : ℝ) ^ s)⁻¹ := by
  obtain ⟨N₀, hN₀⟩ := PlanarLinks.exists_isGapped_boxMatrix_logHeight
    (tendsto_mul_sq_casimirHeight hC ha₀) 0 (τ := 2 * Fintype.card n * B) (by positivity) 2 hΔ s
  refine ⟨N₀, fun N hN {L I _ _ a β R Ω E₀} x ha hβ hE hact hR hcomm hΩ e he ↦ ?_⟩
  have hT := hb.isLocalInteraction_magneticOperator h hβ (l := fun p : Corner L ↦
    (plaquette p).steps) (fun p ↦ nodup_map_fst_steps_plaquette p) (m := 2) fun e ↦ by
      simp only [toFinset_map_fst_steps_plaquette]
      exact card_filter_mem_links_plaquette_le e
  have hu (e : Link L) (k : κ) := mul_sq_le_of_casimirHeight hC ha₀.le (ha e) (hev k)
  have ho (e : Link L) : a e * ev o ≤ 0 := by rw [hb.ev_vacuum, mul_zero]
  have h1 := hN₀ N hN (u := fun e k ↦ a e * ev k) (o := o) x hT hu ho hE hact hR hcomm hΩ e he
  exact h1

end YangMills

end LGT

end
