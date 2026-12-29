/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FluxWindow
import LGTLean.Net.QuadraticTail

/-!
# A uniform cutoff with leading coefficient one quarter

For any `c > 1/4`, take a cutoff of height at least `c log R / log log R`
with `R = |E|/ε`. On a fixed low-energy interval and for sufficiently large
`R`, this controls both the squared norm lost by the entire spectral subspace
and the absolute error of each ordered energy. The threshold is independent
of the lattice, the dimension of the window and the presence of small gaps.

The Hamiltonian is that of arXiv:1503.02312v2, `eq:KS_Ham` (line 699).
Compare the circle group recurrence of arXiv:2611.14188v3, `sections/tail.tex`,
lines 47–63. We use the general estimates of `FluxWindow` and `FluxTail`.
The coefficient here is a sufficient one. No converse is asserted.
-/

open Matrix ManyBody MeasureTheory Filter Real
open scoped TensorProduct Topology

universe u v w' x y

noncomputable section

namespace LGT.YangMills

open RepFunctions

/-- At fixed coupling and fixed window width, the cost of a single flux is
eventually at least `A (j+1)² / 4`. -/
theorem eventually_quadratic_le_linkCost {A : ℝ} (hA : 0 < A) (w B : ℝ) :
    ∀ᶠ j : ℕ in atTop, A / 4 * (j + 1) ^ 2 ≤ linkCost A w B j := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hA).eventually_ge_atTop
    (2 * w + B), tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 : ℝ)] with j hj hj'
  have h : ((j : ℝ) + 1) ^ 2 / 4 + j ≤ (j : ℝ) ^ 2 := by nlinarith
  unfold linkCost
  linarith [mul_le_mul_of_nonneg_left h hA.le]

/-- **One cutoff for the whole spectral window and all its ordered levels.**
The loss of squared norm and the error in energy are at most `ε`. In particular
there is a trial space of the required dimension at every indicated level. -/
theorem exists_quadratic_cutoff {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {a₀ w B c : ℝ} (ha₀ : 0 < a₀) (hw0 : 0 ≤ w)
    (hB : 0 ≤ B) (hc : 1 / 4 < c) :
    ∃ R₀ : ℝ, ∀ (V : Type u) (E : Type v) (P : Type w') [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
      (MM : V → Type x) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] (κM : V → Type y)
      [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
      (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (a : E → ℝ) (β : P → ℂ)
      (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
      (hL : IsStable Λ T matter β plaq L),
      (∀ e, a₀ ≤ a e) → (∀ p, (plaq p).2.linkList.Nodup) →
      (∀ e, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < Fintype.card E → R₀ ≤ Fintype.card E / ε →
      ∀ N : ℕ, c * log (Fintype.card E / ε) / log (log (Fintype.card E / ε)) ≤ N →
        let H := couplingHamiltonian Λ matter T a β plaq
        let W := (energySpan (closedOperator bM μ hD H (hL.hamiltonian a))
          (Set.Icc (leastEnergy bM μ H) (leastEnergy bM μ H + B))).topologicalClosure
        let S := cutoffStates E MM (casimirCutoff T (C * N ^ 2))
        (∀ Ψ ∈ W, Metric.infDist Ψ (toStateSpace bM μ hD L '' {x : L | x.val ∈ S}) ^ 2 ≤
          ε * ‖Ψ‖ ^ 2) ∧
        ∀ k, (rayleighBounds bM μ H L k).Nonempty →
          minMaxValue bM μ H L k ≤ leastEnergy bM μ H + B →
          (rayleighBounds bM μ H (L ⊓ S) k).Nonempty ∧
          minMaxValue bM μ H (L ⊓ S) k ∈
            Set.Icc (minMaxValue bM μ H L k) (minMaxValue bM μ H L k + ε) := by
  obtain ⟨m, R₀, hm, h⟩ := ManyBody.exists_quadratic_cutoff hw0 hB
    (show 0 < a₀ * C / 4 by positivity) hc (eventually_quadratic_le_linkCost (by positivity) w B)
  refine ⟨R₀, fun V E P _ _ _ _ _ Λ plaq MM _ _ κM _ bM matter a β L hL ha hplaq hw
    ε hε hε' hE hR N hn ↦ ?_⟩
  intro H W S
  have hh := h (Fintype.card E) ε (by exact_mod_cast hE) hε hε' hR N hn
  constructor
  · intro Ψ hΨ
    have h₁ := hh (fun j ↦ sqrt (linkCost (a₀ * C) w B j ^ 2 + w ^ 2))
      (fun j _ ↦ le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) B le_rfl
    refine (infDist_cutoffStates_sq_le_of_mem_energySpan bM μ hU hT hC0 hC ha₀ ha hplaq hw
      hL hB hΨ (m := m) N fun j hj ↦ hm j (Finset.mem_Ico.1 hj).1).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁.2.1 (sq_nonneg _)
  · intro k hne hk
    let x := minMaxValue bM μ H L k - leastEnergy bM μ H
    have hx : x ≤ B := by unfold x; linarith
    have hcost : ∀ j, linkCost (a₀ * C) w B j ≤ linkCost (a₀ * C) w x j :=
      fun j ↦ sub_le_sub_left hx _
    obtain ⟨h₁, -, h₂⟩ := hh (linkCost (a₀ * C) w x) (fun j _ ↦ hcost j) x hx
    obtain ⟨h₃, h₄, h₅⟩ := minMaxValue_cutoff_mem_card bM μ hU hT hC0 hC ha₀ ha hplaq
      hw hL hD (m := m) (N := N) hne
      (fun j hj ↦ (hm j (Finset.mem_Ico.1 hj).1).trans_le (hcost j)) h₁
    exact ⟨h₃, h₄, h₅.trans (add_le_add_right h₂ _)⟩

end LGT.YangMills
