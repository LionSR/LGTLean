/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupGap
import LGTLean.Models.YangMills.StrongCouplingGroundVector
import LGTLean.Realization.SpecialUnitaryGap

/-!
# The gap on the square lattice at strong coupling, for a compact gauge group

For a compact matrix group with a gap `c > 0` of the electric energy `E²` of a link above the
constant functions, `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`, `a_e ≥ a₀ > 0`,
`|β_p| ≤ B`, on the `L × L` square lattice with open boundary, without a cutoff. If

`160 e N B < a₀ c`, `e = exp 1`, `N` the size of the matrices,

then for **every** `L` there is a normalized gauge-invariant ground vector `Ω` with a gap of at
least `(4/5) a₀ c` on all states (`LGT.YangMills.IsLinkBasis.exists_groundVector_square`). So the
hypothesis of a gap on the gauge-invariant states, uniform in `L`, holds there, and the Hamiltonian
with the penalties for static charges has `Ω` as its ground state with the same gap, in the form of
the general theory (`LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_square`).

For `SU(N)`, `N ≥ 2`, with the Kogut–Susskind couplings `a_e = g²/2`, `β_p = -1/(2 g²)` the
condition is `160 e N < g⁴ C_F`, `C_F = (N² - 1)/(2 N)`, and the gap is at least `(2/5) g² C_F`
(`LGT.YangMills.exists_isGappedGroundState_specialUnitary`).

These are statements at strong coupling on a lattice of fixed spacing. The condition is sufficient
and not sharp. Nothing is said about smaller `g` or about the continuum limit. A group with several
components or a finite group has no gap `c`, and is not covered.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Group G] in
/-- The condition of strong coupling on the square lattice. -/
theorem exists_isStrongCoupling_square (N : ℕ) {a₀ B : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (ha₀ : 0 < a₀)
    (hstrong : 160 * Real.exp 1 * N * B < a₀ * c) :
    ∃ ρ v : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ}, (∀ e, a₀ ≤ a e) →
      (∀ p, ‖β p‖ ≤ B) →
        IsStrongCoupling (squareLinks L) N a (plaquettes L) (fun p ↦ (ρ : ℂ)⁻¹ * β p) c (a₀ * c) v
          4 2 := by
  have hac : 0 < a₀ * c := mul_pos ha₀ hc
  set x := 160 * Real.exp 1 * N * B / (a₀ * c) with hx
  have hx1 : x < 1 := (div_lt_one hac).2 hstrong
  set ρ := max x (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  refine ⟨ρ, 2 * (B / ρ) * N, hρ0, max_lt hx1 (by norm_num), fun {L a β} ha hβ ↦ ?_⟩
  refine ⟨hac, fun e ↦ mul_le_mul_of_nonneg_right (ha e) hc.le, by positivity, fun p ↦ ?_,
    by norm_num, fun p ↦ (length_plaquette p).le, card_filter_mem_links_plaquette_le, ?_⟩
  · have h1 : ‖(ρ : ℂ)⁻¹ * β p‖ ≤ B / ρ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hβ p) hρ0.le
    gcongr
  · have h2 : (√2 : ℝ) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    have h3 : 160 * Real.exp 1 * N * B ≤ ρ * (a₀ * c) := (div_le_iff₀ hac).1 (le_max_left _ _)
    rw [h2]
    push_cast
    have h4 : 2 * Real.exp 1 * (4 * (2 * (B / ρ) * N)) * 2 * (4 + 1) =
        160 * Real.exp 1 * N * B / ρ := by ring
    rw [h4, div_le_iff₀ hρ0]
    linarith

/-- **A gap that does not depend on the size of the square lattice, at strong coupling.** If
`160 e N B < a₀ c`, then for every `L`, all `a_e ≥ a₀` and all `|β_p| ≤ B` there is a normalized
gauge-invariant vector `Ω` with `H Ω = E₀ Ω` and
`E₀ ‖y‖² + (4/5) a₀ c (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for all algebraic states `y`. -/
theorem IsLinkBasis.exists_groundVector_square (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {a₀ B : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * B < a₀ * c) {L : ℕ} {a : Link L → ℝ}
    {β : Corner L → ℂ} (ha : ∀ e, a₀ ≤ a e) (hβ : ∀ p, ‖β p‖ ≤ B) :
    ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
      ∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
          4 / 5 * (a₀ * c) * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
            (toL2 (configBasis b _ (Link L)) y) := by
  obtain ⟨ρ, v, hρ0, hρ, hs⟩ := exists_isStrongCoupling_square (c := c) (Fintype.card n) hB hc ha₀
    hstrong
  have hs' := hs ha hβ
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ := hb.exists_groundVector_of_isStrongCoupling hT hc hρ0 hρ
    (fun e ↦ ha₀.trans_le (ha e)) hs'
  refine ⟨Ω, E₀, h1, h2, h3, fun y ↦ le_trans ?_ (h4 y)⟩
  have h5 := hs'.le_linkGap
  have h6 : 4 / 5 * (a₀ * c) ≤ linkGap (a₀ * c) v 4 2 := by
    refine le_trans (le_of_eq ?_) h5
    push_cast
    ring
  have h7 := norm_inner_le_norm (𝕜 := ℂ) Ω (toL2 (configBasis b _ (Link L)) y)
  rw [h1, one_mul] at h7
  have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 h8))

/-- **The gapped ground state of the Hamiltonian with the penalties, without a hypothesis on the
gap**: at strong coupling, `160 e N B < a₀ c`, there is a finite set `s ⊆ G` such that for every `L`
the ground vector `Ω` of `H` is a ground state with the gap `(4/5) a₀ c` on all states of `H` plus
the penalties for static charges, for the family of terms of the general theory. -/
theorem IsLinkBasis.exists_isGappedGroundState_square (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (hc : 0 < c) {a₀ B : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hstrong : 160 * Real.exp 1 * Fintype.card n * B < a₀ * c) :
    ∃ s : Finset G, ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ}, (∀ e, a₀ ≤ a e) →
      (∀ p, ‖β p‖ ≤ B) → ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ),
        (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
        (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
        FluxTail.IsGappedGroundState (fun k : Link L → κ ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.gaugeTerm β (vertexPenaltyL2 b (squareLinks L) s
            (32 * (4 / 5 * (a₀ * c)))) p) Ω E₀ (4 / 5 * (a₀ * c)) := by
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_gaugeTerm hT hTh ha₀
    (Δ := 4 / 5 * (a₀ * c)) (by positivity)
  refine ⟨s, fun {L a β} ha hβ ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ := hb.exists_groundVector_square hT hc ha₀ hB hstrong ha hβ
  exact ⟨Ω, E₀, h2, h3, hs ha h1 h2 h3 fun y _ ↦ h4 y⟩

end General

/-- **`SU(N)`, `N ≥ 2`, on the square lattice at strong coupling**, with the Kogut–Susskind
couplings `H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`: if `160 e N < g⁴ C_F`,
`C_F = (N² - 1)/(2 N)`, then there are an orthonormal eigenbasis of the electric energy of a link
and a finite set `s` of group elements such that for every `L` the Hamiltonian has a gauge-invariant
eigenvector `Ω` that is a ground state with the gap `(2/5) g² C_F` on all states of `H` plus the
penalties for static charges. The gap does not depend on `L`. -/
theorem exists_isGappedGroundState_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g : ℝ}
    (hg : 160 * Real.exp 1 * Fintype.card n < g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (s : Finset (specialUnitaryGroup n ℂ)),
      ∀ L : ℕ, ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ),
        (∀ v h, vertexGaugeL2 b (squareLinks L) v h Ω = Ω) ∧
        (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω k =
            E₀ * Ω k) ∧
        FluxTail.IsGappedGroundState (fun k : Link L → κ ↦ ∑ e, g ^ 2 / 2 * ev (k e))
          (∑ p, hb.gaugeTerm (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
            (vertexPenaltyL2 b (squareLinks L) s
              (32 * (2 / 5 * (g ^ 2 * fundamentalCasimir n)))) p) Ω E₀
          (2 / 5 * (g ^ 2 * fundamentalCasimir n)) := by
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) ≤ 160 * Real.exp 1 * Fintype.card n := by positivity
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  have hstrong : 160 * Real.exp 1 * Fintype.card n * (1 / (2 * g ^ 2)) <
      g ^ 2 / 2 * fundamentalCasimir n := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    calc _ < g ^ 4 * fundamentalCasimir n := hg
      _ = _ := by ring
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_square hT hTh hF (a₀ := g ^ 2 / 2)
    (B := 1 / (2 * g ^ 2)) (by positivity) (by positivity) hstrong
  refine ⟨κ, b, ev, o, hb, s, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3⟩ := hs (L := L) (a := fun _ ↦ g ^ 2 / 2)
    (β := fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (fun _ ↦ le_rfl) fun _ ↦ by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]
  have h4 : 4 / 5 * (g ^ 2 / 2 * fundamentalCasimir n) =
      2 / 5 * (g ^ 2 * fundamentalCasimir n) := by ring
  rw [h4] at h3
  exact ⟨Ω, E₀, h1, h2, h3⟩

end YangMills

end LGT
