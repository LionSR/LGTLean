/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTruncation
import LGTLean.Examples.PEPS.GaugeTheoryGroundStates
import LGTLean.States.GroundStatePEPS.SmallSquares

/-!
# The ground state of compact QED in 2+1 dimensions and gauge-invariant PEPS: local observables

Consider pure compact QED on the open square `{0, …, L - 1}²`,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†)`,

with integer fluxes `l_e` and no truncation, and let `Ω` be its ground state at strong coupling,
`g⁴ > 48 e`, `e` Euler's number.

**Theorem** (`LGT.CompactQED.exists_isLinkPEPS_forall_norm_sub_le`). For every `ε > 0` and `n` there
are `M`, `C` and `κ` such that for all `L ≥ 1` there is a normalized state `Ψ` of the links with the
fluxes `|l_e| ≤ M` with three properties: it obeys Gauss' law `(div l)(v) = 0` exactly, it is a
projected entangled pair state (PEPS) of bond dimension at most `C L^κ`, and for every bounded
operator `A` on at most `n` links

`|⟨Ψ, A Ψ⟩ - ⟨Ω, A Ω⟩| ≤ ε ‖A‖`.

With an explicit error (`LGT.CompactQED.exists_isLinkPEPS_norm_sub_le`): for every `M ≥ 1` there are
`C` and `κ` such that for all `L ≥ 2` a state `Ψ` of this kind satisfies, for operators `A` on a set
`Y` of links,

`|⟨Ψ, A Ψ⟩ - ⟨Ω, A Ω⟩| ≤ (C₀ |Y| (2/g²)^M/M! + 4/L) ‖A‖`,

with `C₀` independent of `M` and `L`. The first term is the truncation of the flux
(`LGTLean/Examples/CompactQEDFluxTruncation.lean`), the second the approximation of the truncated
ground state by a PEPS up to `2/L` (`LGTLean/Examples/PEPS/GaugeTheoryGroundStates.lean`). In the
first theorem the squares with `4/L > ε/2` are covered by the truncated ground state itself, which
on a square of bounded size is a PEPS of bounded bond dimension
(`LGTLean/States/GroundStatePEPS/SmallSquares.lean`).

Nothing is assumed besides the condition on `g`: the ground state `Ω` exists, is unique up to a
phase and has a gap independent of `L` (`LGT.CompactQED.exists_isCubeGroundState`).

*Limits.* The theorem is one at strong coupling. The numbers `C` and `κ` depend on the truncation
`M` and so on `ε` and `n`; no bound of them in terms of `ε` and `n` is stated, and the constants are
not optimized. No bound of `‖Ψ - Ω‖` independent of `L` is claimed: the theorem is about the mean
values of operators on a bounded number of links. There is one state `Ψ` for each `L`; nothing is
said about a limit of large volume of its tensors or about how to find them.

The statements are the library's own; the variational class is that of arXiv:1407.1025 and
arXiv:1511.08426, the Hamiltonian that of arXiv:1503.02312, `eq:abKS` (line 726), and the input on
projected entangled pair states is
`TNLean.PEPS.Approximation.rangePolynomialPEPSApproximation_explicit`.

## Main results

* `LGT.CompactQED.exists_isFluxBoxGroundState_gauss` — the truncated ground state obeys Gauss' law.
* `LGT.CompactQED.exists_isLinkPEPS_norm_sub_le` — the approximation with an explicit error.
* `LGT.CompactQED.exists_isLinkPEPS_forall_norm_sub_le` — **for every accuracy the local observables
  of the untruncated ground state are those of a gauge-invariant projected entangled pair state of
  polynomial bond dimension**.
-/

open Finset ManyBody Matrix Real
open scoped lp

noncomputable section

namespace LGT

open FluxTail GroundStatePEPS

namespace CompactQED

variable {g : ℝ}

/-- For two dimensions the condition of strong coupling on a cube is `g⁴ > 48 e`. -/
private theorem strong_two (hg : 48 * exp 1 < g ^ 4) :
    48 * exp 1 * (2 - 1 : ℕ) < g ^ 4 := by
  simpa using hg

/-- **The ground state for the fluxes `|l_e| ≤ M` obeys Gauss' law without static charges**, at
strong coupling on every open square. -/
theorem exists_isFluxBoxGroundState_gauss (hg : 48 * exp 1 < g ^ 4) (L M : ℕ) :
    ∃ Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M),
      IsFluxBoxGroundState 2 L M g Ω ∧
        ∀ l, Ω l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : ℤ)) v = 0 := by
  classical
  have hg0 := ne_zero_of_strong_cube (by positivity) le_rfl (strong_two hg)
  have hg2 : 0 < g ^ 2 := by positivity
  have hN := isFluxEnergy g
  have hcard (e : HypercubicOpenLink L 2) :
      (univ.filter fun p ↦ squareShift L (1 : ℤ) p e ≠ 0).card ≤ 2 := by
    refine (card_le_card fun p hp ↦ ?_).trans (card_filter_flow_hypercubicOpenSquare_le e)
    refine mem_filter.2 ⟨mem_univ _, fun h ↦ (mem_filter.1 hp).2 ?_⟩
    rw [squareShift, h, zero_smul]
  obtain ⟨hm, E₀, Ω, h1, h2, h3, h4⟩ := exists_isGapped_registerInteraction
    (R := Icc (-(M : ℤ)) M) (φ := fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) (c := (g ^ 2)⁻¹ / 2)
    (Δ := g ^ 2 / 2) (w := squareShift L 1) (n := 2) (k₀ := 4) (by positivity) hN.map_zero
    (fun b hb ↦ hN.le_of_ne (by positivity) hb) (by positivity) (by norm_num)
    (fun p ↦ by
      rw [filter_squareShift_ne_zero one_ne_zero]
      exact card_filter_flow_square_le p) hcard (by
      rw [show 4 * ((4 : ℕ) + 2) * exp 1 * (2 : ℕ) * ((g ^ 2)⁻¹ / 2) = 24 * exp 1 / g ^ 2 by
        push_cast; ring, div_lt_div_iff₀ hg2 two_pos]
      linarith [show g ^ 2 * g ^ 2 = g ^ 4 by ring])
  refine ⟨Ω, ?_, fun l hl v ↦ ?_⟩
  · rw [← truncatedHamiltonian_eq] at h3 h4
    exact isFluxBoxGroundState_of_isGapped h1 hm.le h3 h4
  · have h5 := eq_of_groundSpace_eq_span
      (χ := fun l ↦ (hypercubicOpen L 2).divergenceHom ℤ (lift l))
      (fun l l' ↦ eq_of_hamiltonian_registerInteraction_ne_zero _ fun p ↦
        ((hypercubicOpen L 2).divergenceHom_eq_iff).2 (divergence_squareShift 1 p)) h4 h2 hl
    rw [lift_zero, map_zero] at h5
    exact congrFun h5 v

/-- The mean values in two unit vectors at the distance `2/L` differ by at most `(4/L) ‖A‖`. -/
private theorem norm_boxIncl_sub_le {L M : ℕ}
    {Ψ Φ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M)} (hΨ : ‖Ψ‖ = 1)
    (hΦ : ‖Φ‖ = 1) (h : ‖Ψ - Φ‖ ≤ 2 / L)
    (A : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ)) :
    ‖vectorFunctional (boxIncl (registerEmb _ _) Ψ) A -
      vectorFunctional (boxIncl (registerEmb _ _) Φ) A‖ ≤ 4 / L * ‖A‖ := by
  have h1 := norm_vectorFunctional_sub_le_of_norm_sub
    (ψ := boxIncl (registerEmb (HypercubicOpenLink L 2) (Icc (-(M : ℤ)) M)) Ψ)
    (φ := boxIncl (registerEmb _ _) Φ) (by rw [LinearIsometry.norm_map, hΨ])
    (by rw [LinearIsometry.norm_map, hΦ]) A
  rw [← map_sub, LinearIsometry.norm_map] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)) (norm_nonneg A))

/-- **Local observables of compact QED from projected entangled pair states, with an explicit
error.** Let `g⁴ > 48 e`. There is a number `C₀`, that depends on `g` only, and for every `M ≥ 1`
there are `C` and `κ` such that for all `L ≥ 2` a normalized state `Ψ` of the links of the open
square `{0, …, L - 1}²` with the fluxes `|l_e| ≤ M` exists that obeys Gauss' law exactly, is a
projected entangled pair state of bond dimension at most `C L^κ`, and satisfies

`|⟨Ψ, A Ψ⟩ - ⟨Ω, A Ω⟩| ≤ (C₀ |Y| (2/g²)^M/M! + 4/L) ‖A‖`

for every bounded operator `A` on a set `Y` of links, `Ω` the ground state of compact QED without
truncation. -/
theorem exists_isLinkPEPS_norm_sub_le (hg : 48 * exp 1 < g ^ 4) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ M : ℕ, 0 < M → ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M), ‖Ψ‖ = 1 ∧
        (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : ℤ)) v = 0) ∧
        IsLinkPEPS (0 : Icc (-(M : ℤ)) M) (C * (L : ℝ) ^ κ) Ψ ∧
        ∀ Ω : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ), IsCubeGroundState 2 L g Ω →
          ∀ (Y : Finset (HypercubicOpenLink L 2))
            (A : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ)),
            A ∈ (linkNet (HypercubicOpenLink L 2) ℤ).region Y →
            ‖vectorFunctional (boxIncl (registerEmb _ _) Ψ) A - vectorFunctional Ω A‖ ≤
              (C₀ * Y.card * ((2 / g ^ 2) ^ M / M.factorial) + 4 / L) * ‖A‖ := by
  have hg0 := ne_zero_of_strong_cube (by positivity) le_rfl (strong_two hg)
  obtain ⟨C₀, hC₀, h⟩ := exists_norm_fluxBox_sub_le le_rfl (strong_two hg)
  refine ⟨C₀, hC₀, fun M hM ↦ ?_⟩
  obtain ⟨C, κ, hC, hκ, h1⟩ := exists_isLinkPEPS hM hg0 hg
  refine ⟨C, κ, hC, hκ, fun L hL ↦ ?_⟩
  obtain ⟨E₁, Φ, hΦ1, hgap, hspan, Ψ, hΨ1, hΨ, hgauss, hP⟩ := h1 L hL
  refine ⟨Ψ, hΨ1, hgauss, hP, fun Ω hΩ Y A hA ↦ ?_⟩
  have hm : 0 ≤ g ^ 2 / 2 - 4 * exp 1 / g ^ 2 := by
    simpa using (gap_pos_of_strong le_rfl (strong_two hg)).le
  have h2 := h L M Ω hΩ Φ (isFluxBoxGroundState_of_isGapped hΦ1 hm hgap hspan) Y A hA
  rw [show 2 * √((2 - 1 : ℕ) : ℝ) / g ^ 2 = 2 / g ^ 2 by simp] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (norm_boxIncl_sub_le hΨ1 hΦ1 hΨ A) h2).trans_eq ?_)
  ring

/-- **Local observables of compact QED in 2+1 dimensions are given by gauge-invariant projected
entangled pair states of polynomial bond dimension, for every accuracy.** Let `g⁴ > 48 e`. For every
`ε > 0` and `n` there are `M`, `C` and `κ` such that for all `L ≥ 1` a normalized state `Ψ` of the
links of the open square `{0, …, L - 1}²` with the fluxes `|l_e| ≤ M` exists that obeys Gauss' law
exactly, is a projected entangled pair state of bond dimension at most `C L^κ`, and satisfies

`|⟨Ψ, A Ψ⟩ - ⟨Ω, A Ω⟩| ≤ ε ‖A‖`

for every bounded operator `A` on at most `n` links, `Ω` the ground state of compact QED without
truncation. -/
theorem exists_isLinkPEPS_forall_norm_sub_le (hg : 48 * exp 1 < g ^ 4) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) :
    ∃ (M : ℕ) (C κ : ℝ), 0 < C ∧ 0 < κ ∧ ∀ L : ℕ, 1 ≤ L →
      ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → Icc (-(M : ℤ)) M), ‖Ψ‖ = 1 ∧
        (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ (l e : ℤ)) v = 0) ∧
        IsLinkPEPS (0 : Icc (-(M : ℤ)) M) (C * (L : ℝ) ^ κ) Ψ ∧
        ∀ Ω : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ), IsCubeGroundState 2 L g Ω →
          ∀ Y : Finset (HypercubicOpenLink L 2), Y.card ≤ n →
            ∀ A : ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ) →L[ℂ] ℓ²(HypercubicOpenLink L 2 → ℤ, ℂ),
            A ∈ (linkNet (HypercubicOpenLink L 2) ℤ).region Y →
            ‖vectorFunctional (boxIncl (registerEmb _ _) Ψ) A - vectorFunctional Ω A‖ ≤
              ε * ‖A‖ := by
  have hg0 := ne_zero_of_strong_cube (by positivity) le_rfl (strong_two hg)
  obtain ⟨M₀, hM₀⟩ := exists_forall_norm_fluxBox_sub_le le_rfl (strong_two hg) (half_pos hε) n
  set M := max M₀ 1 with hMd
  have hM : 0 < M := by omega
  have h := hM₀ M (le_max_left _ _)
  obtain ⟨C, κ, hC, hκ, h1⟩ := exists_isLinkPEPS hM hg0 hg
  obtain ⟨L₁, hL₁⟩ := exists_nat_ge (8 / ε)
  set L₀ := max L₁ 1 with hLd
  set D : ℝ := (Fintype.card (Fin 2 → Icc (-(M : ℤ)) M) : ℝ) ^ (L₀ * L₀) with hD
  have hq : (1 : ℝ) ≤ Fintype.card (Fin 2 → Icc (-(M : ℤ)) M) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨fun _ : Fin 2 ↦ (0 : Icc (-(M : ℤ)) M)⟩
  refine ⟨M, max C D, κ, hC.trans_le (le_max_left _ _), hκ, fun L hL ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLκ : 1 ≤ (L : ℝ) ^ κ := one_le_rpow hL1 hκ.le
  rcases le_or_gt L L₀ with hs | hs
  · -- a small square: the ground state itself
    obtain ⟨Φ, hΦ, hgauss⟩ := exists_isFluxBoxGroundState_gauss hg L M
    refine ⟨Φ, hΦ.1, hgauss, (isLinkPEPS_card_pow hL 0 Φ).mono ?_, fun Ω hΩ Y hY A hA ↦
      (h L Ω hΩ Φ hΦ Y hY A hA).trans
        (mul_le_mul_of_nonneg_right (half_le_self hε.le) (norm_nonneg A))⟩
    calc _ ≤ D := pow_le_pow_right₀ hq (Nat.mul_le_mul hs hs)
      _ ≤ max C D := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) hLκ
  · -- a large square
    obtain ⟨E₁, Φ, hΦ1, hgap, hspan, Ψ, hΨ1, hΨ, hgauss, hP⟩ := h1 L (by omega)
    refine ⟨Ψ, hΨ1, hgauss, hP.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun Ω hΩ Y hY A hA ↦ ?_⟩
    have hm : 0 ≤ g ^ 2 / 2 - 4 * exp 1 / g ^ 2 := by
      simpa using (gap_pos_of_strong le_rfl (strong_two hg)).le
    have h2 := h L Ω hΩ Φ (isFluxBoxGroundState_of_isGapped hΦ1 hm hgap hspan) Y hY A hA
    have h3 : (8 : ℝ) / ε ≤ L := hL₁.trans (by exact_mod_cast (le_max_left _ _).trans hs.le)
    have h4 : (4 : ℝ) / L ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at h3
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ((norm_boxIncl_sub_le hΨ1 hΦ1 hΨ A).trans
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg A))) h2).trans_eq ?_)
    ring

end CompactQED

end LGT
