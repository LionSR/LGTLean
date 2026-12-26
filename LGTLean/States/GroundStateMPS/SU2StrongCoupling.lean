/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.BondDimension
import LGTLean.States.GroundStateMPS.Schwinger
import LGTLean.States.GroundStateMPS.SU2Gauge

/-!
# Matrix product states for `SU(2)` lattice gauge theory with fermions at strong coupling

For the ground state `Ω` of `SU(2)` lattice gauge theory with fermions on an open chain of `L`
links, without truncation of the links, with a gap `Δ` over all static charges, and for an accuracy
`0 < ε ≤ 1`, the cutoff `j_l < 2Λ₀` with `Λ₀` of the order of `log((L + 1) / ε)`
(`LGT.GroundStateMPS.spinCutoff`) gives a gauge-invariant matrix product state at a distance of at
most `ε` from `Ω`, with the bond dimension `x^{C log log x}`, `x = 24 (L + 1) / ε`
(`LGT.GroundStateMPS.exists_isOpenMPS_su2`): almost polynomial in the length and the inverse
accuracy.

At strong coupling and for masses of alternating or arbitrary signs, `|m_v| ≥ M > 0`, the gap is
proved uniformly in the length of the chain
(`LGT.SU2Lattice.Untruncated.exists_gapped_groundState_chain`), and the two statements together
have no hypothesis on the ground state or the gap
(`LGT.GroundStateMPS.exists_isOpenMPS_su2_strongCoupling`).

The theorems are the library's own. The numerical study of the ground state and the spectrum of this
model with matrix product states is due to Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1707.06434.
For hopping amplitudes of the order of `M` or `g²`, and for the massless model, the gap over all
static charges remains a hypothesis. The continuum limit is not covered.

## Main definitions

* `LGT.GroundStateMPS.spinCutoff` — the cutoff of the spins.

## Main results

* `LGT.GroundStateMPS.exists_spinBondDim_le` — the growth of the cutoff and of the bond dimension.
* `LGT.GroundStateMPS.exists_isOpenMPS_su2` — **gauge-invariant matrix product states for the ground
  state, for a given gap**.
* `LGT.GroundStateMPS.exists_isOpenMPS_su2_strongCoupling` — **gauge-invariant matrix product states
  for the ground state at strong coupling**, without a hypothesis on the gap.
-/

open Matrix ManyBody TNLean.MPS.AreaLaw
open scoped lp

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail SU2Lattice SU2Lattice.Untruncated
open private fluxCutoff_le from LGTLean.States.GroundStateMPS.Schwinger

variable {g2 κ Δ : ℝ}

/-! ### An explicit cutoff -/

/-- **The cutoff of the spins** for the accuracy `ε`: with
`ℓ = log(192 (L + 1) (1 + 16 L κ / Δ) / ε)` it is `Λ₀ = ⌈ℓ + √(32 √(κ/g²) ℓ)⌉`, and the spins kept
are `j_l < 2Λ₀`. It is the cutoff `LGT.GroundStateMPS.fluxCutoff` of the Schwinger model for the
coupling `√g² / 2`, the bound `4κ` of the hopping terms and the accuracy `ε / 8`. -/
def spinCutoff (L : ℕ) (g2 κ Δ ε : ℝ) : ℕ := fluxCutoff L (√g2 / 2) (4 * κ) Δ 0 (ε / 8)

theorem spinCutoff_pos (L : ℕ) (g2 : ℝ) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 0 < spinCutoff L g2 κ Δ ε :=
  fluxCutoff_pos L _ (by positivity) hΔ 0 (by positivity) (by linarith)

/-- The cutoff satisfies the smallness condition of
`LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS_su2_of_cutoff`. -/
theorem spinCutoff_spec (L : ℕ) (hg : 0 < g2) (hκ0 : 0 < κ) (hΔ : 0 < Δ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : 16 * √(96 * L) * (1 + 16 * L * κ / Δ) *
      Real.exp (-(2 * (spinCutoff L g2 κ Δ ε : ℝ) *
        Real.arsinh (√(g2 / (16 * κ)) * (spinCutoff L g2 κ Δ ε : ℝ) / 8))) ≤ ε := by
  have h := fluxCutoff_spec L (g := √g2 / 2) (κ := 4 * κ) (Δ := Δ) (by positivity) (by positivity)
    hΔ 0 (ε := ε / 8) (by positivity) (by linarith)
  rw [← spinCutoff] at h
  set Λ : ℝ := (spinCutoff L g2 κ Δ ε : ℝ)
  have h1 : √(4 * κ) = 2 * √κ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : √(16 * κ) = 4 * √κ := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hκs : 0 < √κ := Real.sqrt_pos.2 hκ0
  have h3 : |√g2 / 2| * Λ / (8 * √(4 * κ)) = √(g2 / (16 * κ)) * Λ / 8 := by
    rw [abs_of_pos (by positivity), h1, Real.sqrt_div hg.le, h2]
    field_simp
    ring
  have h4 : √(96 * L) ≤ 4 * √(8 * L) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  rw [h3, show 4 * L * (4 * κ) / Δ = 16 * L * κ / Δ by ring] at h
  calc _ ≤ 16 * (4 * √(8 * L)) * (1 + 16 * L * κ / Δ) *
        Real.exp (-(2 * Λ * Real.arsinh (√(g2 / (16 * κ)) * Λ / 8))) := by gcongr
    _ = 8 * (8 * √(8 * L) * (1 + 16 * L * κ / Δ) *
        Real.exp (-(2 * Λ * Real.arsinh (√(g2 / (16 * κ)) * Λ / 8)))) := by ring
    _ ≤ _ := by linarith

/-- **The growth of the cutoff and of the bond dimension.** For fixed `g² > 0`, `κ > 0` and `Δ > 0`
there is a constant `C` such that for every length `L` and every accuracy `0 < ε ≤ 1`, with
`x = 24 (L + 1) / ε`, the cutoff is at most `C log x`, and the bond dimension of
`LGT.GroundStateMPS.exists_gaugeInvariant_isOpenMPS_su2_of_cutoff` is at most `x^{C log log x}`. -/
theorem exists_spinBondDim_le (hg : 0 < g2) (hκ0 : 0 < κ) (hΔ : 0 < Δ) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (spinCutoff L g2 κ Δ ε : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) ∧
      ((spinDim (spinCutoff L g2 κ Δ ε) ^ 2 * areaLawBondDim (L + 1)
        (spinDim (spinCutoff L g2 κ Δ ε)) (16 * κ / Δ) (ε / 8) : ℕ) : ℝ) ≤ Real.exp
          (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) := by
  obtain ⟨C₂, hC₂1, hC₂⟩ := fluxCutoff_le (g := √g2 / 2) (κ := 4 * κ) (Δ := Δ) (by positivity)
    (by positivity) hΔ
  have hlC : 0 ≤ Real.log (16 * C₂) := Real.log_nonneg (by linarith)
  set K := 7 + 6 * Real.log (16 * C₂) with hK
  obtain ⟨C, hC0, hC⟩ := exists_areaLawBondDim_le_of_log_le (θ := 16 * κ / Δ) (by positivity)
    (K := K) (by positivity)
  refine ⟨2 * C₂ + (K + C), by positivity, fun L ε hε hε1 ↦ ?_⟩
  have hℓ3 := three_le_log L hε hε1
  have hΛ0 := spinCutoff_pos L g2 hκ0 hΔ hε hε1
  have hΛ : (spinCutoff L g2 κ Δ ε : ℝ) ≤ 2 * C₂ * Real.log (24 * (L + 1) / ε) := by
    have h1 := hC₂ L 0 (ε / 8) (by positivity) (by linarith)
    rw [Real.sqrt_zero, mul_zero, zero_div, add_zero, ← spinCutoff,
      show 24 * ((L : ℝ) + 1) / (ε / 8) = 8 * (24 * (L + 1) / ε) by field_simp,
      Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    nlinarith
  set Λ₀ := spinCutoff L g2 κ Δ ε
  set ℓ := Real.log (24 * ((L : ℝ) + 1) / ε) with hℓ
  have hlam : 1 ≤ Real.log ℓ :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_d9.le.trans (by linarith))
  have hq1 : 1 ≤ spinDim Λ₀ := spinDim_pos hΛ0
  have hq0 : (0 : ℝ) < spinDim Λ₀ := by exact_mod_cast hq1
  -- the logarithm of the local dimension
  have hq : 1 + 2 * Real.log (spinDim Λ₀) ≤ K * Real.log ℓ := by
    have h1 : (spinDim Λ₀ : ℝ) ≤ (16 * C₂ * ℓ) ^ 3 := by
      have h2 : (spinDim Λ₀ : ℝ) ≤ 256 * (Λ₀ : ℝ) ^ 3 := by exact_mod_cast spinDim_le Λ₀
      refine h2.trans ?_
      have h3 : (Λ₀ : ℝ) ^ 3 ≤ (2 * C₂ * ℓ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hΛ 3
      have h4 : 0 ≤ (C₂ * ℓ) ^ 3 := by positivity
      calc _ ≤ 256 * (2 * C₂ * ℓ) ^ 3 := by linarith
        _ = 2048 * (C₂ * ℓ) ^ 3 := by ring
        _ ≤ 4096 * (C₂ * ℓ) ^ 3 := by linarith
        _ = _ := by ring
    have h2 := Real.log_le_log hq0 h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by linarith)] at h2
    push_cast at h2
    have h3 := mul_nonneg hlC (by linarith : 0 ≤ Real.log ℓ - 1)
    rw [hK]
    linarith
  have hC₂ℓ : 0 ≤ C₂ * ℓ := by positivity
  have hKC : 0 ≤ (K + C) * ℓ := by positivity
  constructor
  · linarith
  · have hD := hC (L + 1) (spinDim Λ₀) (24 * (L + 1) / ε) (ε / 8) (by omega) hq1 (by positivity) hℓ3
      hq (by
        push_cast
        rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hε.le)
      (by linarith)
    have hq2 : (spinDim Λ₀ : ℝ) ^ 2 ≤ Real.exp (K * ℓ * Real.log ℓ) := by
      rw [← Real.exp_log (pow_pos hq0 2), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      push_cast
      have h1 : K * Real.log ℓ ≤ K * Real.log ℓ * ℓ :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    push_cast
    refine (mul_le_mul hq2 hD (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ C₂ * ℓ * Real.log ℓ := by positivity
    linarith

/-! ### The theorems -/

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}

/-- **The ground state of `SU(2)` lattice gauge theory in one space dimension is approximated by
gauge-invariant matrix product states, for a given gap.** Let

`H = (g²/2) Σ_l j_l (j_l + 1) + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`

act on the open chain with the vertices `0, …, L`, with all spins on the links. Let `|t_l| ≤ κ`, and
let the normalized gauge-invariant `Ω` be the ground state over all static charges, with a gap `Δ`.
There is a constant `C` that depends only on `g²`, `κ` and `Δ`, such that for every length, all
masses and every accuracy `0 < ε ≤ 1` a gauge-invariant matrix product state `Ψ`, `‖Ψ‖ = 1`, with
the spins `j_l < 2Λ₀`, `Λ₀ ≤ C log x`, and of bond dimension at most `x^{C log log x}` satisfies
`‖Ψ - Ω‖ ≤ ε`; here `x = 24 (L + 1) / ε`. -/
theorem exists_isOpenMPS_su2 (hU : ∀ g, (D g)ᴴ * D g = 1) (hg : 0 < g2) (hκ0 : 0 < κ)
    (hΔ : 0 < Δ) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ)
      (Ω : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)), (∀ l, ‖t l‖ ≤ κ) →
      IsGappedGroundStateIn (orthoBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ Δ Ω →
      (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ω = Ω) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (Λ₀ D' : ℕ) (Ψ : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)),
        (Λ₀ : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) ∧
        (D' : ℝ) ≤ Real.exp
          (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) ∧
        ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x l, 4 * Λ₀ ≤ (x.2 l).1 → Ψ x = 0) ∧
        (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ψ = Ψ) ∧
        IsOpenMPS (L + 1) (spinDim Λ₀) D' fun c ↦ Ψ (spinConfig L Λ₀ c) := by
  obtain ⟨C, hC0, hC⟩ := exists_spinBondDim_le hg hκ0 hΔ
  refine ⟨C, hC0, fun L m t Ω hκ hΩ hinv ε hε hε1 ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC L ε hε hε1
  obtain ⟨Ψ, h3, h4, h5, h6, h7⟩ := exists_gaugeInvariant_isOpenMPS_su2_of_cutoff hU hg hκ0 hκ hΔ hΩ
    hinv hε hε1 (spinCutoff_pos L g2 hκ0 hΔ hε hε1) (spinCutoff_spec L hg hκ0 hΔ hε hε1)
  exact ⟨_, _, Ψ, h1, h2, h3, h4, fun x l hl ↦ h5 x fun h ↦ absurd (h l) (not_lt.2 hl), h6, h7⟩

/-- **The ground state of `SU(2)` lattice gauge theory with fermions in one space dimension at
strong coupling is a gauge-invariant matrix product state up to small errors, with no hypothesis on
the gap.** Let

`H = (g²/2) Σ_l j_l (j_l + 1) + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`

act on the open chain with the vertices `0, …, L`, with all spins on the links. Let `|m_v| ≥ M > 0`,
for instance `m_v = (-1)^v M`, let `|t_l| ≤ t₀` and `160 √2 e t₀ < min(M, 3g²/8)`. There is a
gauge-invariant ground state `Ω`, unique over all static charges, with a gap of at least
`min(M, 3g²/8) - 32 √2 e t₀`. There is a constant `C` that depends only on `g²`, `M` and `t₀`, such
that for every length `L` and accuracy `0 < ε ≤ 1` a gauge-invariant matrix product state `Ψ`,
`‖Ψ‖ = 1`, with the spins `j_l < 2Λ₀`, `Λ₀ ≤ C log x`, and of bond dimension at most
`x^{C log log x}` satisfies `‖Ψ - Ω‖ ≤ ε`; here `x = 24 (L + 1) / ε`. -/
theorem exists_isOpenMPS_su2_strongCoupling {M t₀ : ℝ} (hU : ∀ g, (D g)ᴴ * D g = 1) (hg : 0 < g2)
    (hM : 0 < M) (ht₀ : 0 < t₀)
    (hsmall : 160 * √2 * Real.exp 1 * t₀ < min M (3 * g2 / 8)) :
    ∃ C, 0 < C ∧ ∀ (L : ℕ) (m : Fin (L + 1) → ℝ) (t : Fin L → ℂ), (∀ v, M ≤ |m v|) →
      (∀ l, ‖t l‖ ≤ t₀) →
      ∃ Ω : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
        (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
        IsGappedGroundStateIn (orthoBasis _ _) (chainHamiltonian D hD g2 m t) Set.univ
          (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀) Ω ∧
        (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ω = Ω) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (Λ₀ D' : ℕ) (Ψ : ℓ²((Fin (L + 1) → Unit ⊕ Fin 2 ⊕ Unit) ×
          (Fin L → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)),
          (Λ₀ : ℝ) ≤ C * Real.log (24 * (L + 1) / ε) ∧
          (D' : ℝ) ≤ Real.exp
            (C * Real.log (24 * (L + 1) / ε) * Real.log (Real.log (24 * (L + 1) / ε))) ∧
          ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x l, 4 * Λ₀ ≤ (x.2 l).1 → Ψ x = 0) ∧
          (∀ g, extend (orthoBasis _ _) (chainGauge D hD L g) Ψ = Ψ) ∧
          IsOpenMPS (L + 1) (spinDim Λ₀) D' fun c ↦ Ψ (spinConfig L Λ₀ c) := by
  have he : 0 < √2 * Real.exp 1 * t₀ := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_isOpenMPS_su2 (D := D) (hD := hD) hU hg ht₀
    (Δ := min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀) (by linarith)
  refine ⟨C, hC0, fun L m t hm ht ↦ ?_⟩
  obtain ⟨Ω, hΩ, -, hinv⟩ := exists_gapped_groundState_chain (D := D) (hD := hD) hg hM hm ht₀.le ht
    hsmall hU
  exact ⟨Ω, hΩ, hinv, fun ε hε hε1 ↦ hC L m t Ω ht hΩ hinv ε hε hε1⟩

end GroundStateMPS

end LGT
