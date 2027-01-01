/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.LocalTerms

/-!
# Local charges conserved by the first order only

Let `N` be a charge with integer spectrum that is a sum of on-site terms, and let `h_i` be local
terms of the strength `J` at a site, as in `LGTLean.Net.LocalSchriefferWolff.LocalTerms`. The
effective Hamiltonian of `λ N + Σ_i h_i` commutes with `N` up to an exponentially small remainder,
and its leading term is the sum of the averages `𝒟(h_i)` over the period of `N`. A local operator
`K` that commutes with `N` and with these averages, but not necessarily with the higher orders, is
conserved for times of order `λ`:
```
‖τ_t(K) - K‖ ≤ (λ₁ / λ) ‖K‖ (2 e^{(κ₀ - κ') |S|} + 6 |t| |S| J),    K ∈ 𝔄(S),  λ ≥ λ₁,
```
with a bound that does not depend on the number of sites
(`ManyBody.norm_flow_sub_le_of_commute_average`). A resonance of second order shows that no better
power of `λ` holds in general (`LGTLean.Models.QuantumLinkRing.NoncompliantResonance`).

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.norm_flow_sub_le_of_commute_average`.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage

namespace ManyBody

open Potential

variable {V : Type*} {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A}
  [Finite V] [DecidableEq V] {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
  {κ₀ κ' lam J : ℝ}

/-- **Conservation for times of order `λ`.** Let `N` be self-adjoint with `exp (2 π i N) = 1`,
acting on every region through an element of the region, and let the terms `h_i`, localized in
nonempty `T_i` and with a self-adjoint potential, satisfy
`Σ_{i : x ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every site.
If `K ∈ 𝔄(S)` commutes with `N` and with the average of every `h_i` over the period of `N`,
then for `λ ≥ λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and all `t`
`‖τ_t(K) - K‖ ≤ (λ₁ / λ) ‖K‖ (2 e^{(κ₀ - κ') |S|} + 6 |t| |S| J)`
under `λ N + Σ_i h_i`. -/
theorem norm_flow_sub_le_of_commute_average (hN : IsSelfAdjoint N)
    (hs : star (gather T h) = gather T h)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
    (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hJ0 : 0 < J) (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : energyScale J κ₀ κ' ≤ lam) {S : Finset V} (hS : S.Nonempty) {K : A}
    (hK : K ∈ 𝔄.region S) (hKN : Commute N K) (hKh : ∀ i, Commute (average N (h i)) K) (t : ℝ) :
    ‖flow (lam • N + ∑ i, h i) t K - K‖ ≤
      energyScale J κ₀ κ' / lam * ‖K‖ *
        (2 * Real.exp ((κ₀ - κ') * #S) + 6 * |t| * #S * J) := by
  let _ := Fintype.ofFinite V
  have he : 0 < energyScale J κ₀ κ' := by
    have h1 := sub_pos.mpr hκ
    rw [energyScale]
    positivity
  have hl : 0 < lam := he.trans_le hlam
  -- the order of the transformation
  set x := lam / energyScale J κ₀ κ' with hx
  have hx1 : 1 ≤ x := (one_le_div he).mpr hlam
  set n := ⌊x⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hx1
  have hnl : n * energyScale J κ₀ κ' ≤ lam :=
    (le_div_iff₀ he).mp (Nat.floor_le (zero_le_one.trans hx1))
  have hpow : ((1 : ℝ) / 2) ^ n ≤ energyScale J κ₀ κ' / lam := by
    have h1 : x ≤ 2 ^ n := by
      have h2 : x < n + 1 := Nat.lt_floor_add_one x
      have h3 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
      linarith
    rw [one_div, inv_pow, ← inv_div, ← hx]
    exact inv_anti₀ (one_pos.trans_le hx1) h1
  obtain ⟨Y, D', V', hE⟩ := exists_isEffectiveHamiltonian (𝔄 := 𝔄) hN hs hl hper hloc hh hT hκ' hκ
    hn hJ0.le hJ hnl
  -- the leading term and the rest
  set D₁ := gather T fun i ↦ average N (h i) with hD₁
  have hG : IsSelfAdjoint (lam • N + ∑ i, h i) := by
    rw [← total_gather T h]
    exact ((IsSelfAdjoint.all lam).smul hN).add (isSelfAdjoint_total hs)
  have hconj : Y * (lam • N + ∑ i, h i) * star Y =
      (lam • N + total D₁) + (total (D' - D₁) + total V') := by
    rw [hE.conj_eq, total_sub]
    abel
  have hB : Commute (lam • N + total D₁) K := by
    refine (hKN.smul_left lam).add_left ?_
    rw [hD₁, total_gather]
    exact Commute.sum_left _ _ _ fun i _ ↦ hKh i
  refine (norm_flow_sub_le_of_conj hG hE.mem_unitary hconj hB t).trans ?_
  have h1 := hE.norm_conj_sub_le S hS K hK
  have hD₁l : IsLocal 𝔄.closure D₁ := by
    refine isLocal_gather fun i ↦ ?_
    obtain ⟨M, hM, hM'⟩ := hloc (T i)
    have hi := 𝔄.region_le_closure _ (hh i)
    have := average_mem (𝔄.isClosed_closure (T i)) hM hi (hM' M hM) (hM' _ hi)
    rwa [add_sub_cancel] at this
  have hK' := 𝔄.region_le_closure S hK
  have hc : ∀ {Φ : Finset V → A} {B : ℝ}, IsLocal 𝔄.closure Φ → localNorm κ' Φ ≤ B →
      ‖⁅total Φ, K⁆‖ ≤ 2 * #S * ‖K‖ * B := fun {Φ B} hΦ hB' ↦ by
    have h2 := (HasFiniteNorm.of_finite κ' Φ 1).normLE.norm_lie_totalOn_local_le hκ' hΦ hK'
      (Λ := univ) (m := 0) fun Z _ _ hZ ↦ absurd hZ (Nat.not_lt_zero _)
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul, totalOn_univ] at h2
    exact h2.trans (by gcongr)
  have h2 := hc (fun Z ↦ sub_mem (hE.isLocal_diag Z) (hD₁l Z)) hE.localNorm_diag_sub_le
  have h3 := hc hE.isLocal_rest hE.localNorm_rest_le
  have h4 : ‖⁅total (D' - D₁) + total V', K⁆‖ ≤
      2 * #S * ‖K‖ * (energyScale J κ₀ κ' / lam * J) +
        2 * #S * ‖K‖ * (energyScale J κ₀ κ' / lam * (2 * J)) := by
    have h5 : ⁅total (D' - D₁) + total V', K⁆ = ⁅total (D' - D₁), K⁆ + ⁅total V', K⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add h2 (h3.trans ?_))
    gcongr
  calc _ ≤ 2 * (energyScale J κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S) * ‖K‖)) + |t| * _ :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left h4 (abs_nonneg t))
    _ = _ := by ring

end ManyBody
