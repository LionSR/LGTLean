/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.ChirpedProtection
import LGTLean.Models.SU2Lattice.TruncatedFermions

/-!
# Protection of the full Gauss law of `SU(2)` with fermions, without a spin cutoff

Let `H₀` be the Kogut–Susskind Hamiltonian of `SU(2)` with a colour doublet of fermions at every
vertex of a finite lattice of any kind, with all spins on the links, and let `Σ_j W_j` be a
perturbation by bounded symmetric terms, each localized in a connected set of at most `z` vertices.
The perturbation need not be gauge invariant.

Let `P_v` be the projection onto the states that are invariant under all gauge transformations at
the vertex `v`. If the doublet `D` maps onto `SU(2)`, these are the states in which the angular
momenta of the links and of the matter at `v` are coupled to the spin `0`. If the steps
`e^{-iτ(H₀ + Σ_j W_j)}` alternate with the phases `Π_v (P_v + e^{-iθ_k a_v} (1 - P_v))`, with angles
that grow linearly in `k` and integers `1 ≤ a_v ≤ 2^{N - 1}`, then every `P_v` is conserved in the
operator norm on all states up to
```
(2 r + 1)^p (4^z / 2) δ₀ ( √(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2 ) ,
```
`t = n τ`, `μ = 2^N`, where the balls of radius `z - 1` have at most `N` vertices and `p` is the
number of vertices plus the number of links of a set `T_j`
(`LGT.SU2Lattice.Untruncated.exists_chirped_gauss_protection`). In particular a gauge-invariant
state remains gauge invariant at every vertex up to this number times its norm. The bound contains
neither the number of vertices, nor the spins, nor the coupling `g²`, nor the masses, and tends to
zero like `√(τ ln (1/τ))` for a fixed time `t`.

The third component of the Gauss law alone is treated in
`LGTLean.Models.SU2Lattice.ChirpedProtection`. There the phases are gauge transformations, products
of operators on single links and vertices, but transitions to states with `G^z_v = 0` and a total
spin at `v` different from zero remain. Here the phase at `v` is not a gauge transformation: it is
controlled by the total spin at `v`, a joint operation on the matter at `v` and on all links that
end there.

*Sources.* The Hamiltonian is arXiv:1503.02312v2, `eq:KS_Ham`; the projections of a compact group
are those of arXiv:1407.1025v2, lines 105–109. The angles and the bound are not taken from a source.
The general statement is `LGT.GaugeSystem.exists_chirped_gauss_protection`.
-/

open Finset Matrix ManyBody ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)

local notation "𝕊" => RepBasis.system D (normCoupling D hD) Λ

variable {D} in
/-- The gauge transformations of the colour doublet are unitary in the occupation basis. -/
theorem isAdjoint_charge (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ) (g : G) :
    IsAdjoint SU2Fermion.siteBasis ((FermionFock.matter D).charge g)
      ((FermionFock.matter D).charge g⁻¹).val := fun u v ↦ by
  change basisInner _ (FermionFock.secondQ (D g) u) v =
    basisInner _ u (FermionFock.secondQ (D g⁻¹) v)
  have h1 : D g⁻¹ = (D g)ᴴ := D.map_inv_eq_star (hU g)
  rw [SU2Fermion.basisInner_siteBasis, FermionFock.fockInner_secondQ_left, h1]

/-- **The gauge group acts by unitary operators** on the states with all spins. -/
theorem isUnitaryGauge [DecidableEq V] [Finite V] [Finite E]
    (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ) : (𝕊).IsUnitaryGauge (configBasis V E) :=
  GaugeSystem.isUnitaryGauge_tensor
    (fun _ ↦ isAdjoint_gaugeLink_left hD fun g ↦ mem_unitaryGroup_iff'.mp (hU g))
    (fun _ ↦ isAdjoint_gaugeLink_right hD fun g ↦ mem_unitaryGroup_iff'.mp (hU g))
    fun _ ↦ isAdjoint_charge hU

variable [LinearOrder V] [Fintype V] [Fintype E]

/-- **The spins of the links and the numbers of fermions are gauge-invariant local labels.** -/
theorem isGaugeLabels_charge :
    (𝕊).IsGaugeLabels (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (configBasis V E)
      (charge V E) Λ.innerSites :=
  GaugeSystem.isGaugeLabels_of_diagonal
    (A := fun _ ↦ LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ)) (B := fun _ ↦ siteNumber)
    (fun _ ↦ RepBasis.electric_mem_invariants (normCoupling D hD) _)
    (fun e q ↦ by
      rw [linkEmb_configBasis D hD Λ e (electric_linkBasis fun k : ℕ ↦ (k : ℂ))]
      simp)
    (fun _ ↦ FermionFock.totalNumber_mem_invariants D)
    (fun _ ↦ SU2Fermion.siteBasis.ext fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, siteNumber_siteBasis, map_smul,
        SU2Fermion.parity_siteBasis, map_smul, siteNumber_siteBasis, smul_comm])
    fun v q ↦ by
      rw [matterEmb_configBasis D hD Λ v siteNumber_siteBasis, occupation_eq]
      simp

/-- **The full Gauss law of `SU(2)` with fermions is protected uniformly in the spins and in the
volume.** Let the balls of radius `z - 1` of the graph `Γ` have at most `N` vertices. There are
integers `1 ≤ a_v ≤ 2^{N - 1}` with the following property. Let `Σ_j W_j` be a perturbation by
symmetric terms with `‖W_j‖ ≤ δ_j`, localized in connected sets `T_j` of at most `z` vertices, that
change `2 j_e` and `n_v` by at most `r` and need not be gauge invariant. Let
`Σ_{j : v ∈ T_j} δ_j ≤ δ₀` for every vertex, let the plaquettes, hopping terms and perturbations
that meet a set `T_j` have total strength at most `ν₀ / 2`, with the bounds `4 |β_p|`, `2 |t_e|` and
`δ_{j'}`, and let the number of links and vertices in `T_j` be at most `p`. Let `U` be generated by
the Kogut–Susskind Hamiltonian with all spins plus `Σ_j W_j`, and let `𝒞` be the circuit of
`n ≥ 1` steps `U(τ)`, the step `k` followed by `Π_v (P_v + e^{-iθ_k a_v} (1 - P_v))`,
`θ_k = 2π (2k + 1) / (4 μ n)`, `μ = 2^N`, where `P_v` is the projection onto the states that are
invariant under the gauge transformations at `v`. Then for every vertex `x`, with `t = n τ`,
`‖𝒞* P_x 𝒞 - P_x‖ ≤`
`(2 r + 1)^p (4^z / 2) δ₀ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2)`;
and if the state `y` is gauge invariant at `x`, the part of `𝒞 y` that is not gauge invariant at `x`
has at most this norm times `‖y‖`. -/
theorem exists_chirped_gauss_protection (hU : ∀ g, D g ∈ unitaryGroup (Fin 2) ℂ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (Γ : SimpleGraph V) {z N : ℕ}
    (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {g2 : ℝ} {m : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)} {δ : J → ℝ}
        {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} {r p : ℕ} {δ₀ ν₀ : ℝ},
        (𝕊).IsLocalPerturbation (fun _ ↦ (FermionFock.isJWString_parity D).mul_self)
          (configBasis V E) (charge V E) T W δ r →
        (∀ j, IsConnectedIn Γ (T j)) → (∀ j, #(T j) ≤ z) → (∀ j, #(Λ.innerSites (T j)) ≤ p) →
        (∀ v, ∑ j with v ∈ T j, δ j ≤ δ₀) →
        (∀ j, 2 * ∑ i ∈ meetingTerms (Sum.elim (Sum.elim (fun p ↦ (plaq p).2.vertices) Λ.linkEnds)
          T) (.inr j), Sum.elim (GaugeSystem.fluxTermBound (Fin 2) β t) δ i ≤ ν₀) →
        0 ≤ ν₀ → IsGeneratedBy (configBasis V E) U
          (hermitianHamiltonian D hD Λ plaq β g2 m t + ∑ j, W j) →
        ∀ (x : V) {n : ℕ}, 0 < n → ∀ τ : ℝ,
        letI P := GaugeSystem.invariantProjection (𝕊) (configBasis V E)
        letI 𝒞 := chirpedCircuit (projectionFlow P GaugeSystem.isStarProjection_invariantProjection
          fun v ↦ (a v : ℝ)) U (2 ^ N) τ n
        letI ε := (2 * r + 1 : ℝ) ^ p * (4 ^ z / 2) * (δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * 2 ^ N * (1 + Real.log n))) * (1 + ν₀ * |n * τ|) +
              ν₀ * |n * τ| * |τ| / 2))
        ‖conjIsometry 𝒞 (P x) - P x‖ ≤ ε ∧
        ∀ {y : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}, P x y = y →
          ‖(𝒞 : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
              ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)) y -
            P x ((𝒞 : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
              ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)) y)‖ ≤ ε * ‖y‖ := by
  obtain ⟨a, ha, key⟩ := GaugeSystem.exists_chirped_gauss_protection (isUnitary D hD Λ)
    (isUnitaryGauge D hD Λ hU) (isGaugeLabels_charge D hD Λ) hloop Γ hN
  refine ⟨a, ha, ?_⟩
  intro P J _ _ plaq β g2 m t T W δ U r p δ₀ ν₀ hW hconn hz hp hδ hν hν0 hgen x n hn τ
  rw [hermitianHamiltonian_eq] at hgen
  refine key (f := chargeEnergy g2 m) (fun q ↦ ?_) hW hconn hz hp hδ hν hν0 hgen x hn τ
  rw [diagTerm_configBasis, diagEnergy_eq_sum_chargeEnergy]

end Untruncated

end SU2Lattice

end LGT

end
