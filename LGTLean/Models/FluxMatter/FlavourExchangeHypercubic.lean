/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CompactGroupFermion.Hypercubic
import LGTLean.Models.FiniteGroupFermion.GaussProtectionHypercubic
import LGTLean.Models.FluxMatter.FlavourExchange

/-!
# The Heisenberg antiferromagnet of compact electrodynamics on the hypercubic torus

The Heisenberg Hamiltonian at strong coupling of `LGT.FluxMatter.exists_unitary_heisenberg` on the
torus `(ℤ/L)^d`, `L ≥ 2`, for massless fermions with two flavours and no cutoff of the electric
flux. All hypotheses on the lattice hold there, and the error per vertex depends neither on `L` nor
on the phases of the hopping amplitudes.

## Main results

* `LGT.FluxMatter.exists_unitary_heisenberg_hypercubic`.
-/

open Finset ManyBody
open scoped lp NNReal

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux FermionFock PeriodicAverage FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

-- The two instances of decidable equality on `Fin 2` are compared by unfolding the linear order.
set_option maxRecDepth 2000 in
/-- **The Heisenberg Hamiltonian on the hypercubic torus** `(ℤ/L)^d`, `L ≥ 2`: for
```
H = (g² / 2) Σ_e E_e² + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
with two flavours, `β_p = λ_B` or its conjugate for the two orientations of a plaquette,
`J = 8 d e^{2 κ₀} t + 8 d (d - 1) e^{4 κ₀} |λ_B|`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and
`g² / 2 ≥ m λ₁`, there are a unitary `Y` and a bounded `T` with `H Y* P = Y* T`, `P` the projection
onto the states without flux, and on every operator `B` with values in the states without flux and
with one fermion at every vertex `T` is
```
Σ_e (8 |t_e|² / g²) (S⃗_x · S⃗_y - 1/4) - (2 / g²) Σ_{p, p'} (β_p β_{p'} / 4) W(p) W(p')
```
with the last sum over the pairs of plaquettes with opposite flows, up to
`L^d (2^{-m} · 2 J + (5 / 8) m (2 λ₁ / g²)² J) ‖B‖`. -/
theorem exists_unitary_heisenberg_hypercubic {G : Type*} [Group G] (c : G →* Circle) {L d : ℕ}
    [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {χ : (Fin d → ZMod L) → G →* ℂˣ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (lamB : ℂ) {t₀ : ℝ≥0} (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' g J : ℝ} {m : ℕ}
    (hJ : J = couplingStrength (2 * d) (4 * (d * d - d)) 4 0 0 2 0 0 ‖lamB‖₊ t₀ 0 κ₀)
    (hg : g ≠ 0) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ g ^ 2 / 2) :
    let 𝓗 := FlavourSpace (Fin 2) (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
    let S := flavourSystem (Φ := Fin 2) (hypercubicTorus L d) c χ
    let τ : (Fin d → ZMod L) → Module.End ℂ (Finset (Fin 2) →₀ ℂ) := fun _ ↦ parityOp (Fin 2)
    let P := noFluxProj (Fin 2) (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
    ∃ Y ∈ unitary (𝓗 →L[ℂ] 𝓗), ∃ T : 𝓗 →L[ℂ] 𝓗,
        (∀ x, (star Y (P x), star Y (T x)) ∈
          (flavourHamiltonian (hypercubicTorus L d) c χ (g ^ 2 / 2) 0
            (fun _ ↦ Subalgebra.zero_mem _) hypercubicOrientedPlaquette (hypercubicCoupling lamB)
            t).graph) ∧
        ∀ B, P * B = B → (∀ v, S.fermionNumber τ v * B = B) →
          ‖(T - (∑ e : (Fin d → ZMod L) × Fin d, (8 * ‖t e‖ ^ 2 / g ^ 2) •
                (spinDot (fun i : (Fin d → ZMod L) × Fin 2 ↦ S.jwCreation τ i.1 i.2)
                  (fun i ↦ S.jwAnnihilation τ i.1 i.2) e.1 (e.1 + Pi.single e.2 1) -
                    algebraMap ℂ _ (1 / 4)) -
              (g ^ 2 / 2)⁻¹ • ∑ q : HypercubicPlaquetteIndex L d × HypercubicPlaquetteIndex L d with
                  (hypercubicOrientedPlaquette q.1).2.flow +
                    (hypercubicOrientedPlaquette q.2).2.flow = 0,
                (hypercubicCoupling lamB q.1 * hypercubicCoupling lamB q.2 / 4) •
                  (S.wilsonLoop (hypercubicOrientedPlaquette q.1).2 *
                    S.wilsonLoop (hypercubicOrientedPlaquette q.2).2))) * B‖ ≤
            (L : ℝ) ^ d * ((1 / 2) ^ m * (2 * J) +
              5 / 8 * m * (energyScale J κ₀ κ' / (g ^ 2 / 2)) ^ 2 * J) * ‖B‖ := by
  intro 𝓗 S τ P
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  have hlen (q : HypercubicPlaquetteIndex L d) : (hypercubicOrientedPlaquette q).2.length = 4 := by
    simp [hypercubicOrientedPlaquette, hypercubicPlaquette, Lattice.Path.length]
  have h0 (v : Fin d → ZMod L) : S.matterEmb v (0 : Module.End ℂ (Finset (Fin 2) →₀ ℂ)) = 0 :=
    map_zero _
  obtain ⟨Y, hY, T, hT, h⟩ := exists_unitary_heisenberg (χ := χ) c (mass := 0) (t := t)
    (hmass := fun _ ↦ Subalgebra.zero_mem _) (μ := 0)
    (GaugeSystem.isOrientationReversal_hypercubic S lamB)
    (fun _ ↦ .zero_right _) (fun v ↦ by
      change IsSelfAdjoint (S.matterEmb v 0)
      rw [h0]
      exact .zero (𝓗 →L[ℂ] 𝓗))
    hypercubic_src_ne_dst
    (fun q ↦ by
      rw [hlen, ← card_links_hypercubicPlaquette q.1 q.2.property]
      change #(hypercubicPlaquette q.1 q.2.val.1 q.2.val.2).links = _
      congr!)
    (fun q ↦ by rw [hlen]; lia)
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    (fun v ↦ by
      change ‖S.matterEmb v 0‖ ≤ _
      rw [h0, norm_zero]
      exact le_rfl) (norm_hypercubicCoupling lamB) ht hJ hg hκ' hκ hm hlam
  refine ⟨Y, hY, T, hT, fun B hB hN ↦ ?_⟩
  have h1 := h B hB hN
  have h3 : ∑ v, S.matterEmb v
      ((0 : (Fin d → ZMod L) → Module.End ℂ (Finset (Fin 2) →₀ ℂ)) v) = 0 :=
    sum_eq_zero fun v _ ↦ h0 v
  simp only [hlen, h2] at h1
  rw [h3, zero_add] at h1
  exact h1

end FluxMatter

end LGT
